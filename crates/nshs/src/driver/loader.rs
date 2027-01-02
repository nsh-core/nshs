//! Finds and parses the modules of a program: the files it imports, the
//! modules the embedder registered, global declaration files and the prelude.

use std::{
    borrow::Cow,
    collections::{HashMap, HashSet},
};

use crate::{
    diagnostics::{codes, Diagnostic, Diagnostics, FileId, SourceMap, Span},
    driver::{
        globals,
        prelude::PRELUDES,
        project::{Input, Project},
    },
    syntax::ast::{Ident, Item, Module, Stmt, StmtKind, GLOBAL_NS},
};

/// Parses `file` with the prelude's declarations in front. `hosts`: the
/// functions the host gives every module.
pub(crate) fn parse_with_prelude(
    sources: &mut SourceMap,
    file: FileId,
    hosts: &[&str],
    project: &Project,
) -> (Module, Vec<Link>, Vec<(String, u32)>, Diagnostics) {
    let mut diags = Diagnostics::new();
    let root = sources.file(file).name.clone();
    let jsx = project.jsx_import_source.as_deref();
    let (mut module, user_diags) = crate::syntax::parse_file_with(
        file,
        &root,
        &sources.file(file).text,
        "",
        jsx,
        &project.transforms.0,
    );
    diags.extend(user_diags);
    // Imported TS files, dependencies first.
    let mut loader = Loader {
        loaded: Vec::new(),
        numbers: Vec::new(),
        modules: Vec::new(),
        files: vec![file],
        virtual_files: Vec::new(),
        host_globals: Vec::new(),
        virtual_modules: Vec::new(),
        waiting: Vec::new(),
        ambient: module.ambient_modules.clone(),
        project,
        links: Vec::new(),
        edges: Vec::new(),
    };
    // The global files first: their ambient modules may be imported.
    let mut globals = loader.load_globals(sources, &project.global_files, &mut diags);
    loader.resolve_imports(sources, &mut module, &root, &mut diags);
    for m in &mut globals {
        let path = sources.file(m.file).name.clone();
        loader.resolve_imports(sources, m, &path, &mut diags);
    }
    let run = loader.modules.len();
    while !loader.waiting.is_empty() {
        let next = loader.waiting.remove(0);
        loader.load(sources, next, &mut diags);
    }

    let globals_paths: Vec<&str> = (globals.iter())
        .map(|m| sources.file(m.file).name.as_str())
        .collect();
    let mut order = loader.run_order(&root, &globals_paths);
    let types_only = (loader.modules[run..].iter())
        .filter_map(|m| {
            let path = &sources.file(m.file).name;
            let (_, ns) = loader.loaded.iter().find(|(p, _)| p == path)?;
            Some(ns.clone())
        })
        .collect();

    // The global files where they run: after the modules they import, before
    // those that use what they declare.
    let place: HashMap<FileId, usize> = (loader.modules.iter())
        .filter_map(|m| {
            let path = &sources.file(m.file).name;
            let (_, ns) = loader.loaded.iter().find(|(p, _)| p == path)?;
            Some((m.file, order.modules.iter().position(|n| n == ns)?))
        })
        .collect();
    let mut global_files: Vec<FileId> = globals.iter().map(|m| m.file).collect();
    let mut modules = Vec::new();
    let mut later = loader.modules;
    for (global, &after) in globals.into_iter().zip(&order.globals_after) {
        let first = |m: &Module| place.get(&m.file).is_some_and(|&at| at < after);
        let (before, rest) = later.into_iter().partition(first);
        modules.extend::<Vec<_>>(before);
        modules.push(global);
        later = rest;
    }
    modules.extend(later);

    let mut prelude_files = Vec::new();
    let mut prelude_mods = Vec::new();
    let mut unused = Vec::new();
    let mut add = |sources: &mut SourceMap, name: &str, text: Cow<'static, str>| {
        let id = sources.find(name);
        let id = id.unwrap_or_else(|| sources.add(name, text));
        let (m, more) = crate::syntax::parse(id, &sources.file(id).text);
        diags.extend(more);
        prelude_files.push(id);
        m
    };
    let used = |sources: &SourceMap, used: &dyn Fn(&str) -> bool| {
        (loader.files.iter()).any(|f| used(&sources.file(*f).text))
    };
    let of_object = used(sources, &|text| text.contains("globalThis"));
    let lists_all = used(sources, &|text| {
        text.contains("getOwnPropertyNames(globalThis")
    });
    let mut declared: HashSet<&str> = HashSet::new();
    for part in PRELUDES {
        let texts = loader.files.iter().map(|f| sources.file(*f).text.as_ref());
        // (By name: `globalThis["BigInt"]`.)
        let named = || {
            let mut new = globals::declared(part.text).filter(|name| !declared.contains(name));
            of_object && new.any(|name| used(sources, &|text| text.contains(name)))
        };
        if !lists_all && !part.used_by(texts) && !named() {
            if part.name == "<prelude:object_prototype>" {
                let m = add(
                    sources,
                    "<prelude:object_prototype_stub>",
                    "namespace Object { export const prototype = {}; }\n".into(),
                );
                prelude_mods.push(m);
            } else {
                unused.extend(globals::declared(part.text));
            }
            continue;
        }
        declared.extend(globals::declared(part.text));
        let m = add(sources, part.name, part.text.into());
        prelude_mods.push(m);
    }
    let run = |file: &FileId| !sources.file(*file).name.ends_with(".d.ts");
    let made = globals::expand(
        &mut globals::Modules {
            prelude: &mut prelude_mods,
            own: modules.iter_mut().chain([&mut module]).collect(),
            global_files: global_files.iter().copied().filter(run).collect(),
            hosts: hosts.to_vec(),
            unused,
        },
        &(loader.files.iter())
            .map(|f| sources.file(*f).text.as_ref())
            .collect::<Vec<_>>(),
    );
    for (after, text) in made {
        let name = format!("<prelude:global object {:x}>", super::file_key(&text));
        let mut m = add(sources, &name, text.into());
        // (The globals by their names: a module's own are not among them.)
        let calls = (m.items.iter().enumerate())
            .filter(|(i, _)| !m.stmt_ns.iter().any(|(k, _)| k == i))
            .map(|(i, _)| (i, GLOBAL_NS.to_owned()))
            .collect::<Vec<_>>();
        m.stmt_ns.extend(calls);
        let Some(file) = after else {
            prelude_mods.push(m);
            continue;
        };
        // (With the global file it is of.)
        if let Some(i) = global_files.iter().position(|f| *f == file) {
            global_files.insert(i + 1, m.file);
            order.globals_after.insert(i + 1, order.globals_after[i]);
        }
        let place = modules.iter().position(|m| m.file == file);
        modules.insert(place.map_or(0, |i| i + 1), m);
    }

    let in_prelude: HashSet<String> = (prelude_mods.iter().flat_map(|m| &m.items))
        .filter_map(|item| match item {
            Item::Class(c) => Some(c.name.name.clone()),
            Item::Interface(i) => Some(i.name.name.clone()),
            Item::TypeAlias { name, .. } => Some(name.name.clone()),
            _ => None,
        })
        .collect();
    let is_module = module.is_module;
    let mut mods = prelude_mods.into_iter();
    let mut merged = mods.next().expect("the prelude");
    merged.prelude_parts = prelude_files.len();
    merged.prelude_files = prelude_files;
    merged.checking_files = (loader.virtual_files.iter().copied())
        .filter(|f| {
            crate::types::checks_arguments(&sources.file(*f).name, &loader.project.web_modules)
        })
        .collect();
    merged.prelude_files.extend(loader.virtual_files);
    merged.host_globals = loader.host_globals;
    merged.types_only = types_only;
    merged.run_order = order.modules;
    merged.lazy_modules = order.lazy;
    merged.virtual_modules = loader.virtual_modules;
    merged.global_files = global_files;
    merged.globals_after = order.globals_after;
    for m in mods.chain(modules).chain([module]) {
        let offset = merged.items.len();
        merged
            .stmt_ns
            .extend(m.stmt_ns.into_iter().map(|(k, ns)| (k + offset, ns)));
        // (What the prelude has, `declare global` cannot add to.)
        let global = m.global;
        let added =
            |name: &Ident| !(global.types.contains(&name.span) && in_prelude.contains(&name.name));
        merged
            .items
            .extend(m.items.into_iter().map(|item| match item {
                Item::Interface(d) if !added(&d.name) => nothing(d.name.span),
                Item::TypeAlias { name, .. } if !added(&name) => nothing(name.span),
                item => item,
            }));
        merged.global.vars.extend(global.vars);
        merged.mixed_bases.extend(m.mixed_bases);
        merged.generic_ctors |= m.generic_ctors;
        let own = !merged.prelude_files.contains(&m.file);
        merged.receivers |= m.receivers && own;
        merged.calls_values |= m.calls_values && own;
        // (`namespace Object` in two parts of the prelude is one.)
        for ns in m.namespaces {
            if !merged.namespaces.contains(&ns) {
                merged.namespaces.push(ns);
            }
        }
        merged.ns_exports.extend(m.ns_exports);
        merged.name_aliases.extend(m.name_aliases);
        merged.replaced.extend(m.replaced);
        merged.refused.extend(m.refused);
        merged.default_exports.extend(m.default_exports);
        merged.augmenting.extend(m.augmenting);
        merged.narrowing_fns.extend(m.narrowing_fns);
    }
    merged.file = file;
    merged.is_module = is_module;
    crate::driver::mixins::expand(&mut merged);
    crate::driver::statics::expand(&mut merged);
    for span in crate::driver::prototypes::expand(&mut merged) {
        diags.push(
            Diagnostic::error(
                codes::PROTOTYPE,
                "only a method that a class declares can be replaced in its prototype",
            )
            .with_span(span)
            .with_help(
                "use inheritance or composition, or declare the behavior as a field of function \
                 type; the methods of a generic class, and generic and overloaded ones, cannot be \
                 replaced",
            ),
        );
    }
    crate::driver::methods::expand(&mut merged);
    for span in merged.unknown_bases.drain(..) {
        diags.push(
            Diagnostic::error(
                codes::NOT_IMPLEMENTED,
                "this base class expression is not implemented yet",
            )
            .with_span(span)
            .with_help(
                "call a function that only returns `class extends Base { ... }`, with a class",
            ),
        );
    }
    let paths = loader.loaded.into_iter().map(|(path, _)| path);
    let modules = paths.zip(loader.numbers).collect();
    (merged, loader.links, modules, diags)
}

/// A statement in place of an item at `span`.
fn nothing(span: Span) -> Item {
    let kind = StmtKind::Empty;
    Item::Stmt(Stmt { kind, span })
}

/// What an import (or `export ... from`) names.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    /// The importing module, by its name in the [`SourceMap`].
    pub from: String,
    /// The specifier as written.
    pub specifier: String,
    /// The module it names, the same way.
    pub to: String,
    /// It is one the embedder registered, by the specifier.
    pub registered: bool,
}

/// The module that `item` of module `path` imports instead of the registered
/// one it names, whose text says so: `//! full: <module> <name>...` has the
/// importers that use one of the names get `<module>`, which has everything
/// of it and those, and takes longer to compile.
fn fuller(sources: &SourceMap, path: &str, item: &Item) -> Option<String> {
    let (source, named, all) = match item {
        Item::Import(d) => {
            let named: Vec<&str> = (d.names.iter()).map(|n| n.imported.name.as_str()).collect();
            let all = d.default.is_some() || d.namespace.is_some() || d.dynamic;
            (&d.source, named, all)
        }
        Item::Export(d) => {
            let named: Vec<&str> = d.names.iter().map(|n| n.local.name.as_str()).collect();
            (d.source.as_ref()?, named, d.all.is_some())
        }
        _ => return None,
    };
    let text = |name: &str| {
        let file = sources.find(name)?;
        Some(sources.file(file).text.as_ref())
    };
    let registered: &str = text(source)?;
    let (_, rest) = registered.split_once("\n//! full: ")?;
    let mut words = rest.lines().next()?.split(' ');
    let full = words.next().filter(|full| *full != path)?;
    let importer: &str = text(path)?;
    // (The module's own name is in every import of it.)
    let mentions = |name: &str| {
        importer.match_indices(name).any(|(i, _)| {
            let word = |c: char| c.is_alphanumeric() || c == '_' || c == '$';
            let before = importer[..i].chars().next_back();
            !importer[i + name.len()..].starts_with(word)
                && match name == source {
                    true => before == Some('.'),
                    false => !before.is_some_and(word),
                }
        })
    };
    words
        .any(|name| named.contains(&name) || all && mentions(name))
        .then(|| full.to_owned())
}

/// A module that is only imported for its types so far.
struct Waiting {
    path: String,
    file: FileId,
    ns: String,
}

/// Loads the TS files imported (transitively) by a module.
struct Loader<'p> {
    project: &'p Project,
    /// Resolved paths and the namespaces their declarations are in.
    loaded: Vec<(String, String)>,
    /// Their numbers.
    numbers: Vec<u32>,
    /// Parsed modules in the order they run: dependencies first, where an
    /// import of types alone is none.
    modules: Vec<Module>,
    /// The modules found that no import runs yet: parsed when one does, or
    /// after the others.
    waiting: Vec<Waiting>,
    /// The files of the program (the root first).
    files: Vec<FileId>,
    /// Virtual standard-library modules loaded via bare specifiers (treated as
    /// prelude files for diagnostic mapping).
    virtual_files: Vec<FileId>,
    host_globals: Vec<FileId>,
    /// `(internal_ns, logical_name)` for each loaded virtual TypeScript module.
    virtual_modules: Vec<(String, String)>,
    /// The ambient modules declared by the program (see
    /// `Module::ambient_modules`).
    ambient: Vec<(String, String)>,
    /// The imports resolved so far.
    links: Vec<Link>,
    /// Which module (by its path) has which run (by its namespace), in the
    /// order of their imports, and whether `import()` does.
    edges: Vec<(String, String, bool)>,
}

impl Loader<'_> {
    fn resolve_imports(
        &mut self,
        sources: &mut SourceMap,
        module: &mut Module,
        path: &str,
        diags: &mut Diagnostics,
    ) {
        self.resolve_import_items(sources, module, path, diags);
        // Module augmentations: their interfaces become the augmented
        // module's (merged with its declarations of those names).
        if !module.augmentations.is_empty() {
            let own = module.module_ns().unwrap_or_default().to_owned();
            module.augmenting.push((module.file, own));
        }
        for (spec, aug_ns) in module.augmentations.clone() {
            let target = module.items.iter().find_map(|i| match i {
                Item::Import(d) if d.source == spec => d.module_ns.clone(),
                _ => None,
            });
            let Some(target) = target else { continue };
            let prefix = format!("{aug_ns}.");
            for item in &mut module.items {
                if let Item::Interface(d) = item {
                    // (`#mK.` first in an imported module.)
                    let rest = d.name.name.split_once(&prefix).map(|(_, r)| r.to_string());
                    if let Some(rest) = rest {
                        if !rest.contains('.') {
                            d.name.name = if target.is_empty() {
                                rest
                            } else {
                                format!("{target}.{rest}")
                            };
                        }
                    }
                }
            }
        }
    }

    fn resolve_import_items(
        &mut self,
        sources: &mut SourceMap,
        module: &mut Module,
        path: &str,
        diags: &mut Diagnostics,
    ) {
        for item in &mut module.items {
            let full = fuller(sources, path, item);
            let (source, module_ns, type_only, dynamic) = match item {
                Item::Import(d) => (d.source.as_str(), &mut d.module_ns, d.type_only, d.dynamic),
                Item::Export(d) => match d.source.as_deref() {
                    Some(s) => (s, &mut d.module_ns, d.type_only, false),
                    None => continue,
                },
                _ => continue,
            };
            let relative = source.starts_with("./")
                || source.starts_with("../")
                || source == "."
                || source == "..";
            let resolver = self.project.resolver.0.as_ref();
            let given = resolver.and_then(|r| r.resolve(path, source));
            let file_target = if given.is_some() {
                Some(given)
            } else if relative {
                Some(existing_module(&resolve_path(path, source), self.project))
            } else if source.starts_with("host:") || source.starts_with("native:") {
                continue;
            } else if let Some(ns) = self.ambient_module(source, false) {
                // Declared modules come before files, as in tsc.
                *module_ns = Some(ns);
                continue;
            } else {
                self.mapped(source).map(Some)
            };
            // Wildcard ambient modules (`declare module "*.png"`) come after.
            if !matches!(file_target, Some(Some(_))) {
                if let Some(ns) = self.ambient_module(source, true) {
                    *module_ns = Some(ns);
                    continue;
                }
            }
            let (mut target, is_virtual) = if let Some(found) = file_target {
                (found.unwrap_or_else(|| resolve_path(path, source)), false)
            } else {
                if sources.find(source).is_none() {
                    continue;
                }
                (full.unwrap_or_else(|| source.to_owned()), true)
            };
            let link = self.project.link.as_ref();
            if let Some(version) = link.and_then(|l| l.version(path, &target)) {
                target = version.clone();
            }
            self.links.push(Link {
                from: path.to_owned(),
                specifier: source.to_owned(),
                to: target.clone(),
                registered: is_virtual,
            });
            if let Some((_, ns)) = self.loaded.iter().find(|(p, _)| *p == target) {
                *module_ns = Some(ns.clone());
                if !type_only {
                    self.edges.push((path.to_owned(), ns.clone(), dynamic));
                }
                let waits = self.waiting.iter().position(|w| w.path == target);
                if let Some(i) = waits.filter(|_| !type_only) {
                    let module = self.waiting.remove(i);
                    self.load(sources, module, diags);
                }
                continue;
            }
            let existing = sources.find(&target);
            let given = match (&existing, &self.project.file_modules.0) {
                (None, Some(f)) => f(&target),
                _ => None,
            };
            let file = match existing {
                Some(f) => f,
                None => match given.map_or_else(|| std::fs::read_to_string(&target), Ok) {
                    Ok(text) => {
                        self.project
                            .inputs
                            .add(|| Input::Read(target.clone(), text.clone()));
                        sources.add(target.clone(), text)
                    }
                    // Reported by the checker ("cannot find module").
                    Err(_) => continue,
                },
            };
            self.files.push(file);
            let number = match link {
                Some(link) => link.number(&target, &self.numbers),
                None => self.loaded.len() as u32 + 1,
            };
            self.numbers.push(number);
            let ns = format!("#m{number}");
            if is_virtual {
                self.virtual_files.push(file);
                self.virtual_modules.push((ns.clone(), target.clone()));
            }
            self.loaded.push((target.clone(), ns.clone()));
            *module_ns = Some(ns.clone());
            if !type_only {
                self.edges.push((path.to_owned(), ns.clone(), dynamic));
            }
            let module = Waiting {
                path: target,
                file,
                ns,
            };
            if type_only {
                self.waiting.push(module);
            } else {
                self.load(sources, module, diags);
            }
        }
    }

    /// Parses a module and those it imports, which run before it.
    fn load(&mut self, sources: &mut SourceMap, module: Waiting, diags: &mut Diagnostics) {
        let Waiting { path, file, ns } = module;
        let mut text = sources.file(file).text.to_string();
        // A JSON file is a module whose default export is its value (tsc's
        // `resolveJsonModule`).
        if path.ends_with(".json") {
            let before = "export default ";
            text = format!("{before}{text};\n");
            sources.set_wrapped(file, before.len(), text.len());
        }
        let (mut m, more) = crate::syntax::parse_file_with(
            file,
            &path,
            &text,
            &ns,
            self.project.jsx_import_source.as_deref(),
            &self.project.transforms.0,
        );
        self.ambient.extend(m.ambient_modules.iter().cloned());
        diags.extend(more);
        self.resolve_imports(sources, &mut m, &path, diags);
        self.modules.push(m);
    }
}

/// See [`Loader::run_order`].
struct RunOrder {
    /// The modules that run at the start, dependencies first: those the
    /// root module and the global files reach but by `import()`.
    modules: Vec<String>,
    /// Of each global file, how many of `modules` run before it: up to those
    /// it imports. The others may use what it declares.
    globals_after: Vec<usize>,
    /// The modules only an `import()` reaches, each with the modules to run
    /// for it, itself last.
    lazy: Vec<(String, Vec<String>)>,
}

impl Loader<'_> {
    /// The order in which the modules run that `root` and `globals` reach.
    fn run_order(&self, root: &str, globals: &[&str]) -> RunOrder {
        let mut imports: HashMap<&str, Vec<(&str, bool)>> = HashMap::new();
        for (from, to, dynamic) in &self.edges {
            imports.entry(from).or_default().push((to, *dynamic));
        }
        let paths: HashMap<&str, &str> = (self.loaded.iter())
            .map(|(path, ns)| (ns.as_str(), path.as_str()))
            .collect();
        // (Not recursive: a chain of imports may be long.)
        let run = |path: &str, order: &mut Vec<String>, seen: &mut HashSet<String>| {
            let of = |path: &str| imports.get(path).map_or(&[][..], Vec::as_slice);
            let mut stack = vec![(None, of(path).iter())];
            while let Some((ns, next)) = stack.last_mut() {
                match next.next() {
                    Some((_, true)) => {}
                    Some((to, false)) => {
                        if seen.insert((*to).to_owned()) {
                            let imports = paths.get(to).map_or(&[][..], |path| of(path));
                            stack.push((Some(*to), imports.iter()));
                        }
                    }
                    None => {
                        order.extend(ns.map(str::to_owned));
                        stack.pop();
                    }
                }
            }
        };
        let (mut order, mut seen) = (Vec::new(), HashSet::new());
        let mut globals_after = Vec::new();
        for path in globals {
            run(path, &mut order, &mut seen);
            globals_after.push(order.len());
        }
        run(root, &mut order, &mut seen);
        let mut lazy: Vec<(String, Vec<String>)> = Vec::new();
        for (_, to, dynamic) in &self.edges {
            if !dynamic || seen.contains(to) || lazy.iter().any(|(ns, _)| ns == to) {
                continue;
            }
            let mut before = seen.clone();
            before.insert(to.clone());
            let mut runs = Vec::new();
            if let Some(path) = paths.get(to.as_str()) {
                run(path, &mut runs, &mut before);
            }
            runs.push(to.clone());
            lazy.push((to.clone(), runs));
        }
        RunOrder {
            modules: order,
            globals_after,
            lazy,
        }
    }

    /// The file a bare module name maps to by the project's `paths`, if
    /// one exists: an exact pattern first, else the longest prefix.
    fn mapped(&self, spec: &str) -> Option<String> {
        let mut matches: Vec<(usize, &str, &Vec<String>)> = Vec::new();
        for (pattern, targets) in &self.project.paths {
            match pattern.split_once('*') {
                None if pattern == spec => matches.push((usize::MAX, "", targets)),
                None => {}
                Some((pre, suf)) => {
                    if let Some(sub) = spec.strip_prefix(pre).and_then(|r| r.strip_suffix(suf)) {
                        matches.push((pre.len(), sub, targets));
                    }
                }
            }
        }
        matches.sort_by_key(|a| std::cmp::Reverse(a.0));
        matches.into_iter().find_map(|(_, sub, targets)| {
            targets
                .iter()
                .find_map(|t| existing_module(&t.replacen('*', sub, 1), self.project))
        })
    }

    /// Parses the global declaration files (and those they reference) and
    /// records their ambient modules; their declarations are in the global
    /// scope, as the root module's. Their imports are resolved later, when
    /// all ambient modules are known.
    fn load_globals(
        &mut self,
        sources: &mut SourceMap,
        files: &[String],
        diags: &mut Diagnostics,
    ) -> Vec<Module> {
        let mut queue: Vec<String> = files.iter().map(|f| f.replace('\\', "/")).collect();
        let mut seen: Vec<String> = Vec::new();
        let mut out = Vec::new();
        while let Some(path) = queue.pop() {
            if seen.contains(&path) {
                continue;
            }
            seen.push(path.clone());
            // (A module the embedder registered, `Vm::register_ts_module`,
            // by its name: its text.)
            let registered = sources.find(&path);
            let text = match registered
                .map(|f| Ok(sources.file(f).text.to_string()))
                .unwrap_or_else(|| std::fs::read_to_string(&path))
            {
                Ok(t) => t,
                Err(e) => {
                    diags.push(Diagnostic::error(
                        crate::diagnostics::codes::UNKNOWN_MODULE,
                        format!("cannot read the declaration file `{path}`: {e}"),
                    ));
                    continue;
                }
            };
            for r in references(&text) {
                queue.push(resolve_file(&path, &r));
            }
            let id = match registered {
                Some(id) => {
                    self.host_globals.push(id);
                    id
                }
                None => {
                    self.project
                        .inputs
                        .add(|| Input::Read(path.clone(), text.clone()));
                    sources.add(path.clone(), text)
                }
            };
            self.files.push(id);
            let text = sources.file(id).text.to_string();
            let (m, more) = crate::syntax::parse_file(
                id,
                &path,
                &text,
                "",
                self.project.jsx_import_source.as_deref(),
            );
            diags.extend(more);
            self.ambient.extend(m.ambient_modules.iter().cloned());
            out.push(m);
        }
        out
    }

    /// The namespace of the ambient module declared for `spec`: one of that
    /// exact name, or (with `wildcard`) the pattern with the longest prefix
    /// that matches.
    fn ambient_module(&self, spec: &str, wildcard: bool) -> Option<String> {
        if !wildcard {
            return self
                .ambient
                .iter()
                .find(|(n, _)| n == spec)
                .map(|(_, ns)| ns.clone());
        }
        self.ambient
            .iter()
            .filter_map(|(n, ns)| {
                let (pre, suf) = n.split_once('*')?;
                let fits = spec.len() >= pre.len() + suf.len()
                    && spec.starts_with(pre)
                    && spec.ends_with(suf);
                fits.then_some((pre.len(), ns))
            })
            .max_by_key(|(len, _)| *len)
            .map(|(_, ns)| ns.clone())
    }
}

/// The paths in a file's `/// <reference path="..." />` directives.
fn references(text: &str) -> Vec<String> {
    text.lines()
        .map(str::trim_start)
        .take_while(|l| l.is_empty() || l.starts_with("//"))
        .filter_map(|l| {
            let rest = l
                .strip_prefix("///")?
                .trim_start()
                .strip_prefix("<reference")?;
            let at = rest.find("path=")? + 5;
            let quote = rest[at..].chars().next()?;
            let body = &rest[at + 1..];
            Some(body[..body.find(quote)?].to_string())
        })
        .collect()
}

/// The path of the file `spec` (relative, as written) next to `from`.
fn resolve_file(from: &str, spec: &str) -> String {
    let from = from.replace('\\', "/");
    let dir = from.rfind('/').map_or("", |i| &from[..=i]);
    let joined = format!("{dir}{spec}");
    let mut parts: Vec<&str> = Vec::new();
    for p in joined.split('/') {
        match p {
            "." => {}
            ".." if parts.last().is_some_and(|l| *l != ".." && !l.is_empty()) => {
                parts.pop();
            }
            p => parts.push(p),
        }
    }
    parts.join("/")
}

/// The module file `path` names, as tsc looks for it: itself (a TS or JSON
/// file), or with the extension `.ts` (as [`resolve_path`] adds) replaced
/// by `.tsx` or `.d.ts`, or the `index` file of the directory of that name.
fn existing_module(path: &str, project: &Project) -> Option<String> {
    let is_file = |p: &str| project.inputs.is_file(p, &project.resolver);
    // Other files (assets) are modules only by ambient declarations.
    if [".ts", ".tsx", ".mts", ".cts", ".json"]
        .iter()
        .any(|e| path.ends_with(e))
        && is_file(path)
    {
        return Some(path.to_string());
    }
    let stem = path.strip_suffix(".ts").unwrap_or(path);
    [
        ".ts",
        ".tsx",
        ".d.ts",
        "/index.ts",
        "/index.tsx",
        "/index.d.ts",
    ]
    .iter()
    .map(|ext| format!("{stem}{ext}"))
    .find(|p| is_file(p))
}

/// `path` without the prefix of a Windows verbatim path (`\\?\C:\...`,
/// `\\?\UNC\server\share\...`, what `fs::canonicalize` returns), which takes
/// no `/` separators; the plain forms (`C:/...`, `//server/share/...`) do.
pub(crate) fn plain_path(path: &str) -> Cow<'_, str> {
    let (slashes, share) = match path.get(..4) {
        Some(r"\\?\") => (r"\\", r"UNC\"),
        Some("//?/") => ("//", "UNC/"),
        _ => return path.into(),
    };
    let rest = &path[4..];
    match rest.strip_prefix(share) {
        Some(share) => format!("{slashes}{share}").into(),
        None if rest.as_bytes().get(1) == Some(&b':') => rest.into(),
        None => path.into(),
    }
}

/// [`plain_path`] with `/` separators.
pub(crate) fn slashed(path: &str) -> String {
    plain_path(path).replace('\\', "/")
}

/// The path of `spec` (`./x`, `../y/z`) imported from the file `from`,
/// normalized, with `.ts` added when it has no extension.
fn resolve_path(from: &str, spec: &str) -> String {
    let from = slashed(from);
    let dir = match from.rfind('/') {
        Some(i) => &from[..i],
        None => "",
    };
    let mut parts: Vec<&str> = dir
        .split('/')
        .filter(|p| !p.is_empty() && *p != ".")
        .collect();
    // (`//server/share/...` is a path on a Windows network share.)
    let root = match from.strip_prefix('/') {
        None => "",
        Some(rest) if rest.starts_with('/') && !rest.starts_with("//") => "//",
        Some(_) => "/",
    };
    for p in spec.split('/') {
        match p {
            "" | "." => {}
            ".." => {
                if parts.last().is_some_and(|l| *l != "..") {
                    parts.pop();
                } else {
                    parts.push("..");
                }
            }
            p => parts.push(p),
        }
    }
    let mut out = parts.join("/");
    if !root.is_empty() {
        out.insert_str(0, root);
    }
    let last = out.rsplit('/').next().unwrap_or("");
    if !last.contains('.') || last.ends_with(".js") {
        if let Some(stem) = out.strip_suffix(".js") {
            out = stem.to_string();
        }
        out.push_str(".ts");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::resolve_path;

    #[test]
    fn imports_from_a_windows_verbatim_path() {
        assert_eq!(
            resolve_path(r"\\?\D:\a\tests\run\imports\x.ts", "./modules/lib"),
            "D:/a/tests/run/imports/modules/lib.ts"
        );
        assert_eq!(resolve_path(r"C:\a\b\x.ts", "../c"), "C:/a/c.ts");
        assert_eq!(resolve_path("/a/b/x.ts", "./c.js"), "/a/b/c.ts");
    }

    #[test]
    fn imports_from_a_windows_network_share() {
        for from in [
            r"\\?\UNC\server\share\app\x.ts",
            r"\\server\share\app\x.ts",
            "//server/share/app/x.ts",
        ] {
            assert_eq!(resolve_path(from, "./y"), "//server/share/app/y.ts");
            assert_eq!(resolve_path(from, "../z/y.tsx"), "//server/share/z/y.tsx");
        }
        assert_eq!(resolve_path("x.ts", "./y"), "y.ts");
    }
}
