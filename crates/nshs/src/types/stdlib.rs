//! The standard library's built-in objects (S1): `Math` and `Number`.
//!
//! `Math.f(x)` becomes [`ExprKind::Math`] (a single instruction for
//! `sqrt`, `floor`, `ceil`, `trunc`, `abs`, `min` and `max` in native
//! code); the constants are compile-time constants. A local or module
//! declaration named `Math` / `Number` takes precedence.

use crate::{
    diagnostics::{codes, names::MemberName, Span},
    hir::{self as hir, Const, ExprKind, Intrinsic, Ty},
    syntax::ast,
    types::{
        destructure::{member, name_expr},
        hir_build::{error_expr, mk, seq},
        narrow::{Base, NKey, Step},
        Binding, Checker, FnCtx,
    },
};

fn num(x: f64, span: Span) -> hir::Expr {
    mk(ExprKind::Const(Const::F64(x)), Ty::F64, span)
}

/// `e` without `as any`.
pub(crate) fn plain(e: &ast::Expr) -> &ast::Expr {
    match &e.kind {
        ast::ExprKind::As { expr, .. } => plain(expr),
        _ => e,
    }
}

fn is_text(e: &ast::Expr) -> bool {
    matches!(e.kind, ast::ExprKind::Str(_))
}

fn is_global_ident(e: &ast::Expr) -> bool {
    matches!(&e.kind, ast::ExprKind::Ident(id) if id.name == "globalThis")
}

/// The names of the constants of `module` that are `globalThis`.
pub(crate) fn global_aliases(module: &ast::Module) -> Vec<String> {
    let alias = |item: &ast::Item| match item {
        ast::Item::Stmt(ast::Stmt {
            kind:
                ast::StmtKind::Let {
                    kind: ast::LetKind::Const,
                    name,
                    init: Some(init),
                    ..
                },
            ..
        }) if is_global_ident(plain(init)) => Some(
            name.name
                .rsplit('.')
                .next()
                .unwrap_or(&name.name)
                .to_string(),
        ),
        _ => None,
    };
    module.items.iter().filter_map(alias).collect()
}

/// The object that has the properties programs add to the global object.
fn global_object(span: Span) -> ast::Expr {
    let object = ast::Ident::prelude("__globalObject", span);
    name_expr(&object.name, span)
}

/// Whether `e` is [`global_object`].
pub(crate) fn is_global_object(e: &ast::Expr) -> bool {
    matches!(&e.kind, ast::ExprKind::Ident(id)
        if id.name.strip_prefix(ast::PRELUDE_REF) == Some("__globalObject"))
}

impl Checker<'_> {
    /// Whether `e` is `globalThis` (not shadowed), or a constant that is it.
    pub(crate) fn is_global_this(&self, ctx: &FnCtx, e: &ast::Expr) -> bool {
        let ast::ExprKind::Ident(id) = &e.kind else {
            return false;
        };
        if id.name == "globalThis" {
            return self.lookup(ctx, "globalThis").is_none();
        }
        // (`const g = globalThis;`.)
        self.is_global_name(&id.name)
            && matches!(self.lookup(ctx, &id.name), Some(Binding::Global { id, .. })
                if self.global_init(id).is_some_and(|e| is_global_ident(plain(e))))
    }

    /// Whether `name` is `globalThis` or the name of a constant that is it.
    fn is_global_name(&self, name: &str) -> bool {
        name == "globalThis" || self.global_aliases.iter().any(|a| a == name)
    }

    /// `globalThis.x...` (a member, call, index or optional chain whose
    /// innermost object is `globalThis.x`): the same expression with `x`
    /// in its place; a property programs add (`globalThis.mine = 1`) is one
    /// of an object of the prelude's (as is `(globalThis as any).x` where
    /// there is no global `x`). `written`: the expression is assigned to or
    /// deleted.
    pub(crate) fn strip_global_this(
        &mut self,
        ctx: &FnCtx,
        e: &ast::Expr,
        written: bool,
    ) -> Option<ast::Expr> {
        type IsGlobal<'a> = &'a dyn Fn(&str) -> bool;
        fn at_root(e: &ast::Expr, is_global: IsGlobal) -> bool {
            let object = match &e.kind {
                ast::ExprKind::Member { object, .. } => object,
                ast::ExprKind::Index { object, index, .. } if is_text(index) => object,
                _ => return false,
            };
            matches!(&plain(object).kind, ast::ExprKind::Ident(id) if is_global(&id.name))
        }
        fn root<'e>(e: &'e mut ast::Expr, is_global: IsGlobal) -> Option<&'e mut ast::Expr> {
            if at_root(e, is_global) {
                return Some(e);
            }
            match &mut e.kind {
                ast::ExprKind::Member { object, .. } | ast::ExprKind::Index { object, .. } => {
                    root(object, is_global)
                }
                ast::ExprKind::Call { callee, .. } => root(callee, is_global),
                ast::ExprKind::Chain(inner) => root(inner, is_global),
                _ => None,
            }
        }
        let is_global = |name: &str| self.is_global_name(name);
        let whole = at_root(e, &is_global);
        // A cheap test first: only chains are rewritten.
        if !matches!(
            e.kind,
            ast::ExprKind::Member { .. }
                | ast::ExprKind::Index { .. }
                | ast::ExprKind::Call { .. }
                | ast::ExprKind::Chain(_)
        ) {
            return None;
        }
        // (Most chains start with something else: they are not copied.)
        let mut at = e;
        while !at_root(at, &is_global) {
            at = match &at.kind {
                ast::ExprKind::Member { object, .. } | ast::ExprKind::Index { object, .. } => {
                    object
                }
                ast::ExprKind::Call { callee, .. } => callee,
                ast::ExprKind::Chain(inner) => inner,
                _ => return None,
            };
        }
        let mut out = e.clone();
        let r = root(&mut out, &is_global)?;
        let (object, property) = match &r.kind {
            ast::ExprKind::Member {
                object, property, ..
            } => (object, property.clone()),
            ast::ExprKind::Index { object, index, .. } => match &index.kind {
                ast::ExprKind::Str(name) => (
                    object,
                    ast::Ident {
                        name: name.clone(),
                        span: index.span,
                    },
                ),
                _ => return None,
            },
            _ => return None,
        };
        if !self.is_global_this(ctx, plain(object)) {
            return None;
        }
        let named = |name: String| {
            ast::ExprKind::Ident(ast::Ident {
                name,
                span: property.span,
            })
        };
        let global = format!("{}{}", ast::GLOBAL_REF, property.name);
        let Some(found) = self.module_get(&global) else {
            let constant = matches!(
                property.name.as_str(),
                "NaN" | "Infinity" | "undefined" | "globalThis"
            );
            if constant && !written {
                r.kind = named(property.name);
                return Some(out);
            }
            let name = property.name;
            r.kind = member(&global_object(object.span), &name, r.span).kind;
            // (Of its declared type but where it is written.)
            if !(whole && written) {
                if let Some(ty) = self.global_read(ctx, &name) {
                    let expr = Box::new(r.clone());
                    let ty = ast::TypeExpr::Internal(ty.to_raw(), r.span);
                    r.kind = ast::ExprKind::As { expr, ty };
                }
            }
            return Some(out);
        };
        // (By another name where a variable of the module or a function has
        // this one: `const fetch = globalThis.fetch`.)
        let hidden = self.lookup(ctx, &property.name) != Some(found)
            || ctx.scopes.iter().any(|s| s.contains_key(&property.name));
        r.kind = named(match hidden {
            true => global,
            false => property.name,
        });
        Some(out)
    }

    /// The type of the variable `name` that `declare global` declares.
    pub(crate) fn global_var(&mut self, name: &str) -> Option<ast::TypeExpr> {
        let module = self.module;
        let (_, ty, ns) = module.global.vars.iter().find(|(n, ..)| n == name)?;
        let (ty, span) = (self.with_ns(ns.clone(), |c| c.resolve_type(ty)), ty.span());
        Some(ast::TypeExpr::Internal(ty.to_raw(), span))
    }

    /// The type of the variable `name` that `declare global` declares.
    pub(crate) fn global_type(&mut self, name: &str) -> Option<Ty> {
        let declared = self.global_var(name)?;
        Some(self.resolve_type(&declared))
    }

    /// The path of the variable `name` that `declare global` declares, a
    /// property of the global object, with its type (narrowed).
    pub(crate) fn global_path(&mut self, ctx: &FnCtx, name: &str) -> Option<(NKey, Ty)> {
        let declared = self.global_type(name)?;
        let object = ast::Ident::prelude("__globalObject", Span::default());
        let Some(Binding::Global { id, .. }) = self.module_get(&object.name) else {
            return None;
        };
        let key = NKey::Field(Base::Global(id), vec![Step::Name(name.to_owned())]);
        let ty = self.narrowed(ctx, &key).unwrap_or(declared);
        Some((key, ty))
    }

    /// The type the variable `name` that `declare global` declares is read as.
    fn global_read(&mut self, ctx: &FnCtx, name: &str) -> Option<Ty> {
        let (_, ty) = self.global_path(ctx, name)?;
        // (One last known to have no value: a call may have given it one.)
        let none = |t: &Ty| matches!(*t, Ty::Undefined | Ty::Null | Ty::Void);
        match ty.members().iter().all(none) {
            true => self.global_type(name),
            false => Some(ty),
        }
    }

    /// `x` declared by `declare global`, not found otherwise: as
    /// `globalThis.x`, of its type but where it is `written`.
    pub(crate) fn global_var_named(
        &mut self,
        ctx: &FnCtx,
        id: &ast::Ident,
        written: bool,
    ) -> Option<ast::Expr> {
        let ty = self.global_read(ctx, &id.name)?;
        let ty = ast::TypeExpr::Internal(ty.to_raw(), id.span);
        let e = member(&global_object(id.span), &id.name, id.span);
        if written {
            return Some(e);
        }
        let expr = Box::new(e);
        Some(ast::Expr {
            kind: ast::ExprKind::As { expr, ty },
            span: id.span,
        })
    }

    /// `Symbol.for(key)` (the qualified name `Symbol.for` of the prelude's
    /// `Symbol`): `for` cannot name a member of a namespace, so the
    /// prelude declares it as `__symbol.for`.
    pub(crate) fn symbol_for_call(
        &mut self,
        ctx: &mut FnCtx,
        name: &ast::Ident,
        args: &[ast::Expr],
        span: Span,
    ) -> Option<hir::Expr> {
        let ns = name.name.strip_suffix(".for")?;
        let sym = self.prelude_get("Symbol")?;
        if self.module_get(ns) != Some(sym) {
            return None;
        }
        Some(self.call_prelude_static_ast(
            ctx,
            crate::types::prelude::PreludeClass::Symbol,
            "for",
            &[],
            args,
            span,
        ))
    }

    pub(crate) fn intrinsic(
        &mut self,
        op: Intrinsic,
        args: Vec<hir::Expr>,
        ty: Ty,
        span: Span,
    ) -> hir::Expr {
        mk(ExprKind::Intrinsic { op, args }, ty, span)
    }

    /// An absent optional `number` argument (NaN) or string argument
    /// (`undefined`).
    fn absent(ty: Ty, span: Span) -> hir::Expr {
        if ty == Ty::Str {
            mk(ExprKind::Const(Const::Undefined), Ty::Undefined, span)
        } else {
            num(f64::NAN, span)
        }
    }

    /// Checks `args` against parameters of types `params` (the first
    /// `required` must be given); absent ones are filled in.
    pub(crate) fn builtin_args(
        &mut self,
        ctx: &mut FnCtx,
        what: &str,
        params: &[Ty],
        required: usize,
        args: &[ast::Expr],
        span: Span,
    ) -> Option<Vec<hir::Expr>> {
        if args.len() < required || args.len() > params.len() {
            self.error(
                codes::ARG_COUNT,
                format!(
                    "`{what}` takes {} argument{} but {} were given",
                    if required == params.len() {
                        format!("{required}")
                    } else {
                        format!("{required} to {}", params.len())
                    },
                    if params.len() == 1 { "" } else { "s" },
                    args.len()
                ),
                span,
            );
            self.check_args_only(ctx, args);
            return None;
        }
        let mut out = Vec::new();
        let converts = !self.in_prelude(span);
        for (i, &t) in params.iter().enumerate() {
            out.push(match args.get(i) {
                Some(a) => self.converting(converts, |c| c.check_expr_coerce(ctx, a, t)),
                None => Self::absent(t, span),
            });
        }
        Some(out)
    }

    /// Methods of strings and numbers; `Err` gives the receiver back when
    /// there is no such method.
    pub(crate) fn builtin_method(
        &mut self,
        ctx: &mut FnCtx,
        obj: hir::Expr,
        method: &ast::Ident,
        type_args: &[ast::TypeExpr],
        args: &[ast::Expr],
        span: Span,
    ) -> Result<hir::Expr, hir::Expr> {
        let obj = match self.proto_call(ctx, obj, method, type_args, args, span) {
            Ok(e) => return Ok(e),
            Err(obj) => obj,
        };
        let name = method.name.as_str();
        let (n, s) = (Ty::F64, Ty::Str);
        // Array methods are in `prelude/array.ts`.
        if obj.ty.elem().is_some() {
            return Err(obj);
        }
        if obj.ty != Ty::Str {
            return Err(obj);
        }
        // Patterns other than string literals (regular expressions) and
        // replacement functions (C6b).
        let mut pre = Vec::new();
        let plain_args;
        let mut obj = obj;
        let mut args = args;
        let literal = |a: &ast::Expr| matches!(a.kind, ast::ExprKind::Str(_));
        let patterned = matches!(
            name,
            "match" | "matchAll" | "search" | "replace" | "replaceAll" | "split"
        ) && !args.is_empty()
            && !(literal(&args[0])
                && matches!(name, "replace" | "replaceAll" | "split")
                && args
                    .get(1)
                    .is_none_or(|r| !matches!(r.kind, ast::ExprKind::Lambda(_))));
        if patterned {
            match self.string_pattern_call(ctx, obj, name, args, span) {
                crate::types::regexp::PatternCall::Done(e) => return Ok(e),
                crate::types::regexp::PatternCall::Plain {
                    obj: o,
                    args: a,
                    stmts,
                } => {
                    obj = o;
                    plain_args = a;
                    args = &plain_args;
                    pre = stmts;
                }
            }
        }
        use Intrinsic as I;
        // The methods taking regular expressions (the others are in
        // `prelude/string.ts`).
        let (op, params, required, ret): (Intrinsic, &[Ty], usize, Ty) = match name {
            "split" => (I::StrSplit, &[s, n], 0, Ty::array(Ty::Str)),
            "replace" => (I::StrReplace, &[s, s], 2, s),
            "replaceAll" => (I::StrReplaceAll, &[s, s], 2, s),
            _ => return Err(obj),
        };
        let Some(mut rest) = self.builtin_args(ctx, name, params, required, args, span) else {
            return Ok(error_expr(span));
        };
        rest.insert(0, obj);
        let e = self.intrinsic(op, rest, ret, span);
        if !pre.is_empty() {
            let ty = e.ty;
            return Ok(seq(pre, e, ty, span));
        }
        Ok(e)
    }

    /// Whether a value of type `from` can be coerced to `to` without error.
    pub(crate) fn can_coerce_to(&mut self, from: Ty, to: Ty) -> bool {
        if from == to || from == Ty::Never || to == Ty::Unknown {
            return true;
        }
        // (`NSHS_VERIFY_KINDS` tries those too, to check that.)
        let never = self.never_converts(from, to);
        if never && !self.verify_kinds {
            return false;
        }
        // (Warnings about dynamic paths do not count; interfaces opened by
        // the trial conversion stay closed.)
        let opened = self.opened_ifaces.len();
        self.probing += 1;
        let outer = std::mem::replace(&mut self.trial, true);
        let (_, diags) = crate::types::prof("can_coerce_to", || {
            self.speculate(|c| {
                c.coerce(mk(ExprKind::Const(Const::Null), from, Span::default()), to)
            })
        });
        self.trial = outer;
        self.probing -= 1;
        self.opened_ifaces.truncate(opened);
        let ok = !diags
            .iter()
            .any(|d| d.severity == crate::diagnostics::Severity::Error);
        assert!(!(ok && never), "`{from}` converts to `{to}`");
        ok
    }

    /// The index of the description of `ty` in `hir::Program::types`
    /// (the type-reflection primitive, `hir::Prim::TypeOf`), added on
    /// first use. Types the runtime library cannot build values of are
    /// described as `Other` with the reason.
    pub(crate) fn type_desc(&mut self, ty: Ty) -> u32 {
        if let Some(&i) = self.type_descs.get(&ty) {
            return i;
        }
        // Reserved first, so recursive types refer back to it.
        let id = self.types.len() as u32;
        self.types.push(hir::TypeDesc::Unknown);
        self.type_descs.insert(ty, id);
        let other = |why: String| hir::TypeDesc::Other {
            name: ty.to_string(),
            why,
        };
        let desc = if ty == Ty::Unknown || ty == Ty::Any {
            hir::TypeDesc::Unknown
        } else if let Some(arr) = ty.tuple_array() {
            // (A tuple stored as an array.)
            let elem = arr.elem().expect("array type");
            let elems = ty.tuple_fields().unwrap_or_default();
            hir::TypeDesc::Array {
                elem: self.type_desc(elem),
                elem_ty: elem,
                tuple: elems.into_iter().map(|e| self.type_desc(e)).collect(),
            }
        } else if ty.is_nullable() {
            let inner = ty.non_null();
            if inner == Ty::Never {
                other("no non-null type".into())
            } else {
                let members = ty.members();
                hir::TypeDesc::OrNullish {
                    inner: self.type_desc(inner),
                    null: members.contains(&Ty::Null),
                    undefined: members.contains(&Ty::Undefined),
                }
            }
        } else {
            match ty.kind() {
                hir::TyKind::F64
                | hir::TyKind::F32
                | hir::TyKind::I32
                | hir::TyKind::I64
                | hir::TyKind::U8
                | hir::TyKind::Bool
                | hir::TyKind::Str => hir::TypeDesc::Value(ty),
                hir::TyKind::Literal(base, values) if *base == Ty::Str => hir::TypeDesc::StrIn(
                    values
                        .iter()
                        .filter_map(|v| match v {
                            hir::Lit::Str(s) => Some(s.clone()),
                            _ => None,
                        })
                        .collect(),
                ),
                hir::TyKind::Literal(base, values) if *base == Ty::F64 => hir::TypeDesc::NumIn(
                    values
                        .iter()
                        .filter_map(|v| match v {
                            hir::Lit::Num(bits) => Some(*bits),
                            _ => None,
                        })
                        .collect(),
                ),
                hir::TyKind::Literal(_, values) => match values[..] {
                    [hir::Lit::Bool(b)] => hir::TypeDesc::BoolIs(b),
                    _ => hir::TypeDesc::Value(Ty::Bool),
                },
                hir::TyKind::Array(elem) | hir::TyKind::ReadonlyArray(elem) => hir::TypeDesc::Array {
                    elem: self.type_desc(*elem),
                    elem_ty: *elem,
                    tuple: Vec::new(),
                },
                hir::TyKind::Dict(value) => hir::TypeDesc::Dict {
                    value: self.type_desc(*value),
                    value_ty: *value,
                },
                hir::TyKind::Union(members) => {
                    hir::TypeDesc::Union(members.iter().map(|m| self.type_desc(*m)).collect())
                }
                hir::TyKind::Object(..) | hir::TyKind::Interface(_) => {
                    match self.members_of(ty) {
                        None => other("its members are not known".into()),
                        Some(members) => {
                            // Properties a class implements with accessors
                            // (`get#p` / `set#p`) are properties here too.
                            let mut all = members.fields.clone();
                            let mut method = None;
                            for (name, params, ret) in &members.methods {
                                if let Some(p) = name.getter_of().filter(|_| params.is_empty()) {
                                    if !all.iter().any(|f| f.0 == p) {
                                        all.push((p.to_owned(), *ret, false));
                                    }
                                } else if !name.is_setter() {
                                    method.get_or_insert(name.clone());
                                }
                            }
                            if let Some(m) = method {
                                other(format!("`{ty}` has method `{m}`"))
                            } else {
                                let fields = all
                                    .iter()
                                    .map(|(name, fty, _)| (name.clone(), self.type_desc(*fty)))
                                    .collect();
                                let shape = ty.object_like(
                                    all.iter().map(|(n, t, _)| (n.clone(), *t)).collect(),
                                );
                                let order: Vec<String> = all.iter().map(|f| f.0.clone()).collect();
                                let class = self.shape_class(shape, &order);
                                hir::TypeDesc::Object {
                                    others: members.index.map(|t| self.type_desc(t)),
                                    class: hir::ClassId(class as u32),
                                    fields,
                                }
                            }
                        }
                    }
                }
                hir::TyKind::Class(_) if self.literals_of_type(ty).is_some() => {
                    let (class, fields) = self.literals_of_type(ty).expect("checked above");
                    hir::TypeDesc::Object {
                        others: None,
                        class,
                        fields: (fields.into_iter())
                            .map(|(name, ty)| (name, self.type_desc(ty)))
                            .collect(),
                    }
                }
                _ => other(
                    "only numbers, booleans, strings, their literal types, arrays, records, object types, interfaces and their unions are described".into(),
                ),
            }
        };
        self.types[id as usize] = desc;
        id
    }

    /// `new Array<T>(...)`: with one numeric argument, `n` elements, all
    /// `undefined` (nshs has no holes); otherwise
    /// an array of the arguments. `new Array(n).fill(v)` is rewritten
    /// before (see `array_fill`).
    pub(crate) fn new_array(
        &mut self,
        ctx: &mut FnCtx,
        type_args: &[ast::TypeExpr],
        args: &[ast::Expr],
        expected: Option<Ty>,
        span: Span,
    ) -> hir::Expr {
        let ex = |kind| ast::Expr { kind, span };
        let spread = |a: &ast::Expr| matches!(a.kind, ast::ExprKind::Spread(_));
        let elem = match type_args.first() {
            Some(t) => self.resolve_type(t),
            // (`any`, as in TypeScript; the elements given have theirs.)
            None => match (expected.and_then(|t| t.non_null().elem()), args) {
                (Some(t), _) => t,
                // (As many as the array has: its elements' type.)
                (None, items) if items.iter().any(spread) => {
                    let literal = ex(ast::ExprKind::Array(items.to_vec()));
                    let (ty, _) = self.speculate(|c| c.check_expr(ctx, &literal, None).ty);
                    ty.elem().unwrap_or(Ty::Any)
                }
                (None, [] | [_]) => Ty::Any,
                (None, items) => {
                    let literal = ex(ast::ExprKind::Array(items.to_vec()));
                    return self.check_expr(ctx, &literal, None);
                }
            },
        };
        if elem == Ty::Error {
            return error_expr(span);
        }
        if args.iter().any(spread) {
            return self.new_array_of_spread(ctx, elem, args, span);
        }
        if let [n] = args {
            let mut stmts = Vec::new();
            let x = self.check_expr(ctx, n, None);
            if x.ty.is_numeric() {
                let zero = match elem {
                    // (Slots not assigned yet are `undefined`, in the
                    // element's representation.)
                    t if t.repr() == Ty::F64 || t.repr() == Ty::Bool => {
                        mk(ExprKind::Const(Const::Undefined), t, span)
                    }
                    t if t.is_numeric() => self.literal(0.0, true, Some(t), span),
                    Ty::Unknown | Ty::Any => mk(ExprKind::Const(Const::Undefined), elem, span),
                    // Elements that may be `undefined` (or `null`): that value.
                    t if t.has_member(Ty::Undefined) => {
                        mk(ExprKind::Const(Const::Undefined), t, span)
                    }
                    t if t.has_member(Ty::Null) => mk(ExprKind::Const(Const::Null), t, span),
                    // References (`string[]`, objects): slots not assigned yet
                    // (read with a check, see `checked_elem`).
                    t if t.is_reference() && !t.is_dynamic() => {
                        mk(ExprKind::Const(Const::Undefined), t, span)
                    }
                    t => {
                        self.diags.push(
                            crate::diagnostics::Diagnostic::error(
                                codes::NOT_IMPLEMENTED,
                                format!("`new Array<{t}>(n)` is not supported"),
                            )
                            .with_span(span)
                            .with_help("use `new Array<T>(n).fill(value)` or `Array.from({ length: n }, f)`"),
                        );
                        return error_expr(span);
                    }
                };
                return self.call_prelude_static_hir(
                    crate::types::prelude::PreludeClass::Array,
                    "newFilled",
                    &[elem],
                    vec![x, zero],
                    span,
                );
            }
            let counts = x.ty.is_dynamic() || x.ty.members().iter().any(|m| m.is_numeric());
            let v = self.bind_temp(ctx, x, &mut stmts);
            let mut array = ex(ast::ExprKind::Array(vec![v.clone()]));
            // (A number or the element, as it is when it runs.)
            if counts {
                let internal = |ty: Ty| ast::TypeExpr::Internal(ty.to_raw(), span);
                let count = ex(ast::ExprKind::As {
                    expr: Box::new(v.clone()),
                    ty: internal(Ty::F64),
                });
                array = ex(ast::ExprKind::Cond {
                    cond: Box::new(ex(ast::ExprKind::Binary {
                        op: ast::BinaryOp::Eq,
                        lhs: Box::new(ex(ast::ExprKind::Unary {
                            op: ast::UnaryOp::TypeOf,
                            expr: Box::new(v),
                        })),
                        rhs: Box::new(ex(ast::ExprKind::Str("number".into()))),
                    })),
                    then: Box::new(ex(ast::ExprKind::New {
                        class: ast::Ident {
                            name: "Array".into(),
                            span,
                        },
                        type_args: vec![internal(elem)],
                        args: vec![count],
                    })),
                    else_: Box::new(array),
                });
            }
            let value = self.check_expr(ctx, &array, Some(Ty::array(elem)));
            let ty = value.ty;
            return seq(stmts, value, ty, span);
        }
        self.check_expr(
            ctx,
            &ex(ast::ExprKind::Array(args.to_vec())),
            Some(Ty::array(elem)),
        )
    }

    /// `new Array(...xs)` with elements of type `elem`: the elements, or as
    /// many as the only one says, a number.
    fn new_array_of_spread(
        &mut self,
        ctx: &mut FnCtx,
        elem: Ty,
        args: &[ast::Expr],
        span: Span,
    ) -> hir::Expr {
        let ex = |kind| ast::Expr { kind, span };
        let array = Ty::array(elem);
        let list = ex(ast::ExprKind::Array(args.to_vec()));
        let list = self.check_expr_coerce(ctx, &list, array);
        if !elem.is_dynamic() && !elem.members().iter().any(|m| m.is_numeric()) {
            return list;
        }
        let mut stmts = Vec::new();
        let list = self.bind_temp(ctx, list, &mut stmts);
        let name = |name: &str| ast::Ident {
            name: name.into(),
            span,
        };
        let internal = |ty: Ty| ast::TypeExpr::Internal(ty.to_raw(), span);
        let first = ex(ast::ExprKind::Index {
            object: Box::new(list.clone()),
            index: Box::new(crate::types::destructure::number(0, span)),
            optional: false,
        });
        let equal = |lhs: ast::Expr, rhs: ast::Expr| {
            Box::new(ex(ast::ExprKind::Binary {
                op: ast::BinaryOp::Eq,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            }))
        };
        let length = ex(ast::ExprKind::Member {
            object: Box::new(list.clone()),
            property: name("length"),
            optional: false,
        });
        let one = equal(length, crate::types::destructure::number(1, span));
        let kind = ex(ast::ExprKind::Unary {
            op: ast::UnaryOp::TypeOf,
            expr: Box::new(first.clone()),
        });
        let number = equal(kind, ex(ast::ExprKind::Str("number".into())));
        let count = ex(ast::ExprKind::As {
            expr: Box::new(first),
            ty: internal(Ty::F64),
        });
        let sized = ex(ast::ExprKind::New {
            class: name("Array"),
            type_args: vec![internal(elem)],
            args: vec![count],
        });
        let value = ex(ast::ExprKind::Cond {
            cond: Box::new(ex(ast::ExprKind::Logical {
                op: ast::LogicalOp::And,
                lhs: one,
                rhs: number,
            })),
            then: Box::new(sized),
            else_: Box::new(list),
        });
        let value = self.check_expr(ctx, &value, Some(array));
        let ty = value.ty;
        seq(stmts, value, ty, span)
    }

    /// `new Array<T>(n).fill(v)` -> `__Array.newFilled<T>(n, v)` directly in
    /// HIR.
    pub(crate) fn array_fill(&mut self, ctx: &mut FnCtx, e: &ast::Expr) -> Option<hir::Expr> {
        let ast::ExprKind::Call { callee, args, .. } = &e.kind else {
            return None;
        };
        let [v] = args.as_slice() else {
            return None;
        };
        let ast::ExprKind::Member {
            object,
            property,
            optional: false,
        } = &callee.kind
        else {
            return None;
        };
        if property.name != "fill" {
            return None;
        }
        // (`Array(n)` is `new Array(n)`.)
        let called = match &object.kind {
            ast::ExprKind::Call {
                callee,
                type_args,
                args,
                ..
            } => self.called_class(ctx, callee, type_args, args),
            _ => None,
        };
        let ast::ExprKind::New {
            class,
            type_args,
            args: new_args,
        } = &called.as_ref().unwrap_or(object).kind
        else {
            return None;
        };
        let [n] = new_args.as_slice() else {
            return None;
        };
        if class.name != "Array"
            || !matches!(
                self.lookup(ctx, "Array"),
                None | Some(crate::types::Binding::Namespace(_))
            )
        {
            return None;
        }
        // (Without type arguments, the elements are those of the expected
        // array type: `const t: (number | undefined)[] = new
        // Array(n).fill(undefined)`.)
        if type_args.is_empty() {
            let elem = self
                .call_expected
                .filter(|(s, _)| *s == e.span)
                .and_then(|(_, t)| {
                    let mut arrays = t.members().into_iter().filter_map(|m| m.elem());
                    match (arrays.next(), arrays.next()) {
                        (Some(a), None) => Some(a),
                        _ => None,
                    }
                });
            if let Some(elem) = elem {
                self.call_expected = None;
                let count = self.check_expr(ctx, n, None);
                let count = self.coerce(count, Ty::F64);
                let value = self.check_expr_coerce(ctx, v, elem);
                return Some(self.call_prelude_static_hir(
                    crate::types::prelude::PreludeClass::Array,
                    "newFilled",
                    &[elem],
                    vec![count, value],
                    e.span,
                ));
            }
        }
        Some(self.call_prelude_static_ast(
            ctx,
            crate::types::prelude::PreludeClass::Array,
            "newFilled",
            type_args,
            &[n.clone(), v.clone()],
            e.span,
        ))
    }
}
