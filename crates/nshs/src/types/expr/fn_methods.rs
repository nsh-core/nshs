//! `call`, `apply` and `bind` of functions.
//!
//! A function has no `this` of its own unless it is declared with a `this`
//! parameter, so the receiver given is only evaluated. One declared with it
//! at the top level is a function whose first parameter is `this`; others
//! take what the call leaves for them (see `ast::Module::receivers`).

use crate::{
    diagnostics::{codes, Span},
    hir,
    hir::{ExprKind, Place, Ty},
    syntax::ast,
    types::{
        destructure::name_expr,
        hir_build::{error_expr, is_callable, mk, seq},
        Binding, Checker, FnCtx,
    },
};

/// The name of the parameter `this: T`.
const THIS_PARAM: &str = "#this";

/// Whether evaluating `e` does nothing.
fn is_plain(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Ident(_)
        | ast::ExprKind::This
        | ast::ExprKind::Null
        | ast::ExprKind::Str(_)
        | ast::ExprKind::Number { .. }
        | ast::ExprKind::Bool(_) => true,
        ast::ExprKind::As { expr, .. } => is_plain(expr),
        _ => false,
    }
}

/// `e as any[]`.
fn any_array(e: ast::Expr) -> ast::Expr {
    let span = e.span;
    let any = ast::Ident {
        name: "any".into(),
        span,
    };
    let kind = ast::ExprKind::As {
        expr: Box::new(e),
        ty: ast::TypeExpr::Array(Box::new(ast::TypeExpr::Named(any)), span),
    };
    ast::Expr { kind, span }
}

/// Whether `e` is written `null` or `undefined`.
fn is_nullish(e: &ast::Expr) -> bool {
    match &e.kind {
        ast::ExprKind::Null => true,
        ast::ExprKind::Ident(id) => id.name == "undefined",
        _ => false,
    }
}

/// How a function that `bind` gives calls the one bound.
#[derive(Clone, Copy)]
enum Bound {
    /// The value, which the receiver does not matter to.
    Value,
    /// The value, with the receiver.
    Receiver,
    /// By its name with the receiver: a method of another object, or a
    /// function declared with a `this` parameter.
    Named { takes_this: bool },
}

/// Whether `a` and `b` are the same names and properties (`this.x`).
fn same_path(a: &ast::Expr, b: &ast::Expr) -> bool {
    match (&a.kind, &b.kind) {
        (ast::ExprKind::This, ast::ExprKind::This) => true,
        (ast::ExprKind::Ident(a), ast::ExprKind::Ident(b)) => a.name == b.name,
        (
            ast::ExprKind::Member {
                object: a,
                property: p,
                ..
            },
            ast::ExprKind::Member {
                object: b,
                property: q,
                ..
            },
        ) => p.name == q.name && same_path(a, b),
        _ => false,
    }
}

/// The arguments `f.apply(x, list)` passes.
pub(super) fn applied(list: &ast::Expr) -> Vec<ast::Expr> {
    match &list.kind {
        ast::ExprKind::Array(items) => items.clone(),
        ast::ExprKind::Null => Vec::new(),
        ast::ExprKind::Ident(id) if id.name == "undefined" => Vec::new(),
        _ => vec![ast::Expr {
            kind: ast::ExprKind::Spread(Box::new(list.clone())),
            span: list.span,
        }],
    }
}

/// `Array.prototype.m` for `[].m`, and of `""` and `{}`.
fn method_of_literal(function: &ast::Expr) -> Option<ast::Expr> {
    let ast::ExprKind::Member {
        object, property, ..
    } = &function.kind
    else {
        return None;
    };
    let class = match &object.kind {
        ast::ExprKind::Array(items) if items.is_empty() => "Array",
        ast::ExprKind::Object(props) if props.is_empty() => "Object",
        ast::ExprKind::Str(_) => "String",
        _ => return None,
    };
    let prototype = ast::Ident {
        name: "prototype".into(),
        span: object.span,
    };
    let class = member(name_expr(class, object.span), &prototype);
    Some(member(class, property))
}

fn member(object: ast::Expr, property: &ast::Ident) -> ast::Expr {
    let span = property.span;
    ast::Expr {
        kind: ast::ExprKind::Member {
            object: Box::new(object),
            property: property.clone(),
            optional: false,
        },
        span,
    }
}

/// `object.method(args)`.
fn method_call(
    object: ast::Expr,
    method: &ast::Ident,
    args: &[ast::Expr],
    span: Span,
) -> ast::Expr {
    call_expr(member(object, method), args.to_vec(), span)
}

/// `const #given = __takeReceiver();`: the object a function was called on.
fn take_receiver(span: Span) -> ast::Stmt {
    let take = ast::Ident::prelude("__takeReceiver", span);
    let take = ast::Expr {
        kind: ast::ExprKind::Ident(take),
        span,
    };
    let kind = ast::StmtKind::Let {
        kind: ast::LetKind::Const,
        name: ast::Ident {
            name: "#given".into(),
            span,
        },
        ty: None,
        init: Some(call_expr(take, Vec::new(), span)),
    };
    ast::Stmt { kind, span }
}

fn typed_param(name: &str, ty: Ty, rest: bool, span: Span) -> ast::Param {
    ast::Param {
        name: ast::Ident {
            name: name.into(),
            span,
        },
        ty: Some(ast::TypeExpr::Internal(ty.to_raw(), span)),
        optional: false,
        default: None,
        rest,
        pattern: None,
        span,
    }
}

/// The function `(params) => { return call; }` of a method `name`, `call` of
/// the receiver `#given`.
fn receiver_function(
    name: &ast::Ident,
    params: Vec<ast::Param>,
    call: ast::Expr,
    span: Span,
) -> ast::Expr {
    let result = ast::Stmt {
        kind: ast::StmtKind::Return(Some(call)),
        span,
    };
    let kind = ast::ExprKind::Lambda(Box::new(ast::Lambda {
        name: None,
        inferred_name: Some(name.name.clone()),
        params,
        ret: None,
        body: ast::LambdaBody::Block(ast::Block {
            stmts: vec![take_receiver(span), result].into(),
            span,
        }),
        is_arrow: true,
        is_async: false,
        is_generator: false,
        span,
    }));
    ast::Expr { kind, span }
}

/// `C.prototype.m`, `prototype` that of `C`, as a function: of a method with
/// the parameters `params`, the last with `rest` a rest parameter, for an
/// object of type `this`.
pub(super) fn method_function(
    prototype: &ast::Expr,
    method: &ast::Ident,
    (this, params, rest): (Ty, Vec<(Ty, bool)>, bool),
    span: Span,
) -> ast::Expr {
    let given = ast::Expr {
        kind: ast::ExprKind::As {
            expr: Box::new(name_expr("#given", span)),
            ty: ast::TypeExpr::Internal(this.to_raw(), span),
        },
        span,
    };
    let mut args = vec![given];
    let last = params.len();
    let mut names = Vec::new();
    for (i, (ty, optional)) in params.into_iter().enumerate() {
        let name = format!("#a{i}");
        let value = name_expr(&name, span);
        let rest = rest && i + 1 == last;
        args.push(match rest {
            true => ast::Expr {
                kind: ast::ExprKind::Spread(Box::new(value)),
                span,
            },
            false => value,
        });
        names.push(ast::Param {
            optional,
            ..typed_param(&name, ty, rest, span)
        });
    }
    let how = ast::Ident {
        name: "call".into(),
        span,
    };
    let call = method_call(member(prototype.clone(), method), &how, &args, span);
    receiver_function(method, names, call, span)
}

/// The method `method` of whatever a function is called on (of `own` when
/// called without a receiver), as a function.
pub(super) fn method_by_name(method: &ast::Ident, own: Option<ast::Expr>, span: Span) -> ast::Expr {
    method_of(method, own, name_expr("#given", span), span)
}

/// The method `method` of `Array.prototype`, as a function.
pub(super) fn array_method(method: &ast::Ident, span: Span) -> ast::Expr {
    let e = |kind| ast::Expr { kind, span };
    let args = vec![
        name_expr("#given", span),
        e(ast::ExprKind::Str(method.name.clone())),
        e(ast::ExprKind::Bool(changes_array(&method.name))),
    ];
    let given = crate::types::destructure::prelude_call("__borrower", args, span);
    method_of(method, None, given, span)
}

/// Whether the method `name` of arrays changes the array it is called on.
pub(super) fn changes_array(name: &str) -> bool {
    matches!(
        name,
        "copyWithin"
            | "fill"
            | "pop"
            | "push"
            | "reverse"
            | "shift"
            | "sort"
            | "splice"
            | "unshift"
    )
}

/// See [`method_by_name`]; `given`: what it is called on.
fn method_of(
    method: &ast::Ident,
    own: Option<ast::Expr>,
    given: ast::Expr,
    span: Span,
) -> ast::Expr {
    let e = |kind| ast::Expr { kind, span };
    let object = match own {
        None => given,
        Some(own) => e(ast::ExprKind::Cond {
            cond: Box::new(e(ast::ExprKind::Binary {
                op: ast::BinaryOp::Ne,
                lhs: Box::new(given.clone()),
                rhs: Box::new(name_expr("undefined", span)),
            })),
            then: Box::new(given),
            else_: Box::new(e(ast::ExprKind::As {
                expr: Box::new(own),
                ty: ast::TypeExpr::Internal(Ty::Any.to_raw(), span),
            })),
        }),
    };
    let rest = ast::Expr {
        kind: ast::ExprKind::Spread(Box::new(name_expr("#a", span))),
        span,
    };
    let mut params = vec![typed_param("#a", Ty::array(Ty::Any), true, span)];
    let mut args = vec![rest];
    // (Of a function: the receiver comes first.)
    if matches!(method.name.as_str(), "call" | "apply" | "bind") {
        params.insert(0, typed_param("#t", Ty::Any, false, span));
        args.insert(0, name_expr("#t", span));
    }
    let call = method_call(object, method, &args, span);
    receiver_function(method, params, call, span)
}

/// The body of a method used as a value: `call`, or the method of the
/// receiver it was called with (`f.call(x)`), giving a `ret`.
fn on_receiver(
    call: ast::Expr,
    (object, method): (ast::Expr, &ast::Ident),
    args: &[ast::Expr],
    (this, ret): (Ty, Ty),
    span: Span,
) -> ast::LambdaBody {
    let e = |kind| ast::Expr { kind, span };
    let s = |kind| ast::Stmt { kind, span };
    let given = name_expr("#given", span);
    let converted = |x: ast::Expr, ty: Ty| match ty {
        Ty::Void | Ty::Never | Ty::Any => x,
        _ => e(ast::ExprKind::As {
            expr: Box::new(x),
            ty: ast::TypeExpr::Internal(ty.to_raw(), span),
        }),
    };
    let of_given = match this.is_structural() {
        true => {
            let call = ast::Ident {
                name: "call".into(),
                span,
            };
            let args = [std::slice::from_ref(&given), args].concat();
            method_call(member(object, method), &call, &args, span)
        }
        false => method_call(converted(given.clone(), this), method, args, span),
    };
    let of_given = converted(of_given, ret);
    let stmts = vec![
        take_receiver(span),
        s(ast::StmtKind::If {
            cond: e(ast::ExprKind::Binary {
                op: ast::BinaryOp::Ne,
                lhs: Box::new(given),
                rhs: Box::new(name_expr("undefined", span)),
            }),
            then: Box::new(s(ast::StmtKind::Return(Some(of_given)))),
            else_: None,
        }),
        s(ast::StmtKind::Return(Some(call))),
    ];
    ast::LambdaBody::Block(ast::Block {
        stmts: stmts.into(),
        span,
    })
}

fn number(n: usize, span: Span) -> ast::Expr {
    let kind = ast::ExprKind::Number {
        value: n as f64,
        is_int: true,
    };
    ast::Expr { kind, span }
}

fn call_expr(callee: ast::Expr, args: Vec<ast::Expr>, span: Span) -> ast::Expr {
    ast::Expr {
        kind: ast::ExprKind::Call {
            callee: Box::new(callee),
            type_args: Vec::new(),
            args,
            optional: false,
        },
        span,
    }
}

impl Checker<'_> {
    /// Whether `func` is declared with a `this` parameter (and no method of
    /// a prototype).
    pub(crate) fn takes_this(&self, func: hir::FuncId) -> bool {
        let crate::types::FuncSource::Function(i) = self.funcs[func.0 as usize].source else {
            return false;
        };
        let ast::Item::Function(f) = &self.module.items[i] else {
            return false;
        };
        f.proto.is_none() && (f.params.first()).is_some_and(|p| p.name.name == THIS_PARAM)
    }

    /// `f.call(x, ...)`, `f.apply(x, list)` and `f.bind(x, ...)` of a
    /// function; `None` when `function` is something else.
    pub(super) fn function_method_call(
        &mut self,
        ctx: &mut FnCtx,
        function: &ast::Expr,
        how: &ast::Ident,
        args: &[ast::Expr],
        span: Span,
    ) -> Option<hir::Expr> {
        if !matches!(how.name.as_str(), "call" | "apply" | "bind")
            || matches!(args.first(), Some(a) if matches!(a.kind, ast::ExprKind::Spread(_)))
        {
            return None;
        }
        if let [empty, rest @ ..] = args {
            // (`[]` is an `any[]`.)
            if matches!(&empty.kind, ast::ExprKind::Array(items) if items.is_empty()) {
                let args = [&[any_array(empty.clone())], rest].concat();
                return self.function_method_call(ctx, function, how, &args, span);
            }
        }
        if let Some(method) = method_of_literal(function) {
            return Some(self.check_expr(ctx, &method_call(method, how, args, span), None));
        }
        if let Some(call) = self.function_with_properties(ctx, function, how) {
            return self.function_method_call(ctx, &call, how, args, span);
        }
        let declared = match &function.kind {
            ast::ExprKind::Ident(id) => match self.resolve_name(ctx, &id.name) {
                Some(Binding::Func(f)) => Some(f),
                _ => None,
            },
            _ => None,
        };
        let takes_this = declared.is_some_and(|f| self.takes_this(f));
        let method = self.method_named(ctx, function);
        let generic = declared.is_some_and(|f| !self.funcs[f.0 as usize].type_params.is_empty());
        let undefined = name_expr("undefined", span);
        let (receiver, rest) = match args.split_first() {
            Some((x, rest)) => (x, rest),
            None => (&undefined, args),
        };
        let own = method.is_some_and(|object| same_path(object, receiver));
        let borrowed = match &function.kind {
            // The callable part of a function with properties must keep the
            // receiver when binding through a property of another value.
            ast::ExprKind::Member { property, .. } => {
                (how.name == "bind" && property.name == ast::CALL_MEMBER)
                    || self.borrowed_methods.contains(&property.name)
            }
            // (What `bind_function` evaluated, for one that may take it.)
            ast::ExprKind::Ident(id) => id.name.starts_with("#tmp"),
            _ => false,
        };
        let may_take =
            self.module.receivers || borrowed || declared.is_none() && self.module.calls_values;
        if how.name != "bind" {
            if method.is_none() && !takes_this && !generic {
                self.type_of_function(ctx, function)?;
            }
            let rest = match (how.name.as_str(), rest) {
                ("apply", [list, ..]) => applied(list),
                _ => rest.to_vec(),
            };
            if takes_this {
                let args = [vec![receiver.clone()], rest].concat();
                self.passing_this = true;
                return Some(self.call(ctx, function, &[], &args, span));
            }
            if method.is_some() && !own {
                return self.borrowed_method_call(ctx, function, receiver, &rest, span);
            }
            if !own && may_take && !is_nullish(receiver) {
                return Some(self.call_with_receiver(ctx, function, receiver, rest, span));
            }
            let call = self.check_expr(ctx, &call_expr(function.clone(), rest, span), None);
            if is_plain(receiver) || own {
                return Some(call);
            }
            let receiver = self.check_expr(ctx, receiver, None);
            let ty = call.ty;
            return Some(seq(vec![hir::Stmt::Expr(receiver)], call, ty, span));
        }
        // (A function evaluated once, to call without the receiver?)
        let how = match (own, method) {
            (true, _) => Bound::Value,
            (false, None) if takes_this => Bound::Named { takes_this },
            (false, Some(_)) => Bound::Named { takes_this },
            (false, None) if may_take => Bound::Receiver,
            (false, None) => Bound::Value,
        };
        self.bind_function(ctx, function, receiver, rest, how)
    }

    /// The name of the function that is the value of `func`, one declared with
    /// a `this` parameter.
    pub(super) fn value_of_this_function(&self, func: hir::FuncId) -> String {
        let crate::types::FuncSource::Function(i) = self.funcs[func.0 as usize].source else {
            unreachable!("a function declared");
        };
        let ast::Item::Function(f) = &self.module.items[i] else {
            unreachable!("a function declared");
        };
        format!("{}{}", f.name.name, ast::THIS_VALUE)
    }

    /// Whether `name` of a value of type `ty` may hold a function (and is no
    /// method), which may use the object it is called on.
    pub(super) fn function_field(&mut self, ty: Ty, name: &str) -> bool {
        match self.class_index(ty) {
            Some(c) => {
                let field = self.classes[c].field(name).map(|f| f.1.ty);
                let is_method = field.is_some() || self.classes[c].method(name).is_some();
                let read = match is_method {
                    true => field,
                    false => self.class_getter_type(c, name),
                };
                read.is_some_and(|t| {
                    t.members()
                        .into_iter()
                        .any(|m| is_callable(m) || self.has_call_member(m))
                })
            }
            // (What an interface calls a method may be a property's.)
            None => ty == Ty::Any || ty.is_structural(),
        }
    }

    /// Whether `ty` is an object type with a callable `#call` member (an
    /// expando).
    fn has_call_member(&self, ty: Ty) -> bool {
        if let Some(c) = self.class_index(ty) {
            return self.classes[c].field(ast::CALL_MEMBER).is_some();
        }
        matches!(
            ty.kind(),
            crate::hir::TyKind::Object(fields, _)
                if fields.iter().any(|f| f.0 == ast::CALL_MEMBER)
        )
    }

    /// Whether `name` of `ty` is a prelude callable expando (such as a method
    /// of `Object.prototype`), which expects its receiver via `__giveReceiver`
    /// even when user code declares no `this`-parameter functions.
    pub(super) fn prelude_callable_field(&self, ty: Ty, name: &str) -> bool {
        if matches!(
            self.prelude_get("Object.prototype"),
            Some(Binding::Global { id, .. }) if self.globals[id.0 as usize].ty == Some(ty)
        ) {
            return true;
        }
        let field_ty = if let Some(c) = self.class_index(ty) {
            self.classes[c].field(name).map(|(_, f)| f.ty)
        } else if let crate::hir::TyKind::Object(fields, _) = ty.kind() {
            fields.iter().find(|f| f.0 == name).map(|f| f.1)
        } else {
            None
        };
        let Some(field_ty) = field_ty else {
            return false;
        };
        if let Some(fc) = self.class_index(field_ty) {
            return self.classes[fc]
                .field(ast::CALL_MEMBER)
                .is_some_and(|(_, call)| self.in_prelude(call.span));
        }
        if let Some(Binding::Global { id, .. }) = self.prelude_get("Object.prototype") {
            if let Some(proto_ty) = self.globals[id.0 as usize].ty {
                if let crate::hir::TyKind::Object(fields, _) = proto_ty.kind() {
                    return fields.iter().any(|f| f.1 == field_ty);
                }
            }
        }
        false
    }

    /// Whether `name` is declared as a property of `ty` (no method) with a
    /// function of one signature.
    fn is_function_property(&mut self, ty: Ty, name: &str) -> bool {
        let property = match self.class_index(ty) {
            Some(c) => self.classes[c].field(name).map(|f| f.1.ty),
            None if ty.is_structural() => self.members_of(ty).and_then(|m| {
                let is_method = m.methods.iter().any(|m| m.0 == name);
                let field = m.fields.iter().find(|f| f.0 == name && !is_method);
                field.map(|f| f.1)
            }),
            None => None,
        };
        property.is_some_and(|t| {
            t.non_null().signature().is_some() && !self.is_generic_function_type(t.non_null())
        })
    }

    /// `object` of `function`, `object.f`, if the function that property has
    /// may use it as its `this`.
    pub(crate) fn receiver_of_field(
        &mut self,
        ctx: &mut FnCtx,
        function: &ast::Expr,
        object: &ast::Expr,
    ) -> Option<hir::Expr> {
        let ast::ExprKind::Member {
            property,
            optional: false,
            ..
        } = &function.kind
        else {
            return None;
        };
        if !self.module.receivers || matches!(object.kind, ast::ExprKind::Super) {
            return None;
        }
        // (A namespace's or a class's.)
        if let ast::ExprKind::Ident(id) = &object.kind {
            if matches!(
                self.lookup(ctx, &id.name),
                None | Some(Binding::Class(_) | Binding::Namespace(_) | Binding::HostNamespace(_))
            ) {
                return None;
            }
        }
        let (ty, diags) = self.speculate(|c| c.check_expr(ctx, object, None).ty);
        if diags.has_errors() || !self.function_field(ty, &property.name) {
            return None;
        }
        Some(self.check_expr(ctx, object, None))
    }

    /// `obj.f(args)` of a property holding a function that may use `obj` as
    /// its `this`.
    pub(super) fn field_call(
        &mut self,
        ctx: &mut FnCtx,
        obj: hir::Expr,
        property: &ast::Ident,
        args: &[ast::Expr],
        span: Span,
    ) -> hir::Expr {
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let object = self.bind_temp(ctx, obj, &mut stmts);
        let function = member(object.clone(), property);
        let call = self.call_with_receiver(ctx, &function, &object, args.to_vec(), span);
        ctx.scopes.pop();
        let ty = call.ty;
        seq(stmts, call, ty, span)
    }

    /// `obj.f!(args)`, as [`Self::field_call`].
    pub(super) fn non_null_field_call(
        &mut self,
        ctx: &mut FnCtx,
        obj: hir::Expr,
        function: &ast::Expr,
        args: &[ast::Expr],
        span: Span,
    ) -> hir::Expr {
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let object = self.bind_temp(ctx, obj, &mut stmts);
        let mut function = function.clone();
        if let ast::ExprKind::NonNull(f) = &mut function.kind {
            if let ast::ExprKind::Member { object: of, .. } = &mut f.kind {
                **of = object.clone();
            }
        }
        let f = self.check_expr(ctx, &function, None);
        let f = self.bind_temp(ctx, f, &mut stmts);
        let call = self.call_with_receiver(ctx, &f, &object, args.to_vec(), span);
        ctx.scopes.pop();
        let ty = call.ty;
        seq(stmts, call, ty, span)
    }

    /// `obj.f(args)` where `function`, `obj.f`, is known to be a function
    /// here (`if (obj.f) obj.f()`), as [`Self::field_call`]. (Names and
    /// members alone: reading it does nothing.)
    pub(super) fn narrowed_field_call(
        &mut self,
        ctx: &mut FnCtx,
        obj: hir::Expr,
        function: &ast::Expr,
        args: &[ast::Expr],
        span: Span,
    ) -> hir::Expr {
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let object = self.bind_temp(ctx, obj, &mut stmts);
        let f = self.check_expr(ctx, function, None);
        let f = self.bind_temp(ctx, f, &mut stmts);
        let call = self.call_with_receiver(ctx, &f, &object, args.to_vec(), span);
        ctx.scopes.pop();
        let ty = call.ty;
        seq(stmts, call, ty, span)
    }

    /// `f(args)` of a function that may use `receiver` as its `this`.
    fn call_with_receiver(
        &mut self,
        ctx: &mut FnCtx,
        function: &ast::Expr,
        receiver: &ast::Expr,
        mut args: Vec<ast::Expr>,
        span: Span,
    ) -> hir::Expr {
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let give = |this: ast::Expr| {
            let name = ast::Ident::prelude("__giveReceiver", span);
            let give = ast::Expr {
                kind: ast::ExprKind::Ident(name),
                span,
            };
            call_expr(give, vec![this], span)
        };
        let receiver = self.check_expr_coerce(ctx, receiver, Ty::Any);
        let receiver = self.bind_temp(ctx, receiver, &mut stmts);
        let give_it = self.check_expr(ctx, &give(receiver.clone()), None);
        let is_member = matches!(function.kind, ast::ExprKind::Member { .. });
        // (A method called by its name finds that of its object.)
        let rebound = match &function.kind {
            ast::ExprKind::Member {
                object, property, ..
            } if self.moved_methods.contains(&property.name) => {
                let of = self.speculate(|c| c.check_expr(ctx, object, None).ty).0;
                self.is_function_property(of, &property.name)
            }
            ast::ExprKind::Member { .. } => false,
            _ => true,
        };
        let is_member = is_member && !rebound;
        let own;
        let function = match rebound {
            false => function,
            true => {
                let f = self.check_expr(ctx, function, None);
                let f = self.bind_temp(ctx, f, &mut stmts);
                own = self.rebound(ctx, &f, &receiver, &mut stmts);
                &own
            }
        };
        let mark = self.diags.len();
        self.given_receiver = is_member;
        let of = call_expr(function.clone(), args.clone(), span);
        let mut call = self.check_expr(ctx, &of, None);
        self.given_receiver = false;
        if !self.has_errors_since(mark) && !self.give_in_call(ctx, &mut call, &give_it) {
            // (Evaluated before: what they call may take it.)
            self.diags.truncate(mark);
            for a in &mut args {
                // (Of an `any` value: what gives its elements is called too.)
                if let ast::ExprKind::Spread(list) = &a.kind {
                    if self
                        .speculate(|c| c.check_expr(ctx, list, None).ty.is_dynamic())
                        .0
                    {
                        let list = spread_list(a);
                        let list = self.check_expr_coerce(ctx, &list, Ty::array(Ty::Any));
                        *a = spread_of(self.bind_temp(ctx, list, &mut stmts));
                        continue;
                    }
                }
                let a = match &mut a.kind {
                    ast::ExprKind::Spread(list) => &mut **list,
                    _ => a,
                };
                if !is_plain(a) && !matches!(a.kind, ast::ExprKind::Lambda(_)) {
                    let value = self.check_expr(ctx, a, None);
                    *a = self.bind_temp(ctx, value, &mut stmts);
                }
            }
            stmts.push(hir::Stmt::Expr(give_it));
            self.given_receiver = is_member;
            call = self.check_expr(ctx, &call_expr(function.clone(), args, span), None);
            self.given_receiver = false;
        }
        let ty = call.ty;
        let after = self.check_expr(ctx, &give(name_expr("undefined", span)), None);
        let result = if matches!(ty, Ty::Void | Ty::Never) {
            stmts.push(hir::Stmt::Expr(call));
            stmts.push(hir::Stmt::Expr(after));
            mk(ExprKind::Const(hir::Const::Undefined), Ty::Undefined, span)
        } else {
            let result = self.bind_temp(ctx, call, &mut stmts);
            stmts.push(hir::Stmt::Expr(after));
            self.check_expr(ctx, &result, None)
        };
        ctx.scopes.pop();
        let ty = result.ty;
        seq(stmts, result, ty, span)
    }

    /// `f` as it is called on `receiver` (`__rebound` of the prelude), in a
    /// variable.
    fn rebound(
        &mut self,
        ctx: &mut FnCtx,
        f: &ast::Expr,
        receiver: &ast::Expr,
        stmts: &mut Vec<hir::Stmt>,
    ) -> ast::Expr {
        let ty = self.check_expr(ctx, f, None).ty;
        // (The method of that name of another object.)
        self.any_called_by_key |= !self.in_prelude(f.span);
        let args = vec![f.clone(), receiver.clone()];
        let call = crate::types::destructure::prelude_call("__rebound", args, f.span);
        let of = self.check_expr(ctx, &call, None);
        let of = self.bind_temp(ctx, of, stmts);
        let span = f.span;
        let itself = ast::ExprKind::Binary {
            op: ast::BinaryOp::Eq,
            lhs: Box::new(of.clone()),
            rhs: Box::new(name_expr("undefined", span)),
        };
        let itself = ast::Expr { kind: itself, span };
        let itself = self.check_expr(ctx, &itself, Some(Ty::Bool));
        let then = self.check_expr(ctx, f, None);
        let mut other = self.check_expr(ctx, &of, None);
        if ty != Ty::Any {
            other = self.cast_dynamic(other, ty);
        }
        let kind = ExprKind::Cond {
            cond: Box::new(itself),
            then: Box::new(then),
            else_: Box::new(other),
        };
        self.bind_temp(ctx, mk(kind, ty, span), stmts)
    }

    /// Runs `give` in `call` once its arguments are evaluated; `false` when
    /// it is no call of a function found at run time.
    fn give_in_call(&mut self, ctx: &mut FnCtx, call: &mut hir::Expr, give: &hir::Expr) -> bool {
        let last = match &mut call.kind {
            ExprKind::Convert(e)
            | ExprKind::BoxValue(e)
            | ExprKind::UnboxValue(e)
            | ExprKind::CheckedCast(e)
            | ExprKind::NonNull(e) => return self.give_in_call(ctx, e, give),
            ExprKind::Seq { value, .. } => return self.give_in_call(ctx, value, give),
            ExprKind::CallClosure { callee, args } => args.last_mut().unwrap_or(callee),
            ExprKind::CallIface { args, .. } => args.last_mut().expect("the object"),
            _ => return false,
        };
        let (ty, span) = (last.ty, last.span);
        let value = std::mem::replace(last, error_expr(span));
        self.temps += 1;
        let local = ctx.add_local(&format!("#tmp{}", self.temps), ty);
        let load = mk(ExprKind::Load(hir::Place::Local(local)), ty, span);
        let init = hir::Stmt::Let { local, init: value };
        *last = seq(vec![init, hir::Stmt::Expr(give.clone())], load, ty, span);
        true
    }

    /// The function of `object`, one with properties of its own of which
    /// none is called `how`.
    fn function_with_properties(
        &mut self,
        ctx: &mut FnCtx,
        object: &ast::Expr,
        how: &ast::Ident,
    ) -> Option<ast::Expr> {
        // (The function of one is a plain function.)
        let of = |e: &ast::Expr| matches!(&e.kind, ast::ExprKind::Member { property, .. } if property.name == ast::CALL_MEMBER);
        if of(object) {
            return None;
        }
        let passing = std::mem::replace(&mut self.passing_this, true);
        let (ty, _) = self.speculate(|c| c.check_expr(ctx, object, None).ty);
        self.passing_this = passing;
        if !ty.is_structural() && self.class_index(ty).is_none() {
            return None;
        }
        let members = self.members_of(ty)?;
        let has = |name: &str| {
            members.fields.iter().any(|f| f.0 == name)
                || members.methods.iter().any(|m| m.0 == name)
        };
        (has(ast::CALL_MEMBER) && !has(&how.name)).then(|| {
            let call = ast::Ident {
                name: ast::CALL_MEMBER.into(),
                span: object.span,
            };
            member(object.clone(), &call)
        })
    }

    /// The type of `function` as a value, a function type.
    fn type_of_function(&mut self, ctx: &mut FnCtx, function: &ast::Expr) -> Option<Ty> {
        let passing = std::mem::replace(&mut self.passing_this, true);
        let (ty, _) = self.speculate(|c| c.check_expr(ctx, function, None).ty);
        self.passing_this = passing;
        ty.signature().is_some().then_some(ty)
    }

    /// `x` of `x.m` when that is a method (of a class, an interface, an
    /// array or a string), which `this` matters to.
    fn method_named<'e>(&mut self, ctx: &mut FnCtx, e: &'e ast::Expr) -> Option<&'e ast::Expr> {
        let ast::ExprKind::Member {
            object, property, ..
        } = &e.kind
        else {
            return None;
        };
        if let ast::ExprKind::Ident(id) = &object.kind {
            let found = self.resolve_name(ctx, &id.name);
            let value = matches!(
                found,
                Some(Binding::Local { .. } | Binding::Global { .. } | Binding::Captured(_))
            );
            if !value {
                return None;
            }
        }
        let (ty, _) = self.speculate(|c| c.check_expr(ctx, object, None).ty);
        let name = &property.name;
        let is_method = if let Some(c) = self.class_index(ty) {
            let class = &self.classes[c];
            class.method(name).is_some() || class.generic_methods.iter().any(|g| g.name == *name)
        } else if ty.is_structural() {
            (self.members_of(ty)).is_some_and(|m| m.methods.iter().any(|m| m.0 == *name))
        } else {
            crate::types::proto::proto_class(ty).is_some()
        };
        is_method.then_some(&**object)
    }

    /// `a.m.call(b, ...)`: the method of `a`'s class on `b`.
    fn borrowed_method_call(
        &mut self,
        ctx: &mut FnCtx,
        function: &ast::Expr,
        receiver: &ast::Expr,
        args: &[ast::Expr],
        span: Span,
    ) -> Option<hir::Expr> {
        let ast::ExprKind::Member {
            object, property, ..
        } = &function.kind
        else {
            return None;
        };
        let (ty, _) = self.speculate(|c| c.check_expr(ctx, object, None).ty);
        let names = match (self.class_index(ty), crate::types::proto::proto_class(ty)) {
            (Some(c), _) => self.class_names(Some(c)),
            (None, Some(name)) => vec![name.to_string()],
            (None, None) => {
                return Some(self.lent_method_call(ctx, (object, property), receiver, args, span))
            }
        };
        Some(self.class_method_on(ctx, &names, property, receiver, args, span))
    }

    /// `a.m.call(b, ...)` for an `a` of an interface type: a function of
    /// `a` itself called with `b`, or the method of the class both are of.
    fn lent_method_call(
        &mut self,
        ctx: &mut FnCtx,
        (object, method): (&ast::Expr, &ast::Ident),
        receiver: &ast::Expr,
        args: &[ast::Expr],
        span: Span,
    ) -> hir::Expr {
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let of = self.check_expr(ctx, object, None);
        let ty = of.ty;
        let of = self.bind_temp(ctx, of, &mut stmts);
        let receiver = self.check_expr_coerce(ctx, receiver, Ty::Any);
        let receiver = self.bind_temp(ctx, receiver, &mut stmts);
        let name = ast::Expr {
            kind: ast::ExprKind::Str(method.name.clone()),
            span,
        };
        let lender = ast::Ident::prelude("__lender", span);
        let lender = ast::Expr {
            kind: ast::ExprKind::Ident(lender),
            span,
        };
        let object = call_expr(lender, vec![of, receiver.clone(), name], span);
        let object = self.check_expr(ctx, &object, None);
        let object = self.cast_dynamic(object, ty);
        let object = self.bind_temp(ctx, object, &mut stmts);
        let function = member(object, method);
        let call = self.call_with_receiver(ctx, &function, &receiver, args.to_vec(), span);
        ctx.scopes.pop();
        let ty = call.ty;
        seq(stmts, call, ty, span)
    }

    /// `f.bind(x, args...)`: a function calling `f`, evaluated once as the
    /// arguments are.
    fn bind_function(
        &mut self,
        ctx: &mut FnCtx,
        function: &ast::Expr,
        receiver: &ast::Expr,
        args: &[ast::Expr],
        how: Bound,
    ) -> Option<hir::Expr> {
        let span = function.span;
        let ty = self.type_of_function(ctx, function)?;
        let (mut params, ret) = ty.signature()?;
        if matches!(how, Bound::Named { takes_this: true }) {
            params = &params[1..];
        }
        let mut stmts = Vec::new();
        let mut callee = function.clone();
        let mut given = Vec::new();
        if !matches!(how, Bound::Named { .. }) {
            let f = self.check_expr(ctx, function, None);
            callee = self.bind_temp(ctx, f, &mut stmts);
        }
        if matches!(how, Bound::Value) {
            if !is_plain(receiver) {
                let receiver = self.check_expr(ctx, receiver, None);
                stmts.push(hir::Stmt::Expr(receiver));
            }
        } else {
            let receiver = self.check_expr(ctx, receiver, None);
            given.push(self.bind_temp(ctx, receiver, &mut stmts));
            let call = ast::Ident {
                name: "call".into(),
                span,
            };
            callee = member(callee, &call);
        }
        let fixed = params.len() - usize::from(ty.has_rest());
        for (i, a) in args.iter().enumerate() {
            // (For the rest parameter, as many as the array has now.)
            if let (ast::ExprKind::Spread(_), true, Some(&rest)) =
                (&a.kind, i >= fixed && ty.has_rest(), params.last())
            {
                let list = spread_list(a);
                let list = self.check_expr_coerce(ctx, &list, rest);
                let list = self.bind_temp(ctx, list, &mut stmts);
                given.push(spread_of(list));
                continue;
            }
            let want = match params.get(i).filter(|_| i < fixed) {
                Some(&t) => t,
                None => match params.last().and_then(|t| t.elem()) {
                    Some(elem) if ty.has_rest() => elem,
                    _ => {
                        let n = params.len();
                        let msg = format!("the function takes {n} arguments, not {}", args.len());
                        self.error(codes::ARG_COUNT, msg, a.span);
                        break;
                    }
                },
            };
            let a = self.check_expr_coerce(ctx, a, want);
            given.push(self.bind_temp(ctx, a, &mut stmts));
        }
        let left = &params[args.len().min(fixed)..];
        let bound = Ty::func_rest(left.to_vec(), ret, ty.has_rest());
        let mut names = Vec::new();
        for i in 0..left.len() {
            let name = format!("#b{i}");
            let rest = ty.has_rest() && i + 1 == left.len();
            let value = name_expr(&name, span);
            given.push(match rest {
                true => ast::Expr {
                    kind: ast::ExprKind::Spread(Box::new(value)),
                    span,
                },
                false => value,
            });
            names.push(ast::Param {
                name: ast::Ident { name, span },
                ty: None,
                optional: false,
                default: None,
                rest,
                pattern: None,
                span,
            });
        }
        let call = call_expr(callee, given, span);
        let of = match &function.kind {
            ast::ExprKind::Member { property, .. } => self
                .method_named(ctx, function)
                .map(|_| property.name.clone()),
            ast::ExprKind::Ident(id) => match self.resolve_name(ctx, &id.name) {
                Some(Binding::Func(_)) => Some(id.name.clone()),
                _ => None,
            },
            _ => None,
        };
        let lambda = ast::ExprKind::Lambda(Box::new(ast::Lambda {
            name: None,
            inferred_name: of.map(|name| format!("bound {name}")),
            params: names,
            ret: None,
            body: ast::LambdaBody::Expr(Box::new(call)),
            is_arrow: true,
            is_async: false,
            is_generator: false,
            span,
        }));
        let lambda = ast::Expr { kind: lambda, span };
        let value = self.check_expr(ctx, &lambda, Some(bound));
        let ty = value.ty;
        Some(seq(stmts, value, ty, span))
    }

    /// `f.call(x, ...)` (`apply`, `bind`) of an `any` value, a function at
    /// run time or an object with such a method.
    pub(super) fn any_function_method(
        &mut self,
        ctx: &mut FnCtx,
        obj: hir::Expr,
        how: &ast::Ident,
        args: &[ast::Expr],
        span: Span,
    ) -> hir::Expr {
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let f = self.bind_temp(ctx, obj, &mut stmts);
        let rest = args.get(1..).unwrap_or(&[]);
        // (It may use what it is called on.)
        let receiver = args.first().filter(|r| !is_nullish(r));
        let receiver = receiver.map(|r| {
            let r = self.check_expr_coerce(ctx, r, Ty::Any);
            self.bind_temp(ctx, r, &mut stmts)
        });
        let f = match &receiver {
            Some(r) => self.rebound(ctx, &f, r, &mut stmts),
            None => f,
        };
        let direct = match (how.name.as_str(), rest) {
            ("apply", [list, ..]) => Some(applied(list)),
            ("bind", _) => None,
            _ => Some(rest.to_vec()),
        };
        // (What is evaluated by now is so once.)
        let mut args = args.to_vec();
        if let (Some(first), Some(r)) = (args.first_mut(), &receiver) {
            first.clone_from(r);
        }
        let on_function = match (direct, &receiver) {
            (Some(rest), Some(r)) => self.call_with_receiver(ctx, &f, r, rest, span),
            (Some(rest), None) => self.check_expr(ctx, &call_expr(f.clone(), rest, span), None),
            (None, _) => {
                let mut given = Vec::new();
                let call = ast::Ident {
                    name: "call".into(),
                    span,
                };
                let callee = match &receiver {
                    Some(r) => {
                        given.push(r.clone());
                        member(f.clone(), &call)
                    }
                    None => f.clone(),
                };
                for (a, evaluated) in rest.iter().zip(args.iter_mut().skip(1)) {
                    if let ast::ExprKind::Spread(_) = a.kind {
                        let list = spread_list(a);
                        let list = self.check_expr_coerce(ctx, &list, Ty::array(Ty::Any));
                        let list = self.bind_temp(ctx, list, &mut stmts);
                        evaluated.clone_from(&spread_of(list));
                        given.push(evaluated.clone());
                        continue;
                    }
                    let a = self.check_expr_coerce(ctx, a, Ty::Any);
                    evaluated.clone_from(&self.bind_temp(ctx, a, &mut stmts));
                    given.push(evaluated.clone());
                }
                let more = name_expr("#b", span);
                given.push(ast::Expr {
                    kind: ast::ExprKind::Spread(Box::new(more)),
                    span,
                });
                let call = call_expr(callee, given, span);
                let params = vec![ast::Param {
                    name: ast::Ident {
                        name: "#b".into(),
                        span,
                    },
                    ty: Some(ast::TypeExpr::Internal(Ty::array(Ty::Any).to_raw(), span)),
                    optional: false,
                    default: None,
                    rest: true,
                    pattern: None,
                    span,
                }];
                let lambda = ast::ExprKind::Lambda(Box::new(ast::Lambda {
                    name: None,
                    inferred_name: None,
                    params,
                    ret: None,
                    body: ast::LambdaBody::Expr(Box::new(call)),
                    is_arrow: true,
                    is_async: false,
                    is_generator: false,
                    span,
                }));
                self.check_expr(ctx, &ast::Expr { kind: lambda, span }, None)
            }
        };
        let on_function = self.coerce(on_function, Ty::Any);
        let load = self.check_expr(ctx, &f, None);
        // (Or one with properties, none of them called so.)
        let name = ast::Expr {
            kind: ast::ExprKind::Str(how.name.clone()),
            span,
        };
        let with_properties = vec![f.clone(), name];
        let with_properties =
            crate::types::destructure::prelude_call("__callableWithout", with_properties, span);
        let with_properties = self.check_expr(ctx, &with_properties, Some(Ty::Bool));
        let named = Some(Ok((how.name.as_str(), how.span)));
        let (by_name, diags) =
            self.speculate(|c| c.any_call(ctx, load.clone(), named.clone(), &args, span));
        ctx.scopes.pop();
        debug_assert!(matches!(load.kind, ExprKind::Load(Place::Local(_))));
        let result = match diags.has_errors() {
            true => on_function,
            false => mk(
                ExprKind::Cond {
                    cond: Box::new(mk(
                        ExprKind::Cond {
                            cond: Box::new(mk(
                                ExprKind::TypeTest {
                                    expr: Box::new(load),
                                    test: hir::TypeTest::Function,
                                },
                                Ty::Bool,
                                span,
                            )),
                            then: Box::new(mk(
                                ExprKind::Const(hir::Const::Bool(true)),
                                Ty::Bool,
                                span,
                            )),
                            else_: Box::new(with_properties),
                        },
                        Ty::Bool,
                        span,
                    )),
                    then: Box::new(on_function),
                    else_: Box::new(by_name),
                },
                Ty::Any,
                span,
            ),
        };
        seq(stmts, result, Ty::Any, span)
    }

    /// `f.call(x, ...)` (`apply`, `bind`) of `f`, one of several function
    /// types: of the one it is at run time. `None` for anything else.
    pub(super) fn union_function_method(
        &mut self,
        ctx: &mut FnCtx,
        f: &hir::Expr,
        how: &ast::Ident,
        args: &[ast::Expr],
        span: Span,
    ) -> Option<hir::Expr> {
        let members = f.ty.flat().members();
        if !matches!(how.name.as_str(), "call" | "apply" | "bind")
            || members.len() < 2
            || members.iter().any(|m| m.signature().is_none())
        {
            return None;
        }
        // (`f.apply(x, [a, b])` is `f.call(x, a, b)`.)
        if let ("apply", [this, list]) = (how.name.as_str(), args) {
            if let ast::ExprKind::Array(items) = &list.kind {
                let args = [std::slice::from_ref(this), items].concat();
                let call = ast::Ident {
                    name: "call".into(),
                    span: how.span,
                };
                return self.union_function_method(ctx, f, &call, &args, span);
            }
        }
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let f = self.temp(ctx, f.clone(), &mut stmts);
        let calls = self.shared_args(ctx, args, &mut stmts).map(|args| {
            let call = |m: &Ty| {
                let mut bound = Vec::new();
                let of_type = self.narrow_expr(f.clone(), *m);
                let of_type = self.bind_temp(ctx, of_type, &mut bound);
                let call = self.method_call(ctx, &of_type, how, &[], &args, span);
                let ty = call.ty;
                seq(bound, call, ty, span)
            };
            members.iter().map(call).collect::<Vec<_>>()
        });
        ctx.scopes.pop();
        let calls = calls?;
        let ty = crate::types::closure::result_of_one(calls.iter().map(|c| c.ty));
        let mut calls = members.into_iter().zip(calls).rev();
        let (_, last) = calls.next()?;
        let last = self.as_result(last, ty);
        let call = calls.fold(last, |rest, (m, call)| {
            let test = ExprKind::TypeTest {
                expr: Box::new(f.clone()),
                test: hir::TypeTest::FnType(m),
            };
            let kind = ExprKind::Cond {
                cond: Box::new(mk(test, Ty::Bool, span)),
                then: Box::new(self.as_result(call, ty)),
                else_: Box::new(rest),
            };
            mk(kind, ty, span)
        });
        Some(seq(stmts, call, ty, span))
    }

    /// `f.call` (`apply`, `bind`) of function `obj` without a call.
    pub(super) fn function_method_value(
        &mut self,
        ctx: &mut FnCtx,
        obj: &hir::Expr,
        how: &ast::Ident,
        span: Span,
    ) -> Option<hir::Expr> {
        if obj.ty.signature().is_none() || !matches!(how.name.as_str(), "call" | "apply" | "bind") {
            return None;
        }
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let f = self.bind_temp(ctx, obj.clone(), &mut stmts);
        let value = self.check_expr(ctx, &method_by_name(how, Some(f), span), None);
        ctx.scopes.pop();
        let ty = value.ty;
        Some(seq(stmts, value, ty, span))
    }

    /// `obj.m` without a call, `m` a method of strings, arrays or other
    /// built-in values: a function calling it on `obj`, as of a class's.
    pub(super) fn builtin_method_value(
        &mut self,
        ctx: &mut FnCtx,
        obj: &hir::Expr,
        method: &ast::Ident,
        span: Span,
    ) -> Option<hir::Expr> {
        let class = crate::types::proto::proto_class(obj.ty)?;
        let (params, rest) = self.builtin_method_params(class, obj.ty, &method.name, span)?;
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let object = self.bind_temp(ctx, obj.clone(), &mut stmts);
        let last = params.len();
        let (names, args) = (params.into_iter().enumerate())
            .map(|(i, (ty, optional))| {
                let name = format!("#a{i}");
                let value = name_expr(&name, span);
                let rest = rest && i + 1 == last;
                let param = ast::Param {
                    name: ast::Ident { name, span },
                    ty: Some(ast::TypeExpr::Internal(ty.to_raw(), span)),
                    optional: optional && !rest,
                    default: None,
                    rest,
                    pattern: None,
                    span,
                };
                let arg = match rest {
                    true => ast::Expr {
                        kind: ast::ExprKind::Spread(Box::new(value)),
                        span,
                    },
                    false => value,
                };
                (param, arg)
            })
            .unzip::<_, _, Vec<_>, Vec<_>>();
        let lambda = |body: ast::LambdaBody| ast::Expr {
            kind: ast::ExprKind::Lambda(Box::new(ast::Lambda {
                name: None,
                inferred_name: Some(method.name.clone()),
                params: names.clone(),
                ret: None,
                body,
                is_arrow: true,
                is_async: false,
                is_generator: false,
                span,
            })),
            span,
        };
        let call = method_call(object.clone(), method, &args, span);
        let plain = lambda(ast::LambdaBody::Expr(Box::new(call.clone())));
        let (ty, diags) = self.speculate(|c| c.check_expr(ctx, &plain, None).ty);
        // (A method that has nothing to do for such values, `[1, 2].flat`.)
        let value = match (diags.has_errors(), ty.signature()) {
            (true, _) | (_, None) => self.dynamic_method_value(ctx, obj.clone(), method, span),
            (false, Some((_, ret))) => {
                let taking = self.module.receivers
                    || self.module.calls_values
                    || self.borrowed_methods.contains(&method.name);
                let function = match taking {
                    true => lambda(on_receiver(
                        call,
                        (object, method),
                        &args,
                        (obj.ty, ret),
                        span,
                    )),
                    false => plain,
                };
                let value = self.check_expr(ctx, &function, None);
                let ty = value.ty;
                seq(stmts, value, ty, span)
            }
        };
        ctx.scopes.pop();
        Some(value)
    }

    /// `obj.m` without a call, found by its name when it is called.
    fn dynamic_method_value(
        &mut self,
        ctx: &mut FnCtx,
        obj: hir::Expr,
        method: &ast::Ident,
        span: Span,
    ) -> hir::Expr {
        let mut stmts = Vec::new();
        let obj = self.coerce(obj, Ty::Any);
        let object = self.bind_temp(ctx, obj, &mut stmts);
        let spread = ast::Expr {
            kind: ast::ExprKind::Spread(Box::new(name_expr("#a", span))),
            span,
        };
        let param = ast::Param {
            name: ast::Ident {
                name: "#a".into(),
                span,
            },
            ty: Some(ast::TypeExpr::Internal(Ty::array(Ty::Any).to_raw(), span)),
            optional: false,
            default: None,
            rest: true,
            pattern: None,
            span,
        };
        let lambda = ast::ExprKind::Lambda(Box::new(ast::Lambda {
            name: None,
            inferred_name: Some(method.name.clone()),
            params: vec![param],
            ret: None,
            body: ast::LambdaBody::Expr(Box::new(method_call(object, method, &[spread], span))),
            is_arrow: true,
            is_async: false,
            is_generator: false,
            span,
        }));
        let value = self.check_expr(ctx, &ast::Expr { kind: lambda, span }, None);
        let ty = value.ty;
        seq(stmts, value, ty, span)
    }

    /// `[f, thisArg]` given to an array's method calling `f` with `thisArg`
    /// as its `this`: `f.bind(thisArg)`, or the function written with it.
    /// `out` receives what is evaluated before the call.
    pub(super) fn bound_callback(
        &mut self,
        ctx: &mut FnCtx,
        object: &ast::Expr,
        method: &ast::Ident,
        args: &[ast::Expr],
        out: &mut Vec<hir::Stmt>,
    ) -> Option<Vec<ast::Expr>> {
        const CALLING: [&str; 10] = [
            "map",
            "filter",
            "forEach",
            "some",
            "every",
            "find",
            "findIndex",
            "findLast",
            "findLastIndex",
            "flatMap",
        ];
        let [function, this] = args else { return None };
        if !CALLING.contains(&method.name.as_str())
            || matches!(function.kind, ast::ExprKind::Spread(_))
            || matches!(this.kind, ast::ExprKind::Spread(_))
        {
            return None;
        }
        let (ty, _) = self.speculate(|c| c.check_expr(ctx, object, None).ty);
        let collection = method.name == "forEach"
            && self.class_index(ty).is_some_and(|c| {
                let name = self.classes[c].name.split('<').next();
                matches!(name, Some("Map" | "Set" | "URLSearchParams"))
            });
        if ty.elem().is_none() && !collection {
            return None;
        }
        let mut function = function.clone();
        if is_nullish(this) {
            return Some(vec![function]);
        }
        if let ast::ExprKind::Lambda(l) = &mut function.kind {
            let this = self.check_expr(ctx, this, None);
            let this = self.bind_temp(ctx, this, out);
            // (What it takes first, if it uses its `this`: see
            // `Module::receivers`.)
            if let ast::LambdaBody::Block(body) = &mut l.body {
                let mut stmts = body.stmts.to_vec();
                if let Some(ast::StmtKind::Let { name, init, .. }) =
                    stmts.first_mut().map(|s| &mut s.kind)
                {
                    if name.name == THIS_PARAM {
                        *init = Some(this);
                        body.stmts = stmts.into();
                    }
                }
            }
            return Some(vec![function]);
        }
        let bind = ast::Ident {
            name: "bind".into(),
            span: function.span,
        };
        let bound = method_call(
            function.clone(),
            &bind,
            std::slice::from_ref(this),
            function.span,
        );
        Some(vec![bound])
    }

    /// `obj.m(...list)` of an `any` value, `m` a method of built-in values: of
    /// the one it is, with as many arguments as there are, and found by its
    /// name otherwise.
    pub(super) fn any_builtin_spread_call(
        &mut self,
        ctx: &mut FnCtx,
        obj: hir::Expr,
        method: &ast::Ident,
        args: &[ast::Expr],
        span: Span,
    ) -> Result<hir::Expr, hir::Expr> {
        let mut known = Vec::new();
        for (ty, test) in super::call::any_receivers(&method.name) {
            let class = crate::types::proto::proto_class(ty).expect("a built-in value");
            let params = self.builtin_method_params(class, ty, &method.name, span);
            known.extend(params.map(|(params, rest)| (ty, test, params.len(), rest)));
        }
        if known.is_empty() {
            return Err(obj);
        }
        let ex = |kind| ast::Expr { kind, span };
        let index = |list: &ast::Expr, i: usize| {
            ex(ast::ExprKind::Index {
                object: Box::new(list.clone()),
                index: Box::new(number(i, span)),
                optional: false,
            })
        };
        let mut stmts = Vec::new();
        ctx.scopes.push(Default::default());
        let object = self.bind_temp(ctx, obj, &mut stmts);
        let list = ex(ast::ExprKind::Array(args.to_vec()));
        let list = self.check_expr(ctx, &list, Some(Ty::array(Ty::Any)));
        let list = self.bind_temp(ctx, list, &mut stmts);
        let load = self.check_expr(ctx, &object, None);
        let all = ex(ast::ExprKind::Spread(Box::new(list.clone())));
        let named = Some(Ok((method.name.as_str(), method.span)));
        let mut result = self.any_call(ctx, load.clone(), named, &[all], span);
        for (ty, test, count, rest) in known.into_iter().rev() {
            let recv = self.narrow_checked(load.clone(), ty);
            let fixed = count - usize::from(rest);
            // (From the most arguments on: for each number of them a call.)
            let mut of_it: Option<hir::Expr> = None;
            for n in 0..=fixed {
                let mut given: Vec<ast::Expr> = (0..n).map(|i| index(&list, i)).collect();
                if rest && n == fixed {
                    let slice = ast::Ident {
                        name: "slice".into(),
                        span,
                    };
                    let more = method_call(list.clone(), &slice, &[number(n, span)], span);
                    given.push(ex(ast::ExprKind::Spread(Box::new(more))));
                }
                let recv = recv.clone();
                let (call, d) =
                    self.speculate(|c| c.method_call_on(ctx, recv, method, &[], &given, span));
                if d.has_errors() {
                    continue;
                }
                let call = match call.ty {
                    Ty::Void => {
                        let undefined = ExprKind::Const(hir::Const::Undefined);
                        let undefined = mk(undefined, Ty::Undefined, span);
                        seq(vec![hir::Stmt::Expr(call)], undefined, Ty::Undefined, span)
                    }
                    _ => call,
                };
                let call = self.coerce(call, Ty::Any);
                of_it = Some(match of_it {
                    None => call,
                    Some(fewer) => {
                        let length = ast::Ident {
                            name: "length".into(),
                            span,
                        };
                        let enough = ex(ast::ExprKind::Binary {
                            op: ast::BinaryOp::Ge,
                            lhs: Box::new(member(list.clone(), &length)),
                            rhs: Box::new(number(n, span)),
                        });
                        let cond = Box::new(self.check_expr(ctx, &enough, None));
                        let (then, else_) = (Box::new(call), Box::new(fewer));
                        mk(ExprKind::Cond { cond, then, else_ }, Ty::Any, span)
                    }
                });
            }
            let Some(of_it) = of_it else { continue };
            let expr = Box::new(load.clone());
            let cond = Box::new(mk(ExprKind::TypeTest { expr, test }, Ty::Bool, span));
            let (then, else_) = (Box::new(of_it), Box::new(result));
            result = mk(ExprKind::Cond { cond, then, else_ }, Ty::Any, span);
        }
        ctx.scopes.pop();
        Ok(seq(stmts, result, Ty::Any, span))
    }

    /// The parameters of method `name` of `class`'s built-in values of type
    /// `recv`, and whether the last is a rest parameter.
    fn builtin_method_params(
        &mut self,
        class: &str,
        recv: Ty,
        name: &str,
        span: Span,
    ) -> Option<(Vec<(Ty, bool)>, bool)> {
        if let Some(elem) = recv.elem() {
            match name {
                "push" => return Some((vec![(Ty::array(elem), false)], true)),
                "pop" => return Some((Vec::new(), false)),
                "concat" => {
                    let item = Ty::union([elem, Ty::array(elem)]);
                    return Some((vec![(Ty::array(item), false)], true));
                }
                _ => {}
            }
        }
        // (Those the compiler knows; see `builtin_method`.)
        if recv == Ty::Str {
            match name {
                "split" => return Some((vec![(Ty::Str, false), (Ty::F64, true)], false)),
                "replace" | "replaceAll" => {
                    return Some((vec![(Ty::Str, false), (Ty::Str, false)], false))
                }
                "match" | "search" => return Some((vec![(Ty::Str, false)], false)),
                _ => {}
            }
        }
        let func = *(self.proto_methods).get(&(class.to_string(), name.to_string()))?;
        let crate::types::FuncSource::Function(item) = self.funcs[func.0 as usize].source else {
            return None;
        };
        let ast::Item::Function(decl) = &self.module.items[item] else {
            return None;
        };
        let (type_params, params, ret) = match decl.overloads.last() {
            Some(o) => (&o.type_params, &o.params, Some(&o.ret)),
            None => (&decl.type_params, &decl.params, decl.ret.as_ref()),
        };
        let sig = crate::types::generics::GenericSig {
            type_params,
            params,
            ret,
            outer: Vec::new(),
            ns: self.item_ns(item),
        };
        let expected = self.call_expected.filter(|e| e.0 == span).map(|e| e.1);
        let tys = self.proto_value_signature(&sig, recv, expected)?;
        Some((tys, params.last().is_some_and(|p| p.rest)))
    }
}

/// `[...xs]` of the spread argument `a`.
fn spread_list(a: &ast::Expr) -> ast::Expr {
    ast::Expr {
        kind: ast::ExprKind::Array(vec![a.clone()]),
        span: a.span,
    }
}

/// `...list`.
fn spread_of(list: ast::Expr) -> ast::Expr {
    ast::Expr {
        span: list.span,
        kind: ast::ExprKind::Spread(Box::new(list)),
    }
}
