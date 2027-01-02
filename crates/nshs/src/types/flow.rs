//! What is known of variables and properties (see `narrow`) where several
//! ways through the code meet: after loops, `switch`, `try` and labeled
//! statements.

use super::{stmt::leaves, CheckState, Checker, FnCtx};
use crate::{
    diagnostics::{map::HashMap, Severity, Span},
    hir,
    hir::{LabelId, Ty},
    syntax::ast,
    types::narrow::{Base, Facts, NKey},
};

/// What is known at one point.
pub(crate) type State = HashMap<NKey, Ty>;

/// The states at the jumps to the labels of the statements being checked.
#[derive(Clone, Default)]
pub(crate) struct Jumps {
    breaks: HashMap<LabelId, State>,
    continues: HashMap<LabelId, State>,
}

/// The types of the values that are assigned, `None` for one that may be any
/// the variable or property is declared with.
#[derive(Clone, Default)]
pub(crate) struct Given(HashMap<NKey, Option<Ty>>);

impl Given {
    pub(crate) fn add(&mut self, key: NKey, ty: Option<Ty>) {
        let all = match (self.0.get(&key), ty) {
            (Some(&before), ty) => before.zip(ty).map(|(a, b)| Ty::union([a, b])),
            (None, ty) => ty,
        };
        self.0.insert(key, all);
    }

    /// What `key`, which was `before`, may be after any of the assignments.
    fn after(&self, key: &NKey, before: Ty) -> Option<Ty> {
        if let NKey::Field(base, path) = key {
            // (Of another object, or its element, then.)
            let object = match base {
                Base::Local(l) => Some(NKey::Local(*l)),
                Base::Global(g) => Some(NKey::Global(*g)),
                Base::Capture(i) => Some(NKey::Capture(*i)),
                Base::This | Base::Class(_) => None,
            };
            let within = (1..path.len()).map(|n| NKey::Field(*base, path[..n].to_vec()));
            if (object.into_iter().chain(within)).any(|k| self.0.contains_key(&k))
                || path.iter().any(|step| step.key_type().is_some())
            {
                return None;
            }
        }
        match (self.0.get(key), key) {
            (Some(given), _) => given.map(|t| Ty::union([before, t])),
            // (The property of that name of another object, perhaps: as in
            // tsc, it is taken as unchanged. Reads check it.)
            (None, NKey::Field(..)) => Some(before),
            (None, _) => None,
        }
    }
}

/// What `Checker::check_repeated` is told of a loop.
pub(super) struct Pass<T> {
    pub value: T,
    /// Where the loop starts again, `None` when it never does.
    pub again: Option<State>,
    /// Where the loop ends by itself, `None` when it never does.
    pub ends: Option<State>,
    /// Whether the loop ends where it starts, by a condition that assigns
    /// nothing.
    pub ends_at_start: bool,
    /// Where it is left with `break`.
    pub left: Option<State>,
}

/// What of the checker a check that is made again puts back, see
/// [`Checker::undo_check`].
pub(crate) struct Before {
    globals: Vec<(Option<Ty>, bool)>,
    /// How many functions there were, and how many of them were begun.
    funcs: usize,
    begun: usize,
    temps: u32,
    diags: usize,
}

/// How often a loop is checked with other types of what it assigns before
/// these are taken as declared.
const ROUNDS: usize = 5;

impl Checker<'_> {
    pub(crate) fn before_check(&self) -> Before {
        Before {
            globals: self.globals.iter().map(|g| (g.ty, g.maybe_unset)).collect(),
            funcs: self.funcs.len(),
            begun: self.begun.len(),
            temps: self.temps,
            diags: self.diags.len(),
        }
    }

    /// Undoes a check of the code in `range` made since `before`: it is
    /// checked again, and its errors are reported then. (The caller puts the
    /// function's state back.)
    pub(crate) fn undo_check(&mut self, before: &Before, range: Option<Span>) {
        // Functions checked meanwhile saw provisional types: they are
        // checked again later (their diagnostics then).
        for (id, ret) in self.begun.split_off(before.begun) {
            let i = id.0 as usize;
            if i < before.funcs && self.funcs[i].state != CheckState::Pending {
                if let Some(span) = self.funcs[i].hir.as_ref().map(|h| h.span) {
                    self.drop_diags(before.diags, Some(span));
                    self.body_diags.retain(|d| {
                        d.span.is_none_or(|s| {
                            s.file != span.file || s.end <= span.start || s.start >= span.end
                        })
                    });
                }
                let f = &mut self.funcs[i];
                f.state = CheckState::Pending;
                f.ret = ret;
                f.hir = None;
            }
        }
        for (g, &(ty, unset)) in self.globals.iter_mut().zip(&before.globals) {
            g.ty = ty;
            g.maybe_unset = unset;
        }
        self.temps = before.temps;
        self.drop_diags(before.diags, range);
    }

    fn failed_since(&self, before: &Before) -> bool {
        (self.diags.iter().skip(before.diags)).any(|d| d.severity == Severity::Error)
    }

    /// What is known where the ways that end in `a` and in `b` meet, if
    /// there are any.
    pub(super) fn meet(&self, a: Option<State>, b: Option<State>) -> Option<State> {
        let both = a.is_some() && b.is_some();
        if a.is_none() && b.is_none() {
            return None;
        }
        let mut state = Self::merge_states(a, b);
        if both {
            self.without_subclasses(&mut state);
        }
        Some(state)
    }

    /// Takes a class and its subclasses for the class, as in tsc, where
    /// `if (o instanceof Sub) { ... }` leaves `o` a `Base`.
    fn without_subclasses(&self, state: &mut State) {
        for t in state.values_mut() {
            let members = t.members();
            if members.len() < 2 || members.iter().any(|m| self.class_index(*m).is_none()) {
                continue;
            }
            let kept: Vec<Ty> = (members.iter().copied())
                .filter(|m| !members.iter().any(|o| o != m && self.upcasts_to(*m, *o)))
                .collect();
            if kept.len() < members.len() {
                *t = Ty::union(kept);
            }
        }
    }

    /// Notes what is known at a `break` or a `continue` to `label`.
    pub(super) fn note_jump(&self, ctx: &mut FnCtx, label: LabelId, continues: bool) {
        let jumps = match continues {
            true => &mut ctx.jumps.continues,
            false => &mut ctx.jumps.breaks,
        };
        let before = jumps.remove(&label);
        if let Some(state) = self.meet(before, Some(ctx.narrow.clone())) {
            jumps.insert(label, state);
        }
    }

    /// What is known at the end of a loop's body, which was just checked:
    /// where it completes, and at each `continue`.
    pub(super) fn end_of_body(
        &self,
        ctx: &mut FnCtx,
        label: LabelId,
        body: &[hir::Stmt],
    ) -> Option<State> {
        let end = (!leaves(body)).then(|| ctx.narrow.clone());
        let continued = ctx.jumps.continues.remove(&label);
        self.meet(end, continued)
    }

    pub(super) fn left_by_break(&self, ctx: &mut FnCtx, label: LabelId) -> Option<State> {
        ctx.jumps.breaks.remove(&label)
    }

    /// Goes on after the labeled statement `body`, which was just checked:
    /// where it completes, and at each `break` out of it.
    pub(super) fn after_labeled(&self, ctx: &mut FnCtx, label: LabelId, body: &[hir::Stmt]) {
        let end = (!leaves(body)).then(|| ctx.narrow.clone());
        let left = self.left_by_break(ctx, label);
        if let Some(state) = self.meet(end, left) {
            ctx.narrow = state;
        }
        ctx.effects += 1;
    }

    /// What is known where a loop's condition is false, after it was
    /// checked.
    pub(super) fn ends(&mut self, ctx: &FnCtx, cond: &hir::Expr, not: &Facts) -> Option<State> {
        let always = matches!(cond.kind, hir::ExprKind::Const(hir::Const::Bool(true)));
        (!always).then(|| {
            let mut state = ctx.narrow.clone();
            state.extend(not.iter().cloned());
            state
        })
    }

    /// Checks the loop `stmt` with `pass`, and goes on after it.
    ///
    /// Where a loop starts, what it assigns is what it was before the loop
    /// or what the loop made it. First it is taken as declared, which nearly
    /// always does. When that gives errors, as in `while (n < 3) n = n + 1`
    /// of an `n?: number` that was set before, the loop is checked again:
    /// as if it assigned nothing, and then with what that check says it
    /// assigns, until these are the same.
    pub(super) fn check_repeated<T>(
        &mut self,
        ctx: &mut FnCtx,
        stmt: &ast::Stmt,
        pass: impl Fn(&mut Self, &mut FnCtx) -> Pass<T>,
    ) -> T {
        let known = ctx.narrow.clone();
        self.forget_assigned(ctx, std::slice::from_ref(stmt));
        let assigned: State = (known.into_iter())
            .filter(|(k, _)| !matches!(k, NKey::Unassigned(_) | NKey::Assumed(_)))
            .filter(|(k, _)| !ctx.narrow.contains_key(k))
            .collect();
        if assigned.is_empty() {
            let done = pass(self, ctx);
            return self.after_loop(ctx, done, State::default());
        }
        let outside = std::mem::take(&mut ctx.given);
        let start = ctx.clone();
        let before = self.before_check();
        let (done, at_start) = self.stable_pass(ctx, stmt, assigned, start, before, pass);
        for (k, t) in outside.0 {
            ctx.given.add(k, t);
        }
        self.after_loop(ctx, done, at_start)
    }

    /// `check_repeated`, of a loop that assigns what was `assigned` before
    /// it: how it was checked in the end, and what is known where it starts.
    fn stable_pass<T>(
        &mut self,
        ctx: &mut FnCtx,
        stmt: &ast::Stmt,
        assigned: State,
        start: FnCtx,
        before: Before,
        pass: impl Fn(&mut Self, &mut FnCtx) -> Pass<T>,
    ) -> (Pass<T>, State) {
        let done = pass(self, ctx);
        if !self.failed_since(&before) {
            let at_start = at_start(&assigned, &done, &ctx.given);
            return (done, at_start);
        }
        let mut assumed = assigned.clone();
        for _ in 0..ROUNDS {
            self.undo_check(&before, Some(stmt.span));
            *ctx = start.clone();
            ctx.narrow.extend(assumed.clone());
            let done = pass(self, ctx);
            let found = at_start(&assigned, &done, &ctx.given);
            let holds =
                |(k, t): (&NKey, &Ty)| (found.get(k)).is_some_and(|f| Ty::union([*t, *f]) == *t);
            if assumed.iter().all(holds) {
                return (done, assumed);
            }
            assumed = found;
        }
        self.undo_check(&before, Some(stmt.span));
        *ctx = start;
        (pass(self, ctx), State::default())
    }

    /// Goes on after a loop, at whose start `at_start` is known of what it
    /// assigns.
    fn after_loop<T>(&mut self, ctx: &mut FnCtx, done: Pass<T>, at_start: State) -> T {
        let ends = done.ends.map(|mut state| {
            if done.ends_at_start {
                for (k, t) in at_start {
                    state.entry(k).or_insert(t);
                }
            }
            state
        });
        if let Some(state) = self.meet(ends, done.left) {
            ctx.narrow = state;
        }
        ctx.effects += 1;
        done.value
    }

    /// Goes on after a `finally` block, which was just checked, of a
    /// statement whose other blocks complete with what `state` says.
    pub(super) fn after_finally(&mut self, ctx: &mut FnCtx, state: State, block: &ast::Block) {
        let end = std::mem::replace(&mut ctx.narrow, state);
        self.forget_assigned(ctx, &block.stmts);
        ctx.narrow
            .retain(|k, _| !matches!(k, NKey::Unassigned(_)) || end.contains_key(k));
        for (k, t) in end {
            if !matches!(k, NKey::Unassigned(_)) {
                ctx.narrow.entry(k).or_insert(t);
            }
        }
        // (It runs before a jump out of the statement arrives, too.)
        let mut jumps = std::mem::take(&mut ctx.jumps);
        for state in (jumps.breaks.values_mut()).chain(jumps.continues.values_mut()) {
            std::mem::swap(&mut ctx.narrow, state);
            self.forget_assigned(ctx, &block.stmts);
            std::mem::swap(&mut ctx.narrow, state);
        }
        ctx.jumps = jumps;
    }
}

/// What is known where a loop starts of what it assigns, which was
/// `assigned` before it.
fn at_start<T>(assigned: &State, done: &Pass<T>, given: &Given) -> State {
    let Some(again) = &done.again else {
        return assigned.clone();
    };
    (assigned.iter())
        .filter_map(|(k, t)| {
            let at_start = match again.get(k) {
                Some(again) => Ty::union([*t, *again]),
                None => given.after(k, *t)?,
            };
            Some((k.clone(), at_start))
        })
        .collect()
}
