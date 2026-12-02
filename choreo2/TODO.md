# TODO

## Choreo.agda: design concerns

- [ ] **Values in the index.** `local` stores `runExpr ex` in the context, so the type of a choreography depends on evaluating an expression. This works while `Expr` has no variables. Once expressions read variables, `runExpr` needs an environment (e.g. a `LocalContext`). Decide whether to keep runtime values in the index or to index by `Participant` and `Ty` only and keep values in a runtime store.
- [ ] **Unconstrained `n` in `local`.** `n` is implicit and unchecked, so duplicate `(p, n)` bindings are possible. Make it explicit, or require a freshness proof (`Γ ∌ (t , p , n , v)`; `_∌_` and `_∋?_` already exist in `Context.agda`).
- [ ] **`comm` reuses `n` for the receiver.** The receiver's binding can clash with an existing one. `suc n` does not fix this, since it can also collide. Prefer a freshness proof.
- [ ] **Index direction.** `Choreo Γ` is indexed by the context *after* the continuation runs, so `local` extends `Γ` for the outer term. Check that this is the intended direction.
- [ ] **Smart constructor for `comm`.** Returning `(Choreo (x ∷ Γ)) × (Γ ∋ x)` is not needed: `here` already proves `(x ∷ Γ) ∋ x`, and `there` weakens it.
- [x] **`from ≡ to` in `comm`.** Decide whether self-communication should be ruled out.
- [ ] **`Var` vs `ℕ`.** Both are used for `n` (`local` uses `ℕ`, `comm` uses `Var`). Unify them.

### Already noticed by the user before review

These were spotted before review; they are covered by items above.

- Unconstrained `n` in `local` (comment in `Choreo.agda`).
- Smart constructor returning a membership proof (comment in `Choreo.agda`).
- Receiver-name question for `comm` (`suc n`; comment in `Choreo.agda`). The clash risk of `suc n` itself was not noted.
- Evaluating expressions with variables: a `LocalContext` conversion now exists.

### Not yet noticed

- Runtime values in the index.
- Direction of the `Choreo Γ` index.
- `from ≡ to` in `comm`.
- `Var` vs `ℕ`.

## Ideas to add

- [ ] **Variables in `Expr`.** Going with option A: index `Expr` by the local context and add a `var` constructor taking a membership proof, so `evalExpr` stays total. Conditions (`IF`) are already covered. Fallbacks if it gets awkward: index `Expr` by a type-only context and pass the values as an environment, or use a `Maybe`-returning lookup. See "Values in the index" above.
- [ ] **Automatic membership proof in `comm`.** Infer `Γ ∋ x` instead of passing it by hand, e.g. an implicit `True (x ∈? ctx)` argument or instance arguments (from memory, unchecked).
- [ ] **`String` variable names.** Replace `ℕ` IDs; `local` is the only source of new bindings and has a decision procedure for freshness. See "`Var` vs `ℕ`" above.
- [ ] **Deadlock freedom by construction.** Every send in `comm` has a matching receive, so a well-typed `Choreo` should never get stuck. Likely a progress-style lemma: a well-formed `Choreo` is `end` or can step. Pirouette (Hirsch and Garg, POPL 2022) derives deadlock freedom from message type soundness; compare.
- [ ] **Strict `↔` lemma for local contexts.** After the `⇔` version of `Dec (Γ ∋ x ⇔ Δ ∋ x)` in `LocalContext.agda`, prove the `↔` version. It needs a hypothesis that `Γ` and `Δ` have no repeated entries, because `_∋_` is proof-relevant: with duplicates, `Γ ∋ x` can have several proofs (e.g. `Γ = [x , x]`, `Δ = [x]` gives `⇔` but not `↔`). The invariant comes from `Choreo` (`local` makes `n` fresh), but `LocalContext` is a bare `List`, so it must be an explicit hypothesis. Decide whether it is stated on whole bindings (`Unique` from `Data.List.Relation.Unary.Unique.Propositional`, unchecked) or on variables `n` (stronger, and what `local` actually guarantees).

## Next up

Planned for soon, not eventually.

- [ ] **`insert` for `Context`.** Proposed type (unchecked): `insert : (Γ : Context) (χ : ABinding) → Γ ∌v var χ → Context`. With `List` it is just `_∷_`, so it only earns its place by requiring the freshness proof (see "Unconstrained `n` in `local`" and "`comm` reuses `n`"). `var χ` would be a new selector for the variable of an `ABinding`. Could also help hide the `Σ` shape; see "Encapsulate `ABinding`" below.
- [ ] **Lemmas about `insert`.** `insert-here` (the inserted binding is a member of the result) and a weakening lemma `Γ ∋ χ → insert Γ φ _ ∋ χ` (existing members survive an insert). Related to the "Smart constructor for `comm`" item, since `here` and `there` already cover most of this.
- [ ] **Proof-carrying `lookup`.** Proposed type (unchecked): `lookup : (Γ : Context) (p : Participant) (n : Var) → Dec (Σ Ty λ t → Σ (Val t) λ v → Γ ∋ (t , p , n , v))`. It returns the type, the value and the membership proof, so no `subst` is needed. The current draft in `Context.agda` (`Maybe (Val t)` with `t` as input) is an alternative, but it must compare types, and its `helper` expects a `v` that is not available at that point. With duplicate `(p, n)` bindings it would return the first match; see "Unconstrained `n` in `local`".
- [ ] **Encapsulate `ABinding`.** `Choreo.agda` builds the tuple shape by hand in `local` and `comm` (`(t , p , n , v)`). A constructor such as `bind t p n v`, or a `pattern`, would confine the `Σ` shape to `Context.agda`, so the deferred decision on indexing the context stays cheap.

## Design choices worth keeping

- `comm` requires a membership proof `Γ ∋ (t , from , n , v)`, so the sender must already hold the value.
- `Expr : Ty → Set` is intrinsically typed; `runExpr` is total with no error cases.
- Separate modules for `Ty`, `Val`, `Expr`, `Context` and `Choreo`, with `Val` operations in their own `Operations` module.
- Membership is the inductive `_∋_` with a decision procedure `_∋?_`, so it is usable in proofs. (The `Bool` helpers `_⊃c_`, `_⊂c_`, `_≈_` are not; see the note in `Context.agda`.)
- The `Σ` versus indexed-context trade-off is documented, with the decision deferred until it causes friction.
- `_≟AB_` is built with `≡-dec` from `_≟T_` and `_≟B_` instead of by hand.
- Open design questions are written as comments where they arise.
