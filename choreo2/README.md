# agda-choreographies

A formalisation of a small choreographic language in Agda. A choreography describes a whole multi-party protocol from a global point of view: who computes what, and who sends what to whom. The goal of this project is to have the type checker rule out ill-formed choreographies, for example a participant sending a value it doesn't have.

This is a learning project and a work in progress. It is my first larger project in Agda, started in November 2026.

## What's in here

| Module | What it does |
|---|---|
| `Choreo.Ty`, `Choreo.Val` | The types (`bool`, `nat`, products) and their values |
| `Choreo.Expr` | Intrinsically typed local expressions (`Expr : Ty → Set`). `runExpr` is total, with no error cases |
| `Choreo.Participant` | The participants (`Alice`, `Bob`, `Charlie`) with decidable equality |
| `Choreo.Binding`, `Choreo.Context` | Bindings (type, participant, variable, value) and the global context, with an inductive membership relation `_∋_` and its decision procedure `_∋?_` |
| `Choreo.LocalBinding`, `Choreo.LocalContext` | The same for a single participant's local view |
| `Choreo.Choreo` | The choreography type itself |

The library is compiled with `--without-K`.

## The choreography type

`Choreo` is indexed by the context it produces, and has three constructors:

- `end`, the empty choreography.
- `local`, where a participant evaluates an expression and binds the result to a new variable. Checking that the variable is fresh is planned but not implemented yet (see `TODO.md`).
- `comm`, where one participant sends a value to another. It needs a proof that the sender already holds the value, and the sender and the receiver have to be different participants.

So a choreography where Alice sends Bob a value she never computed doesn't type check.

## Status

- The types, expressions, contexts and choreographies are defined, with decision procedures for membership.
- Several design questions are still open. They are listed in [`TODO.md`](TODO.md), with the reasoning behind each one. The main ones are whether runtime values should live in the type index, how to name the receiver's copy of a value in `comm`, and whether the context index goes in the right direction.
- Planned next: adding variables to expressions, a proof-carrying `lookup`, and eventually deadlock freedom by construction, comparing with Pirouette (Hirsch and Garg, POPL 2022).

A rewrite from scratch is in progress, mainly to make the definitions more consistent. The open questions in `TODO.md` still apply to both versions.

## Building

You need Agda and the standard library.

```bash
agda Main.agda
```

`Main.agda` only checks that everything compiles.

## How this was made

I wrote most of the code myself. I used Claude as a study partner: to check whether something was provable and get hints on how to prove it, to think through how design choices might affect the project later, and to take notes for future plans. Most of `TODO.md` comes from those conversations. The `README.md` was made by Claude under my (vgarzareyna's) supervision.

## License

`[to decide]`