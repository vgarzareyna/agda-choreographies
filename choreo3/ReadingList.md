> what are the base building blocks of a choreographic programming library for Haskell/Agda?

A minimal choreographic library needs one global program that describes what all participants do, plus a way to project that program into each participant’s local process. That projection—endpoint projection, or EPP—is the central piece. [decomposition.al](https://decomposition.al/blog/2023/08/01/research-roundup-2022-2023/) [www.fabriziomontesi.com](https://www.fabriziomontesi.com/bliki/ChoreographicProgramming)

The core building blocks are:

1. Roles and a participant set (“census”). Give each process a role, and represent which roles take part in a choreography or subprotocol.
2. Role-located values. Track where a value is known. A role should only be able to use a value it owns; sending or sharing it changes who knows it.
3. A choreography DSL. Provide sequencing and a small set of operations: local computation at a role, communication from one role to another, and a way to finish. Choreographies are commonly embedded as monadic computations in Haskell. [decomposition.al](https://decomposition.al/blog/2023/08/01/research-roundup-2022-2023/)
4. Choice and control flow. If one participant decides which branch to take, the other involved participants must learn enough to follow the same branch. Broadcasting is a simple baseline; subprotocols restricted to a subset of roles can avoid involving everyone.
5. Endpoint projection. For each role, translate the global choreography into its local actions: send, receive, compute, or do nothing. The result should preserve the intended coordination; EPP is what connects the global description to executable processes. [fabriziomontesi.com](https://www.fabriziomontesi.com/bliki/ChoreographicProgramming)
6. A transport/runtime layer. Keep message transport—HTTP, sockets, or another backend—separate from the choreography and projection logic, so backends can be swapped. HasChor uses this separation and freer-monad interpreters to project a choreography differently for different participants. [decomposition.al](https://decomposition.al/blog/2023/08/01/research-roundup-2022-2023/)

The main Haskell/Agda difference is how much the types can enforce. In Haskell, a practical starting point is a choreography monad or effect DSL, with located values and EPP implemented by interpreters; some invariants may need runtime checks or careful API design. In Agda, dependent types can index choreographies and values by roles or ownership, so invalid access can be rejected by the type checker, and projection can be designed as a total function. [arxiv.org](https://arxiv.org/html/2608.23237v1)

Useful additions after that core include recursion, reusable or higher-order choreographies, multiple owners for a value, and “enclave”/“conclave” subprotocols. For a first implementation, I’d prioritize roles → located values → communication and local computation → choice → EPP → one runnable transport backend.

[decomposition.al](https://decomposition.al/blog/2023/08/01/research-roundup-2022-2023/)
[fabriziomontesi.com](https://www.fabriziomontesi.com/bliki/ChoreographicProgramming)
[arxiv.org](https://arxiv.org/html/2608.23237v1)

----
> I want to create a small choreographing library in Agda to learn dependent types. what do I need to define?

Assuming you mean choreographic programming—describing a communication protocol globally, then deriving each participant’s local behavior—start with a tiny language and add the hard parts gradually.

A useful first core is:
```agda
data Role : Set where
  Alice Bob : Role

data Choreo : Set₁ where
  end  : Choreo
  send : (from to : Role)
       → (A : Set)
       → (A → Choreo)
       → Choreo

```
Here, `send Alice Bob A k` means Alice sends a value of type `A` to Bob, and `k` describes what happens next, possibly depending on the value. `Set₁` is needed because a choreography contains types such as `A : Set`.

For a small but meaningful library, define these pieces:

    Participants and message types. Start with a `Role` type and ordinary Agda payload types. Later, you can constrain which payload types each pair of roles may exchange.
    Global choreography syntax. Begin with `end` and `send`. Add branching only once basic protocols work. A choice needs a chooser and a way to inform the other participants of the selected branch.
    Local protocol syntax. Define what one role does: send, receive, make a choice, follow a choice, or finish. For example, a `Local r` type can describe the protocol as seen by role `r`.
    Projection. Write a function that turns a global choreography into each role’s local protocol. For a send, the sender gets a send action, the receiver gets a receive action, and unrelated roles proceed without an action.
    Well-formedness checks. Add checks or proofs for issues such as sending to oneself, a branch not being communicated to a role that needs to follow it, or branches that cannot be combined into one local protocol.
    Execution or interpretation. Once the syntax and projection make sense, define how a projected protocol runs—perhaps first as a trace of send/receive events, rather than real network code.

A good first exercise is to describe “Alice sends Bob a `Bool`, then the protocol ends,” and project it for Alice and Bob. After that, add a two-branch choice, then recursion. Keep recursion out of the initial version: finite protocols make it much easier to understand and test projection.

One design choice to settle early: the function-valued continuation in send makes the next choreography depend on the actual payload value. That’s expressive, but it can complicate projection. If you want simpler syntax at first, use a fixed continuation instead—`send : Role → Role → Set → Choreo → Choreo`—and add value-dependent continuations later.

> what are the base building blocks of a choreographic programming library for Haskell/Agda?

Yes. I’d read them in this order:

1. For the big picture: Fabrizio Montesi’s Introduction to Choreographies explains the global view of a protocol and endpoint projection—the process of deriving each participant’s local behavior. His choreographic-programming overview is a shorter starting point, especially for understanding projection and the challenge of making participants agree on a branch. [fabriziomontesi.com](https://www.fabriziomontesi.com/bliki/ChoreographicProgramming)
2. For an implementation to study: HasChor: Functional Choreographic Programming for All walks through examples and explains its implementation, including endpoint projection. It’s written in Haskell, not Agda, but the paper says the core implementation is under 150 lines, so it’s a practical model for the shape of a small library. [arXiv](https://arxiv.org/html/2303.00924v2)
3. For an Agda-specific approach: Toward Verified Library-Level Choreographic Programming with Algebraic Effects describes a prototype implemented in Agda. It’s closer to a research paper than a step-by-step tutorial, but it directly connects Agda, choreographies, and projection. [arXiv](https://arxiv.org/abs/2407.06509)

For your project, I’d start with the HasChor paper’s implementation section, then try a tiny Agda version with just end and send, and compare your projection function with the ideas in the Agda paper. Add choices only after that—branch projection is where the subtler correctness issues begin. [arXiv](https://arxiv.org/html/2303.00924v2) [arXiv](https://arxiv.org/abs/2407.06509)


[Choreographic Programming](https://www.fabriziomontesi.com/bliki/ChoreographicProgramming)
[HasChor](https://arxiv.org/html/2303.00924v2)
[Towards Verified ...](https://arxiv.org/abs/2407.06509)