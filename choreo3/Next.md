There are three specific areas where you can evolve this into a full framework:
## The "Silent Step" Problem

In your current project function, when p is neither the sender nor the receiver, you call project p (cont v). This is a "silent step." In a real system, you need to ensure the participants stay in sync.

If Alice and Bob communicate, and Charley is idling, Charley's local program simply skips that step. However, if you later add Branching/Choice, you must ensure that if Alice's message to Bob changes the future for Charley, Alice must also communicate that choice to Charley.
## Strengthening the Equality

Currently, you are using a boolean _==_ and with blocks. This works, but it forces you to handle the false | false case manually and doesn't provide a formal proof of identity to the Agda type-checker.

If you switch to the built-in Dec (Decidable equality) from Data.Dec, you can use the resulting evidence to prove properties about your projection.
agda

open import Data.Dec
open import Data.Eq

-- Use the standard decidable equality for Participants
-- project would then use:
-- project p (comm from to t v cont) with decide-eq p from | decide-eq p to

## Adding Global Choice

The most significant addition to a choreographic library is Choice. This allows the program to branch based on a value.

The Challenge: If you add a choice : (Val t → Choreo) → Choreo constructor, you cannot simply project it. You must implement a Well-Formedness check. A choice is only "projectable" if the participant making the choice informs everyone else who is affected by that choice.

You could implement this by:

    Creating a data WellFormed : Choreo → Set predicate.
    Updating project to take a proof of well-formedness: project : (p : Participant) → (c : Choreo) → WellFormed c → LocalProg p.

## Suggested Next Step: Trace Semantics

To prove your project function is actually correct, you need a way to "run" both the global and local programs. Try implementing a simple trace:

    Define a Trace as a list of communications.
    Write a function runGlobal : Choreo → List (Participant × Participant × Ty × Val _).
    Write a function runLocal : Participant → LocalProg p → List (LocalAction p).
    Prove that runGlobal is the "sum" of all runLocal projections for all participants.

----

A minimal choreographic library needs one global program that describes what all participants do, plus a way to project that program into each participant’s local process. That projection—endpoint projection, or EPP—is the central piece. 
decomposition.al
1

The core building blocks are:

    Roles and a participant set (“census”). Give each process a role, and represent which roles take part in a choreography or subprotocol.
    Role-located values. Track where a value is known. A role should only be able to use a value it owns; sending or sharing it changes who knows it.
    A choreography DSL. Provide sequencing and a small set of operations: local computation at a role, communication from one role to another, and a way to finish. Choreographies are commonly embedded as monadic computations in Haskell. decomposition.al
    Choice and control flow. If one participant decides which branch to take, the other involved participants must learn enough to follow the same branch. Broadcasting is a simple baseline; subprotocols restricted to a subset of roles can avoid involving everyone.
    Endpoint projection. For each role, translate the global choreography into its local actions: send, receive, compute, or do nothing. The result should preserve the intended coordination; EPP is what connects the global description to executable processes. fabriziomontesi.com
    A transport/runtime layer. Keep message transport—HTTP, sockets, or another backend—separate from the choreography and projection logic, so backends can be swapped. HasChor uses this separation and freer-monad interpreters to project a choreography differently for different participants. decomposition.al

The main Haskell/Agda difference is how much the types can enforce. In Haskell, a practical starting point is a choreography monad or effect DSL, with located values and EPP implemented by interpreters; some invariants may need runtime checks or careful API design. In Agda, dependent types can index choreographies and values by roles or ownership, so invalid access can be rejected by the type checker, and projection can be designed as a total function. arXiv

Useful additions after that core include recursion, reusable or higher-order choreographies, multiple owners for a value, and “enclave”/“conclave” subprotocols. For a first implementation, I’d prioritize roles → located values → communication and local computation → choice → EPP → one runnable transport backend.

----


Yes. I’d read them in this order:

1. For the big picture: Fabrizio Montesi’s Introduction to Choreographies explains the global view of a protocol and endpoint projection—the process of deriving each participant’s local behavior. His choreographic-programming overview is a shorter starting point, especially for understanding projection and the challenge of making participants agree on a branch. fabriziomontesi.com
2. For an implementation to study: HasChor: Functional Choreographic Programming for All walks through examples and explains its implementation, including endpoint projection. It’s written in Haskell, not Agda, but the paper says the core implementation is under 150 lines, so it’s a practical model for the shape of a small library. arXiv
3. For an Agda-specific approach: Toward Verified Library-Level Choreographic Programming with Algebraic Effects describes a prototype implemented in Agda. It’s closer to a research paper than a step-by-step tutorial, but it directly connects Agda, choreographies, and projection. arXiv

For your project, I’d start with the HasChor paper’s implementation section, then try a tiny Agda version with just end and send, and compare your projection function with the ideas in the Agda paper. Add choices only after that—branch projection is where the subtler correctness issues begin. 
arXiv
1