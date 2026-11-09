module Choreo.Participant where 

open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality


data Participant : Set where 
  Alice Bob Charlie : Participant

_≟_ : (a b : Participant) → Dec (a ≡ b)
Alice   ≟ Alice   = yes refl
Bob     ≟ Bob     = yes refl
Charlie ≟ Charlie = yes refl

Alice   ≟ Bob     = no λ ()
Alice   ≟ Charlie = no λ ()
Bob     ≟ Alice   = no λ ()
Bob     ≟ Charlie = no λ ()
Charlie ≟ Alice   = no λ ()
Charlie ≟ Bob     = no λ ()
