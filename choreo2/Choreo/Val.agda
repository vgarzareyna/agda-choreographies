module Choreo.Val where 

open import Choreo.Ty hiding (_≟_)

open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality


data Val : Ty → Set where
  false : Val bool
  true  : Val bool
  zero  : Val nat
  suc   : Val nat → Val nat
  pair  : {A B : Ty} → Val A → Val B → Val (prod A B)

_≟_ : {A : Ty} → (a b : Val A) → Dec (a ≡ b)
_≟_ {bool} false false = yes refl
_≟_ {bool} true  true  = yes refl
_≟_ {bool} false true  = no λ ()
_≟_ {bool} true  false = no λ ()

_≟_ {nat} zero    zero    = yes refl
_≟_ {nat} zero    (suc b) = no λ ()
_≟_ {nat} (suc a) zero    = no λ ()
_≟_ {nat} (suc a) (suc b) with a ≟ b 
... | yes refl = yes refl
... | no  a≢b  = no λ { refl → a≢b refl }

_≟_ {prod A B} (pair a x) (pair b y) with a ≟ b | x ≟ y 
... | yes refl | yes refl = yes refl 
... | no  a≢b  | _        = no λ { refl → a≢b refl }
... | _        | no  x≢y  = no λ { refl → x≢y refl }
