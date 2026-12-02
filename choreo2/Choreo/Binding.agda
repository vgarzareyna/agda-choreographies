module Choreo.Binding where 

open import Choreo.Ty hiding (_≟_)
open import Choreo.Val renaming (_≟_ to _≟V_)
open import Choreo.Participant renaming (_≟_ to _≟P_)
open import Choreo.LocalBinding using (Var)

open import Data.Product
open import Data.Nat renaming (_≟_ to _≟N_)
open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable

Binding : Ty →  Set 
Binding t = Participant × Var × (Val t)

_≟_ : {t : Ty} → (a b : Binding t) → Dec (a ≡ b)
_≟_ (a , b , c) (x , y , z) with a ≟P x | b ≟N y | c ≟V z
... | yes refl | yes refl | yes refl = yes refl
... | no  a≢x  | _        | _        = no λ {refl → a≢x refl}
... | _        | no  b≢y  | _        = no λ {refl → b≢y refl}
... | _        | _        | no  c≢z  = no λ {refl → c≢z refl}
