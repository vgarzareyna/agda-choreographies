module Choreo.LocalBinding where 

module Var where
  open import Data.Nat renaming (_≟_ to _≟N_)
  open import Relation.Binary.PropositionalEquality
  open import Relation.Nullary.Decidable

  Var : Set
  Var = ℕ 

  _≟_ : (a b : Var) → Dec (a ≡ b)
  _≟_ = _≟N_

open Var using (Var) renaming (_≟_ to _≟N_) public

open import Choreo.Ty renaming  (_≟_ to _≟T_)
open import Choreo.Val renaming  (_≟_ to _≟V_)

open import Data.Product

open import Relation.Unary

LocalBinding : Ty → Set 
LocalBinding t = Var × (Val t)


open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality

lb-dec : {t : Ty} → (a b : LocalBinding t) → Dec (a ≡ b)
lb-dec (n , v) (n' , v') with n ≟N n' | v ≟V v' 
... | yes refl | yes refl = yes refl 
... | no  n≢n' | _        = no λ {refl → n≢n' refl}
... | _        | no  v≢v' = no λ {refl → v≢v' refl}


-- Anytype
ALocalBinding : Set 
ALocalBinding = Σ Ty LocalBinding

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable
open import Data.Product.Properties

alb-dec : (a b : ALocalBinding) → Dec (a ≡ b)
alb-dec = ≡-dec _≟T_ lb-dec

