module Choreo.LocalBinding where 

open import Choreo.Ty
open import Choreo.Val

open import Data.Product
open import Relation.Unary

module _ where 
  open import Relation.Binary.PropositionalEquality
  open import Relation.Nullary.Decidable
  open import Data.Nat renaming (_≟_ to _≟ℕ_)

  Var : Set 
  Var = ℕ
  
  var-dec : (a b : Var) → Dec (a ≡ b)
  var-dec = _≟ℕ_

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable


LocalBinding : Ty → Set 
LocalBinding = (λ _ → Var) ∩ Val

lb-dec : {t : Ty} → (a b : LocalBinding t) → Dec (a ≡ b)
lb-dec (n , v) (n' , v') with var-dec n n' | val-dec v v'
... | yes refl | yes refl = yes refl 
... | no  n≢n' | _        = no λ {refl → n≢n' refl}
... | _        | no  v≢v' = no λ {refl → v≢v' refl}

ALocalBinding : Set 
ALocalBinding = Σ Ty LocalBinding

open import Data.Product.Properties

alb-dec : (a b : ALocalBinding) → Dec (a ≡ b)
alb-dec = ≡-dec ty-dec lb-dec


