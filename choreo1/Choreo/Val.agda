module Choreo.Val where 

open import Choreo.Ty

data Val : Ty → Set where 
  false : Val bool
  true  : Val bool
  zero  : Val nat 
  suc   : Val nat → Val nat
  pair  : {A B : Ty} → Val A → Val B → Val (prod A B)

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable

val-dec : {t : Ty} → (a b : Val t) → Dec (a ≡ b)
val-dec {bool} false false = yes refl
val-dec {bool} true  true  = yes refl
val-dec {bool} false true  = no λ ()
val-dec {bool} true  false = no λ ()

val-dec {nat} zero zero = yes refl
val-dec {nat} zero (suc b) = no λ ()
val-dec {nat} (suc a) zero = no λ ()
val-dec {nat} (suc a) (suc b) with val-dec a b 
... | yes refl = yes refl
... | no  a≢b  = no  λ {refl → a≢b refl}

val-dec {prod A B} (pair a x) (pair b y) with val-dec a b | val-dec x y 
... | yes refl | yes refl = yes refl
... | no  a≢b  | _        = no λ { refl → a≢b refl }
... | _        | no  x≢y  = no λ { refl → x≢y refl }



open import Data.Product
open import Data.Product.Properties
open import Relation.Nullary.Decidable 
open import Relation.Binary.PropositionalEquality 

AVal : Set
AVal = Σ Ty Val

aval-dec : (a b : AVal) → Dec (a ≡ b)
aval-dec = ≡-dec ty-dec val-dec

