module Choreo.Ty where

data Ty : Set where 
  bool : Ty 
  nat  : Ty
  prod : Ty → Ty → Ty

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable


ty-dec : (a b : Ty) → Dec (a ≡ b)
ty-dec bool bool = yes refl
ty-dec nat nat = yes refl
ty-dec (prod a x) (prod b y) with ty-dec a b | ty-dec x y
... | yes refl | yes refl = yes refl
... | no  a≢b  | _        = no λ {refl → a≢b refl}
... | _        | no  x≢y  = no λ {refl → x≢y refl}

ty-dec bool nat = no λ ()
ty-dec bool (prod b b₁) = no λ ()
ty-dec nat bool = no λ ()
ty-dec nat (prod b b₁) = no λ ()
ty-dec (prod a a₁) bool = no λ ()
ty-dec (prod a a₁) nat = no λ ()

