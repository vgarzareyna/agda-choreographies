module Choreo.DSL.Val.Properties where

open import Choreo.DSL.Val.Base
open import Choreo.DSL.Ty.Base

open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality

_≟_ : {t : Ty} → (v₁ v₂ : Val t) → Dec (v₁ ≡ v₂)
_≟_ {bool} true  true  = yes refl
_≟_ {bool} false false = yes refl
_≟_ {bool} true  false = no (λ ())
_≟_ {bool} false true  = no (λ ())

_≟_ {nat} zero    zero    = yes refl
_≟_ {nat} zero    (suc b) = no (λ ())
_≟_ {nat} (suc a) zero    = no (λ ())
_≟_ {nat} (suc a) (suc b) with _≟_ {nat} a b
... | yes refl = yes refl 
... | no a≢b = no λ { refl → a≢b refl}

_≟_ {prod t s} (pair a x) (pair b y) with _≟_ {t} a b | _≟_ {s} x y
... | yes refl | yes refl = yes refl 
... | no a≢b | _          = no λ {refl → a≢b refl}
... | _      | no x≢y     = no λ {refl → x≢y refl}