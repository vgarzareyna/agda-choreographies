module Choreo.DSL.Ty.Properties where

 
open import Choreo.DSL.Ty.Base

open import Relation.Nullary
open import Relation.Binary.PropositionalEquality

_≟_ : (t s : Ty) → Dec (t ≡ s)
bool      ≟ nat       = no λ ()
bool      ≟ prod s s₁ = no λ ()
nat       ≟ bool      = no λ ()
nat       ≟ prod s s₁ = no λ ()
prod t t₁ ≟ bool      = no λ ()
prod t t₁ ≟ nat       = no λ ()

bool ≟ bool           = yes refl
nat ≟ nat             = yes refl
prod t t₁ ≟ prod s s₁ with t ≟ s | t₁ ≟ s₁
... | yes refl | yes refl = yes refl
... | no  t≢s  | _        = no λ {refl → t≢s refl}
... | _        | no t≢s   = no λ {refl → t≢s refl}