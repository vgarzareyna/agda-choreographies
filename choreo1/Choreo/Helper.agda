module Choreo.Helper where

open import Relation.Unary

_⊗_ : {I : Set} → Set → (I → Set) → I → Set
A ⊗ B = (λ _ → A) ∩ B


