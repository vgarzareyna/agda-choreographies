module Choreo.Context where 

open import Choreo.Binding
open import Choreo.Ty using (Ty)

open import Data.List
open import Data.Product

ABinding : Set
ABinding = Σ Ty Binding

Context : Set 
Context = List ABinding

data _∋_ : Context → ABinding → Set where 
  here  : { χ  : ABinding} {Γ : Context}         → (χ ∷ Γ) ∋ χ
  there : {χ φ : ABinding} {Γ : Context} → Γ ∋ χ → (φ ∷ Γ) ∋ χ


open import Relation.Nullary.Negation

empty-context : {χ : ABinding} →  ¬ ([] ∋ χ)
empty-context ()



