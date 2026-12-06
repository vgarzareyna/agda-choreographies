module Choreo.Context.Base where 

open import Data.List
open import Data.Nat
open import Data.Product

open import Choreo.DSL
open import Choreo.Participant

Cont : Set
Cont = ∀{t} → Participant × ℕ × Val t

Context : Set
Context = List Cont

variable 
    Γ : Context
    χ φ : Cont

data _∋_ : Context → Cont → Set where 
  here : (χ ∷ Γ) ∋ χ
  there : (Γ ∋ χ) → ((φ ∷ Γ) ∋ χ)


