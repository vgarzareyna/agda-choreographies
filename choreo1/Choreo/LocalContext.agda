module Choreo.LocalContext where 

open import Choreo.Ty
open import Choreo.Val
open import Choreo.LocalBinding 

open import Data.List

LocalContext : Set
LocalContext = List ALocalBinding

open import Relation.Nullary.Negation

-- Proof that a context DOES contain a binding
data _∋_ : LocalContext → ALocalBinding → Set where 
  here : ∀ {Γ γ} → (γ ∷ Γ) ∋ γ
  there : ∀ {Γ γ χ} → Γ ∋ γ → (χ ∷ Γ) ∋ γ

-- Proof that a context does NOT contain a binding
_∌_ : LocalContext → ALocalBinding → Set
Γ ∌ γ = ¬ (Γ ∋ γ)

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable

-- Proof that an empty context does NOT contain a binding
lc-empty : {χ : ALocalBinding} → [] ∌ χ
lc-empty ()

-- Decision procedure to prove equality between local contexts
lc-dec : (a b : LocalContext) → Dec (a ≡ b)
lc-dec [] [] = yes refl
lc-dec [] (δ ∷ Δ) = no λ ()
lc-dec (γ ∷ Γ) [] = no λ ()
lc-dec (γ ∷ Γ) (δ ∷ Δ) with alb-dec γ δ | lc-dec Γ Δ
... | yes refl | yes refl = yes refl
... | no  γ≢δ  | _        = no λ {refl → γ≢δ refl}
... | _        | no  Γ≢Δ  = no λ {refl → Γ≢Δ refl}

lc-elem-dec : (Γ : LocalContext) → (γ : ALocalBinding) → Dec (Γ ∋ γ)
lc-elem-dec [] χ      = no lc-empty
lc-elem-dec (γ ∷ Γ) χ with alb-dec γ χ | lc-elem-dec Γ χ
... | yes refl | _ = yes here
... | _        | yes Γ∋χ = yes (there Γ∋χ)
... | no  γ≢χ  | no  Γ∌χ = no (λ {here → γ≢χ refl ; (there Γ∋χ) → Γ∌χ Γ∋χ})

open import Data.List renaming (map to lmap)

_⊆?_ : (Γ Δ : LocalContext) → {x : ALocalBinding} → Dec (Γ ∋ x → Δ ∋ x)
_⊆?_ Γ Δ {χ} = lc-elem-dec Γ χ →-dec lc-elem-dec Δ χ

_⊇?_ : (Γ Δ : LocalContext) → {x : ALocalBinding} → Dec (Δ ∋ x → Γ ∋ x)
Γ ⊇? Δ = Δ ⊆? Γ

private 
  open import Data.Product

  _⇔_ : Set → Set → Set
  A ⇔ B = (A → B) × (B → A)

_≈?_ : (Γ Δ : LocalContext) → {x : ALocalBinding} → Dec ((Δ ∋ x) ⇔ (Γ ∋ x))
Γ ≈? Δ = (Γ ⊇? Δ) ×-dec (Γ ⊆? Δ)

-- should I expose `_⇔_`?
