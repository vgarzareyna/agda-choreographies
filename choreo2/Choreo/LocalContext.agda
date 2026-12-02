module Choreo.LocalContext where 

open import Choreo.LocalBinding

open import Data.List hiding (all)

LocalContext : Set 
LocalContext = List ALocalBinding

-- Proofs 

open import Relation.Nullary.Negation

data _∋_ : LocalContext → ALocalBinding → Set where 
  here : ∀ {Γ χ} → (χ ∷ Γ) ∋ χ
  there : ∀ {Γ χ φ} → Γ ∋ χ → (φ ∷ Γ) ∋ χ

_∌_ : LocalContext → ALocalBinding → Set
Γ ∌ χ = ¬ (Γ ∋ χ)

--- Properties

open import Data.Bool
open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality

lc-empty : ∀ {χ} → [] ∌ χ
lc-empty ()

lc-∋-dec : (Γ : LocalContext) → (χ : ALocalBinding) → Dec (Γ ∋ χ)
lc-∋-dec [] _ = no lc-empty
lc-∋-dec (φ ∷ Γ) χ with alb-dec φ χ | lc-∋-dec Γ χ
... | yes refl | _       = yes (here)
... | _        | yes Γ∋χ = yes (there Γ∋χ)
... | no  φ≢χ  | no  Γ∌χ = no  λ {here → φ≢χ refl ; (there Γ∋χ) → Γ∌χ Γ∋χ}


private 
  _∋?_ : (Γ : LocalContext) → (χ : ALocalBinding) → Dec (Γ ∋ χ)
  _∋?_ = lc-∋-dec

module _ where
  open import Choreo.Ty renaming (_≟_ to _≟T_)
  open import Choreo.Val
  open import Data.Maybe
  open import Data.Product
  open import Data.Product.Properties


  localLookup : (Γ : LocalContext)
                → (n : Var) → (t : Ty)
                → Maybe (Val t) 
  localLookup [] _ _ = nothing
  localLookup ((t₁ , n₁ , v) ∷ G) n t with t ≟T t₁ | n ≟N n₁
  ... | yes t≡t₁ | yes n≡n₁ = just (subst Val (sym t≡t₁) v)
  ... | _        | _        = localLookup G n t

  localLookup-dec : (Γ : LocalContext)
                  → (t : Ty) → (n : Var)
                  → Dec (∃[ v ] Γ ∋ (t , n , v) ) 
  localLookup-dec [] t n = no λ {exists → lc-empty (proj₂ exists)}
  localLookup-dec ((t0 , n0 , v0) ∷ Γ) t n with t ≟T t0 | n ≟N n0 |  (localLookup-dec Γ t n)
  ... | yes refl | yes refl | _ = yes ((v0 , here))
  ... | _        | _        | yes Γ∋tnv = yes (proj₁ Γ∋tnv , there (proj₂ Γ∋tnv) )
  ... | no  t≢t0 | _        | no Γ∌tnv = no λ {(v , here) → t≢t0 refl
                                             ; (v , there Γ∋tnv) → Γ∌tnv ((v , Γ∋tnv))}
  ... | _        | no  n≢n0 | no Γ∌tnv = no λ {(v , here) → n≢n0 refl
                                             ; (v , there Γ∋tnv) → Γ∌tnv ((v , Γ∋tnv))}

open import Data.Bool.ListAction using (all)

-- _⊃c_, _⊂c_ y _≈_ devuelven Bool: no son 
-- relaciones con pruebas. Sirven para ejecutar, 
-- pero no podrás sacar de ahí que a ≈ b 
-- implica algo. Si más adelante necesitas probar 
-- cosas, una versión proposicional como 
--  ∀ {x} → Γ ∋ x → Δ ∋ x 
-- suele ser más útil.
_⊃c_ _⊂c_ _≈_ : (Γ Δ : LocalContext) → Bool -- ∀ {x} →  Dec (Γ ∋ x → Δ ∋ x )
Γ ⊃c Δ = all (λ x → does (Γ ∋? x)) Δ
Γ ⊂c Δ = all (λ x → does (Δ ∋? x)) Γ
Γ ≈  Δ = (Γ ⊃c Δ) ∧ (Γ ⊂c Δ)