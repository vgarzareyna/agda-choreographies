module Choreo.Expr where 

open import Choreo.LocalBinding
open import Choreo.LocalContext
open import Choreo.Ty
open import Choreo.Val 

open import Data.List hiding (and ; or)
open import Data.Product
open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality
open import Data.Product.Properties

lb-to-alb : {t : Ty} → LocalBinding t → ALocalBinding
lb-to-alb {t} χ = (t , χ)

private 
  var-lb-dec : (v₀ : Var) → {t : Ty} → ((v , _) : LocalBinding t) → Dec (v₀ ≡ v)
  var-lb-dec v₀ (v , _) = var-dec v₀ v

  var-alb-dec : {t₀ : Ty} (v₀ : Var) → ((t , v , x) : ALocalBinding) → Dec (v₀ ≡ v × t₀ ≡ t)
  var-alb-dec {t₀} v₀ (t , b@(v , _) ) = (var-lb-dec v₀ {t} b) ×-dec (ty-dec t₀ t)

  data _∈v_ : Var → LocalContext → Set where -- → Dec (v₀ ≡ v)
    here-v  : ∀ {Γ χ} {t x} → χ ∈v ( (t , χ , x) ∷ Γ )
    there-v : ∀ {Γ χ φ} → χ ∈v Γ → χ ∈v (φ ∷ Γ) 

  -- TODO: Prove local context semantics

  var-bound : (v : Var) → {t : Ty} → (Γ : LocalContext) → Dec (v ∈v Γ)
  var-bound v [] = no λ ()
  var-bound v {t} (b ∷ Γ) with var-alb-dec {t} v b | var-bound v {t} Γ
  ... | yes (refl , refl) | _ = yes here-v
  ... | no  v≢x  | yes v∈Γ    = yes (there-v v∈Γ)
  ... | no  v≢x  | no  v∉Γ    = no (λ {here-v → v≢x (refl , _)
                                     ; (there-v v∈Γ) → v∉Γ v∈Γ})

-- TODO: Add sum types
data Expr (Γ : LocalContext) : Ty → Set where 
  val : {t : Ty} → Val t → Expr Γ t
  -- var : {t : Ty} → (χ : LocalBinding t) → {True (lc-elem-dec Γ (t , χ))} → Expr Γ t
  var : {t : Ty} → (χ : Var) → {True (var-bound χ {t} Γ)} → Expr Γ t

  not : Expr Γ bool → Expr Γ bool
  and : Expr Γ bool → Expr Γ bool → Expr Γ bool
  or  : Expr Γ bool → Expr Γ bool → Expr Γ bool
  if  : {t : Ty} → Expr Γ bool → Expr Γ t → Expr Γ t → Expr Γ t
  pair : {s t : Ty} → Expr Γ s → Expr Γ t → Expr Γ (prod s t)
  fst  : {s t : Ty} → Expr Γ (prod s t) → Expr Γ s
  snd  : {s t : Ty} → Expr Γ (prod s t) → Expr Γ t

open import Relation.Nullary.Negation

_∉v_ : Var → LocalContext →  Set 
v ∉v Γ = ¬ (v ∈v Γ)

open import Relation.Unary

private 
  -- helper2 : ∀ {v χ Γ} → v ∉v (χ ∷ Γ) → v ∉v Γ 
  -- helper2 v∉χ∷Γ v∈Γ = v∉χ∷Γ (there-v v∈Γ)

  ∋-to-∈v : ∀ {t v x Γ} → Γ ∋ (t , v , x) → v ∈v Γ
  ∋-to-∈v here      = here-v
  ∋-to-∈v (there x) = there-v (∋-to-∈v x)

  ∉v-to-∌ : ∀ {t v x Γ} → v ∉v Γ → Γ ∌ (t , v , x)
  ∉v-to-∌ v∉Γ = λ { here → v∉Γ here-v
                  ; (there Γ∋b) → v∉Γ (there-v (∋-to-∈v Γ∋b)) }


  -- helper0 : ∀ {t v x Γ}→ v ∈v Γ → Γ ∋ (t , v , x)
  -- helper0 here-v = {! here  !}
  -- helper0 (there-v v∈Γ) = there (helper0 v∈Γ)

  val-ex-dec : (v : Var) → (Γ : LocalContext) 
             → Dec (v ∈v Γ) → Dec (∃[ t ] (∃[ x ] Γ ∋ (t , v , x))) 
  val-ex-dec v Γ (yes (here-v {_} {_} {t} {x})) = yes (t , x , here)
  val-ex-dec v Γ (yes (there-v b∈Γ)) 
    = yes {!   !}
  val-ex-dec v Γ (no  v∉Γ) = no λ {∃t∃x→tvx → v∉Γ (∋-to-∈v ((λ (_ , _ , p) → p) ∃t∃x→tvx))}
  -- val-ex-dec v Γ (no  v∉Γ) 
  --   = no λ {(t∈Val , Γ∋⟨t,v,t∈Val⟩) 
  --   → ∉v-to-∌ v∉Γ Γ∋⟨t,v,t∈Val⟩}

getVal : {t : Ty} → (v : Var) → (Γ : LocalContext) → {True (var-bound v {t} Γ)} → Val t 
getVal v ((t , v' , x) ∷ Γ) {var-bound} 
  = toWitness {a? = {!   !}}{! var-bound  !}


private 
  val-not : Val bool → Val bool
  val-not false = true
  val-not true  = false

  val-and val-or : Val bool → Val bool → Val bool
  val-and true true = true
  val-and _    _    = false

  val-or false false  = false 
  val-or _     _      = true 

  val-if  : {t : Ty} → Val bool → Val t → Val t → Val t
  val-if true ex₁ ex₂ = ex₁
  val-if false ex₁ ex₂ = ex₂

  val-pair : {s t : Ty} → Val s → Val t → Val (prod s t)
  val-pair = pair

  val-fst  : {s t : Ty} → Val (prod s t) → Val s
  val-fst (pair f _) = f

  val-snd  : {s t : Ty} → Val (prod s t) → Val t
  val-snd (pair _ s) = s


evalExpr : {Γ : LocalContext} {t : Ty} → Expr Γ t → Val t
evalExpr (val x)             = x
evalExpr {Γ} {t} (var χ {b}) = getVal {t} χ Γ {b}
evalExpr (not ex)            = val-not (evalExpr ex)
evalExpr (and ex ex₁)        = val-and (evalExpr ex) (evalExpr ex₁)
evalExpr (or ex ex₁)         = val-or (evalExpr ex) (evalExpr ex₁)
evalExpr (if ex ex₁ ex₂)     = val-if (evalExpr ex) (evalExpr ex₁) (evalExpr ex₂)
evalExpr (pair ex ex₁)       = val-pair (evalExpr ex) (evalExpr ex₁)
evalExpr (fst ex)            = val-fst (evalExpr ex)
evalExpr (snd ex)            = val-snd (evalExpr ex)
