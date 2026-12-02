module Choreo.Context where 

open import Choreo.Participant using (Participant) renaming (_≟_ to _≟P_)
open import Choreo.Binding renaming (_≟_ to _≟B_)
open import Choreo.Ty using (Ty) renaming (_≟_ to _≟T_)
open import Choreo.Val using (Val)
open import Choreo.LocalBinding using (Var ; ALocalBinding)
open import Choreo.LocalContext using (LocalContext)

open import Data.List hiding (all ; lookup) renaming (map to lmap)
open import Data.Product

-- Nota sobre Σ: cada binding lleva su tipo dentro del par, pero el tipo de
-- ABinding / Context ya no dice qué tipos hay. Si más adelante molesta
-- (subst al usar un Val t, pruebas que necesitan saber el tipo de una
-- variable, o igualdades de pares dependientes), la alternativa es
-- indexar el contexto por una List Ty (data Context : List Ty → Set).
-- Por ahora el uso de Σ está confinado a este archivo, así que
-- cambiarlo sería local.
--
-- Quizá no haga falta indexar: si el juicio de tipado de las coreografías
-- lleva la prueba de pertenencia con el tipo visible (Γ ∋ (t , b)), el t
-- no se pierde y un lookup guiado por esa prueba no necesita subst. Sí
-- haría falta si se busca por llave (participante y variable) sin una
-- prueba a mano, o si algún teorema habla de "el contexto tiene
-- exactamente estos tipos". Decisión: esperar a la primera fricción
-- real antes de cambiarlo.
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

open import Data.Bool
open import Data.Bool.ListAction using (all)
open import Data.Product.Properties
open import Relation.Nullary.Negation
open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality

_∌_ : Context → ABinding → Set
Γ ∌ χ = ¬ (Γ ∋ χ)

{-
  ≡-dec : DecidableEquality A → (∀ {a} → DecidableEquality (B a)) →
          DecidableEquality (Σ A B)
  Dónde vive: 
    dentro de un módulo parametrizado, así que lo importas 
    con Data.Product.Properties, como cualquier otro lema.
  Para curiosear: 
    en la línea 70 está Σ-≡,≡→≡, que muestra cómo se arma
    la igualdad de pares dependientes. Está ahí si quieres
    ver la técnica.
-}
_≟AB_ : (φ ψ : ABinding) → Dec (φ ≡ ψ)
_≟AB_ = ≡-dec _≟T_ _≟B_

_∋?_ : (Γ : Context) → (χ : ABinding) → Dec (Γ ∋ χ)
[] ∋? x      = no empty-context
(y ∷ G) ∋? x with x ≟AB y | G ∋? x
... | yes refl  | _         = yes here
... | no  x≢y   | yes G∋x   = yes (there G∋x)
... | no  x≢y   | no  G∌x   = no (λ {here → x≢y refl ; (there p) → G∌x p})



-- _⊃c_, _⊂c_ y _≈_ devuelven Bool: no son 
-- relaciones con pruebas. Sirven para ejecutar, 
-- pero no podrás sacar de ahí que a ≈ b 
-- implica algo. Si más adelante necesitas probar 
-- cosas, una versión proposicional como 
--  ∀ {x} → Γ ∋ x → Δ ∋ x 
-- suele ser más útil.
_⊃c_ _⊂c_ _≈_ : Context → Context → Bool
Γ ⊃c Δ = all (λ x → does (Γ ∋? x)) Δ
Γ ⊂c Δ = all (λ x → does (Δ ∋? x)) Γ
Γ ≈  Δ = (Γ ⊃c Δ) ∧ (Γ ⊂c Δ)

-- module _ where 
--   -- además de ese tipo, lo útil son lemas: insert-here y un
--   -- debilitamiento Γ ∋ χ → insert Γ φ _ ∋ χ
--   insert : (Γ : Context) (χ : ABinding) → Γ ∌v var χ → Context
  

--   lookup : (Γ : Context) (p : Participant) (n : Var)
--         → Dec (Σ Ty λ t → Σ (Val t) λ v → Γ ∋ (t , p , n , v))


module _ where 
  open import Data.Product
  open import Data.Maybe

  open import Choreo.Participant using () renaming (_≟_ to _≟P_)
  open import Data.Nat using () renaming (_≟_ to _≟N_)
  open import Choreo.Ty using () renaming (_≟_ to _≟T_)


  lookup : (Γ : Context) 
        → (p : Participant) → (n : Var) → (t : Ty) 
        → Maybe (Val t) 
  lookup [] p n t = nothing
  lookup ((t₁ , p₁ , n₁ , v ) ∷ G) p n t with p ≟P p₁ |  n ≟N n₁ |  t ≟T t₁
  ... | yes _ | yes _ | yes t≡t₁ = just (subst Val (sym t≡t₁) v)
  ... | _     | _     | _        = lookup G p n t




module _ where 
  open import Data.Nat renaming (_≟_ to _≟N_)
  open import Relation.Nullary.Decidable renaming (map to map-dec)

  var-bound : (n : Var) → ((_ , _ , n' , _) : ABinding) → Dec (n ≡ n')
  var-bound n (_ , _ , n' , _) = n ≟N n'

  data _∋v_ : Context → Var → Set where 
    here : ∀ {Γ t p n v} → ((t , p , n , v) ∷ Γ) ∋v n
    there : ∀ {Γ χ n} → Γ ∋v n → (χ ∷ Γ) ∋v n

  _∋v?_ : (Γ : Context) → (n : Var) → Dec (Γ ∋v n)
  _∋v?_ []      n = no  λ ()
  _∋v?_ (x ∷ Γ) n with var-bound n x | Γ ∋v? n
  ... | yes refl | _ = yes here
  ... | no  _    | yes Γ∋vn = yes (there Γ∋vn)
  ... | no  n≢n  | no  Γ∌vn = no  λ {here → n≢n refl ; (there Γ∋vn) → Γ∌vn Γ∋vn}



  _∌v_ : Context → Var → Set
  Γ ∌v n = ¬ (Γ ∋v n)

toALocal : ABinding → ALocalBinding
toALocal (t , _ , var , val) = t , var , val

projectContext : Context → Participant → LocalContext
projectContext Γ p = lmap toALocal 
  (filter (inParticipansContext p) Γ)
  where 
  inParticipansContext : (p : Participant)  
                        → ((_ , p' , _ , _) : ABinding) 
                        → Dec (p ≡ p')
  inParticipansContext p (_ , p' , _ , _) = p ≟P p'

-- I'm thinking it'd probably be better to define the 
-- `LocalBinding` and `ALocalBiding` on their own, and 
-- then define the (Global) `Binding` and `ABinding` on
--  top of them, basically doing: 
--    `(A)Binding = Participant × (A)LocalBinding`  
-- the (global) `lookup` could also be a `localLookup` 
-- on a projected `Context`. then just prove the semantics
-- are kept.
-- NOTE: Implemented in choreo2 (or so it seems) and choreo3


private module Helper where 
  open import Function

  open import Data.Product
  open import Relation.Unary


  _⊗_ : {I : Set} → Set → (I → Set) → I → Set 
  A ⊗ B = (λ _ → A) ∩ B -- where (λ _ → A) and B are Predicates

  _,,_ : {A I : Set} {B : I → Set}  
       → A → ((i : I) → B i) 
       → (i : I) → (A ⊗ B) i
  a ,, b = < const a , b >

  -- indexed-prod : {A I : Set} {B : I → Set} → (A ⊗ (λ i → B i)) ↔ (λ i → A × B i)
  -- indexed-prod = ?