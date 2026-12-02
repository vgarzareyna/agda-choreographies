module Choreo.Context where 

open import Choreo.Binding renaming (_≟_ to _≟B_)
open import Choreo.Ty using (Ty) renaming (_≟_ to _≟T_)

open import Data.List hiding (all)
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
open import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality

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
