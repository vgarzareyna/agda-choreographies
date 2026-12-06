module Choreo.Context.Properties where 

open import Choreo.Participant renaming (_≟_ to _≟P_) hiding (_==_)
open import Choreo.DSL
open import Choreo.Context.Base

open import Data.Bool hiding (_≟_)
open import Data.List hiding (any ; all)
open import Data.Nat renaming (_≟_ to _≟ℕ_)
open import Data.Bool.ListAction using (all ; any)
open import Data.Product
open import Relation.Nullary
open import Relation.Binary.PropositionalEquality
open import Relation.Binary.HeterogeneousEquality

-- _≅_ : {t : Ty} →  a b : Cont {t} → 


private 
    sameIndex? : {t : Ty} → (a b : Cont) → Dec (a {t} ≅ b {t})
    sameIndex? {t} a b with a {t} | b {t}
    ... | (a₁ , a₂ , a₃) | (b₁ , b₂ , b₃) 
      with a₁ ≟P b₁ | a₂ ≟ℕ b₂ | a₃ ≟V b₃
    ... | yes refl | yes refl | yes refl = yes refl 
    ... | no  a≢b  | _        | _        = no  λ {refl → a≢b refl }
    ... | yes refl | no  a≢b  | _        = no  λ {refl → a≢b refl }
    ... | yes refl | yes refl | no  a≢b  = no  λ {refl → a≢b refl }

    indexEquality : {t0 t1 : Ty} {a b : Cont} → a {t0} ≅ b {t1} → t0 ≡ t1
    indexEquality {bool} {bool} {a} {b} a≅b = refl
    indexEquality {nat}  {nat}  {a} {b} a≅b = refl
    indexEquality {prod t0 t3} {prod t1 t2} {a} {b} a≅b = {!   !}
    indexEquality {nat} {bool} {a} {b} a≅b        = {!   !}
    indexEquality {prod t0 t1} {bool} {a} {b} a≅b = {!   !}
    indexEquality {bool} {nat} {a} {b} a≅b        = {!   !}
    indexEquality {prod t0 t1} {nat} {a} {b} a≅b  = {!   !}
    indexEquality {bool} {prod t1 t2} {a} {b} a≅b = {!   !}
    indexEquality {nat} {prod t1 t2} {a} {b} a≅b  = {!   !}


_≟_ : {t0 t1 : Ty} → (a b : Cont) → Dec (t0 ≡ t1) → Dec (a {t0} ≅ b {t1})
_≟_ {t0} {t1} a b t0≟t1 with t0≟t1
... | yes refl = sameIndex? a b
... | no  t0≢t1 = no λ a≅b → t0≢t1 (indexEquality {t0} {t1} {a} {b} a≅b)

f : ∀ {A : Set} → Dec A → Bool 
f = does


_∋?_ : Context → Cont → Bool 
_∋?_ g x = any (λ y → does ((x {_} ≟ y {_}) {!   !})) g 

-- _≈_ : (c₁ c₂ : Context) → Bool
-- c₁ ≈ c₂ = all (λ c → c₂ ∋? c) c₁
