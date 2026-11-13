module Choreo.Role where

open import Data.Nat

Role : Set 
Role = ℕ

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable

role-dec : (a b : Role) → Dec (a ≡ b)
role-dec = _≟_

open import Data.Empty
open import Data.Unit

-- f : {a : Role} → True (role-dec a a) ≡ ⊥
-- f = {!   !}
