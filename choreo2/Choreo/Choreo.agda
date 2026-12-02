module Choreo.Choreo where 

open import Choreo.Participant renaming (_≟_ to _≟P_)
open import Choreo.LocalBinding using (Var)
open import Choreo.Context using (Context ; _∋_ ; _∋?_ ; _∋v?_)
open import Choreo.Ty using (Ty)
open import Choreo.Val using (Val)
open import Choreo.Expr using (Expr ; runExpr)

open import Data.Nat using (ℕ ; suc)
open import Data.List using (_∷_ ; [])
open import Data.Product using (_,_)

open import Relation.Nullary.Decidable


data Choreo : {_ : Context} → Set where 
  end : Choreo {[]}

  local : {Γ : Context} (n : Var) 
        → (p : Participant) → (t : Ty) → (ex : Expr t)
        → {False (Γ ∋v? n)}
        → Choreo {Γ}
        → Choreo {((t , p , n , runExpr ex) ∷ Γ)}

  -- is this gonna cause issues when trying to 
  -- send a specific variable? Maybe force n to 
  -- be given? It'd also be nice if I could return 
  -- a proof that the value exists (maybe by using 
  -- a "smart constructor" that returns 
  --   `(Choreo (x ∷ Γ)) × (Γ ∋ x))`
  -- ...
  comm : {Γ : Context} 
       → (from to : Participant) 
       → {False (from ≟P to)} -- ensure from ≢ to
       → (t : Ty) → (n : Var) → {v : Val t}
       → Γ ∋ (t , from , n , v)             -- Removed
      --  → {True (Γ ∋? (t , from , n , v) )}  -- Added
       → Choreo {Γ}
       → Choreo {((t , to , suc n , v) ∷ Γ)} -- use `suc n` instead?


-- local' : {Γ : Context} (n : Var) 
--         → (p : Participant) → (t : Ty) → (ex : Expr t)
--         → False (Γ ∋v? n)
--         → Choreo {Γ}
--         → Choreo {((t , p , n , runExpr ex) ∷ Γ)}
-- local' {Γ} n p t ex Γ∋v?n = local {Γ} n p t ex {Γ∋v?n} 

-- -- Just in case `comm` gets awkward...
-- comm' : {Γ : Context} 
--        → (from to : Participant) 
--        → False (from ≟P to) -- ensure from ≢ to
--        → (t : Ty) → (v : Val t) → {v : Val t}
--        → Γ ∋ (t , from , n , v) 
--        → Choreo {Γ}
--        → Choreo {((t , to , suc n , v) ∷ Γ)} -- use `suc n` instead?
-- comm' {Γ} {n} from to from≢to = comm {Γ} {n} from to {from≢to}

module _ where 
  open import Choreo.Participant using (Alice ; Bob)
  open import Choreo.Expr
  open import Choreo.Ty using (bool)
  open import Choreo.Val using (true ; false)
  open import Choreo.Context using (there ; here)
  open import Data.Nat
  open import Data.Unit using (⊤)
  open import Function using (_∘_)

  open import Data.Bool using (T)


  private 

    f : Choreo
    f = ( (local 3 Bob   bool (VAL true)) 
        ∘ (comm Alice Bob bool zero (there here))
        ∘ (local 1 Bob   bool (VAL false)) 
        ∘ (local 0 Alice bool (VAL false))
        ) end