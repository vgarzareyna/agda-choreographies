{-# OPTIONS --guardedness #-}

open import Data.Bool.Base
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)

open import Choreo.Participant
open import Choreo.DSL

Context : Set 


data Choreo : Set where
  done : Choreo
  -- proc : (who : Participant) → 
  --        (t : Ty) → 
  --        (pl : Expr t) → 
  comm : (from to : Participant) →
         (t : Ty) →
         (pl : Expr t) →
         (Val t → Choreo) →
         Choreo


data LocalProg (p : Participant) : Set where
  l-done : LocalProg p
  l-send : (t : Ty) → Expr t → LocalProg p → LocalProg p 
  l-recv : (t : Ty) → (Expr t → LocalProg p) → LocalProg p 


project : (p : Participant) → Choreo → LocalProg p
project p done = l-done
project p (comm from to t v cont) with p ≟ from | p ≟ to
... | yes _ | _     = l-send t 
  v (project p (cont (execExpr v))) 
... | _     | yes _ = l-recv t 
  (λ v' → project p (cont (execExpr v')))
... | no  _ | no  _ = project p (cont (execExpr v))


ex1a : Val bool → Val nat → Choreo
ex1a b n = comm Alice Bob bool (VAL b) λ where
  true  → done
  false → comm Bob Alice nat (VAL n) λ where 
    _ → done

ex1b : Val bool → Val nat → LocalProg _
ex1b b n = project Bob (ex1a b n)


module _ where 
  open import IO 
  open import Data.List
  open import Data.String

  writeProg : {p : Participant} → LocalProg p → List String
  writeProg l-done = "Done." ∷ []
  writeProg (l-send t x p) = "Sending data..." ∷ writeProg p
  writeProg (l-recv t p)   = "Receiving data..." ∷ writeProg (p (VAL dummy))
    where
    dummy : ∀ {t} → Val t
    dummy {bool} = false
    dummy {nat}  = zero
    dummy {prod t t₁} = pair dummy dummy

  main : Main 
  main = run do 
    putStrLn "hello! :3"
    IO.List.mapM′ putStrLn (writeProg (ex1b false (suc zero)))

