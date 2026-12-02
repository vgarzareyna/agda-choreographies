module Choreo.Expr where 

open import Choreo.Ty using (Ty ; bool ; nat ; prod)
open import Choreo.Val using (Val ; module Operations)

data Expr : Ty → Set where 
  VAL : {A : Ty} → Val A → Expr A

  NOT : Expr bool → Expr bool 
  AND : Expr bool → Expr bool → Expr bool
  OR  : Expr bool → Expr bool → Expr bool
  
  IF  : {A : Ty} → Expr bool → Expr A → Expr A → Expr A

  PAIR : {A B : Ty} → Expr A → Expr B → Expr (prod A B) 
  FST  : {A B : Ty} → Expr (prod A B) → Expr A
  SND  : {A B : Ty} → Expr (prod A B) → Expr B

open Operations

runExpr : {A : Ty} → Expr A → Val A
runExpr (VAL x)    = x
runExpr (NOT b)    = val-not (runExpr b)
runExpr (AND a b)  = val-∧ (runExpr a) (runExpr b)
runExpr (OR a b)   = val-∨ (runExpr a) (runExpr b)
runExpr (IF b x y) = val-if (runExpr b) (runExpr x) (runExpr y)
runExpr (PAIR x y) = val-pair (runExpr x) (runExpr y)
runExpr (FST p)    = val-fst (runExpr p)
runExpr (SND p)    = val-snd (runExpr p)


