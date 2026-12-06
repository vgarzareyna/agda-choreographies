module Choreo.DSL.Expr.Base where

open import Choreo.DSL.Ty.Base
open import Choreo.DSL.Val.Base

data Expr : Ty → Set where 
  VAL : {a : Ty} → Val a → Expr a
  AND : Expr bool → Expr bool → Expr bool
  OR  : Expr bool → Expr bool → Expr bool
  NOT : Expr bool → Expr bool
  GE : Expr nat → Expr nat → Expr bool
  LE : Expr nat → Expr nat → Expr bool
  EQ : Expr nat → Expr nat → Expr bool
  IF_THEN_ELSE_ : {a : Ty} → Expr bool → Expr a → Expr a → Expr a

execExpr : {t : Ty} → Expr t → Val t
execExpr (VAL x)   = x
execExpr (AND x y) = v-and (execExpr x) (execExpr y)
execExpr (OR  x y) = v-or (execExpr x) (execExpr y)
execExpr (NOT x)   = (v-not) (execExpr x)
execExpr (GE  x y) = v-ge (execExpr x) (execExpr y)
execExpr (LE  x y) = v-le (execExpr x) (execExpr y)
execExpr (EQ  x y) = v-eq (execExpr x) (execExpr y)
execExpr (IF  ex THEN ex₁ ELSE ex₂) 
  = v-ite (execExpr ex) (execExpr ex₁) (execExpr ex₂)