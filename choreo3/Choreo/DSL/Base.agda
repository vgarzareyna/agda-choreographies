module Choreo.DSL.Base where 

open import Choreo.DSL.Ty.Base public
open import Choreo.DSL.Val.Base public
open import Choreo.DSL.Expr.Base public

module _ where
    private 
        f : Val bool → Val nat
        f x = execExpr (
            IF (VAL x) 
            THEN (VAL zero) 
            ELSE (VAL (suc zero)) )



