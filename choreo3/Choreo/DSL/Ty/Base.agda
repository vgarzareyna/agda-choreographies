module Choreo.DSL.Ty.Base where 

data Ty : Set where
  bool : Ty
  nat  : Ty
  prod : Ty → Ty → Ty