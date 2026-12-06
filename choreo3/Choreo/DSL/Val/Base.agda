module Choreo.DSL.Val.Base where

open import Choreo.DSL.Ty.Base

data Val : Ty → Set where 
  true  : Val bool
  false : Val bool
  zero  : Val nat
  suc   : Val nat → Val nat
  pair  : {a b : Ty} → Val a → Val b → Val (prod a b)

v-and : Val bool → Val bool → Val bool
v-and true true = true
v-and _    _    = false

v-or : Val bool → Val bool → Val bool
v-or false false = false
v-or _    _    = true

v-ge v-le v-eq : Val nat → Val nat → Val bool
v-ge x zero = true
v-ge zero (suc y) = false
v-ge (suc x) (suc y) = v-ge x y

v-le zero _ = true
v-le (suc x) zero = false
v-le (suc x) (suc y) = v-le x y

v-eq zero zero = true
v-eq zero (suc y) = false
v-eq (suc x) zero = false
v-eq (suc x) (suc y) = v-eq x y

v-ite : {a : Ty} → Val bool → Val a → Val a → Val a
v-ite true  x _ = x
v-ite false _ y = y

v-not : Val bool → Val bool 
v-not true  = false
v-not false = true
