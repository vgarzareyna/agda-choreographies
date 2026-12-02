module Choreo where 

open import Choreo.Binding public renaming (_≟_ to _≟B_)
open import Choreo.Context public
open import Choreo.Participant public renaming (_≟_ to _≟P_)
open import Choreo.Ty public renaming (_≟_ to _≟T_)
open import Choreo.Val public renaming (_≟_ to _≟V_)

open import Choreo.LocalBinding public
open import Choreo.LocalContext public
  renaming ( _∋_ to _∋-l_ 
           ; _∌_ to _∌-l_
           ; _⊃c_ to _⊃c-l_ 
           ; _⊂c_ to _⊂c-l_ 
           ; _≈_ to _≈-l_ )
open import Choreo.Expr public
open import Choreo.Choreo public