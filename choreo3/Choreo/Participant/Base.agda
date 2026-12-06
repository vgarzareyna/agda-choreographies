module Choreo.Participant.Base where

open import Data.Bool

data Participant : Set where 
  Alice Bob : Participant 
  -- Charley Dave Erin Frank : Participant 



_==_ : Participant → Participant → Bool
Alice   == Alice    = true
Bob     == Bob      = true
-- Charley == Charley  = true
-- Dave    == Dave     = true
-- Erin    == Erin     = true
-- Frank   == Frank    = true
_       == _        = false