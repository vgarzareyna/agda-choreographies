module Choreo.Participant.Properties where 

open import Choreo.Participant.Base 
open import Relation.Nullary using (Dec ; yes ; no)
open import Relation.Binary.PropositionalEquality using (_≡_ ; refl)


_≟_ : (p q : Participant) → Dec (p ≡ q)
Alice   ≟ Alice    = yes refl
Bob     ≟ Bob      = yes refl
-- Charley ≟ Charley  = yes refl
-- Dave    ≟ Dave     = yes refl
-- Erin    ≟ Erin     = yes refl
-- Frank   ≟ Frank    = yes refl

Alice   ≟ Bob     = no λ ()
-- Alice   ≟ Charley = no λ ()
-- Alice   ≟ Dave    = no λ ()
-- Alice   ≟ Erin    = no λ ()
-- Alice   ≟ Frank   = no λ ()

Bob     ≟ Alice   = no λ ()
-- Bob     ≟ Charley = no λ ()
-- Bob     ≟ Dave    = no λ ()
-- Bob     ≟ Erin    = no λ ()
-- Bob     ≟ Frank   = no λ ()

-- Charley ≟ Alice   = no λ ()
-- Charley ≟ Bob     = no λ ()
-- Charley ≟ Dave    = no λ ()
-- Charley ≟ Erin    = no λ ()
-- Charley ≟ Frank   = no λ ()

-- Dave    ≟ Alice   = no λ ()
-- Dave    ≟ Bob     = no λ ()
-- Dave    ≟ Charley = no λ ()
-- Dave    ≟ Erin    = no λ ()
-- Dave    ≟ Frank   = no λ ()

-- Erin    ≟ Alice   = no λ ()
-- Erin    ≟ Bob     = no λ ()
-- Erin    ≟ Charley = no λ ()
-- Erin    ≟ Dave    = no λ ()
-- Erin    ≟ Frank   = no λ ()

-- Frank   ≟ Alice   = no λ ()
-- Frank   ≟ Bob     = no λ ()
-- Frank   ≟ Charley = no λ ()
-- Frank   ≟ Dave    = no λ ()
-- Frank   ≟ Erin    = no λ ()
