module Choreo.Ty where 

open import Relation.Binary.PropositionalEquality
open import Relation.Nullary.Decidable

data Ty : Set where 
  bool : Ty 
  nat  : Ty 
  prod : Ty → Ty → Ty
  -- _~>_ : Ty → Ty → Ty
  -- sum : Ty → Ty → Ty → Ty  -- : (A ~> C) → (B ~> C) → C

_≟_ : (a b : Ty) → Dec (a ≡ b)
bool ≟ bool             = yes refl
nat  ≟ nat              = yes refl

(prod a x) ≟ (prod b y) with a ≟ b | x ≟ y 
... | yes refl | yes refl = yes refl
... | no  a≢b  | _        = no λ {refl → a≢b refl}
... | _        | no  x≢y  = no λ {refl → x≢y refl}

-- (sum a x) ≟ (sum b y) with  a ≟ b | x ≟ y 
-- ... | yes refl | yes refl = yes refl
-- ... | no  a≢b  | _        = no λ {refl → a≢b refl}
-- ... | _        | no  x≢y  = no λ {refl → x≢y refl}

bool       ≟ nat        = no λ ()
bool       ≟ (prod b y) = no λ ()
-- bool       ≟ (sum  b y) = no λ ()
nat        ≟ bool       = no λ ()
nat        ≟ (prod b y) = no λ ()
-- nat        ≟ (sum  b y) = no λ ()
(prod _ _) ≟ bool       = no λ ()
(prod _ _) ≟ nat        = no λ ()
-- (prod a x) ≟ (sum  b y) = no λ ()
-- (sum  a x) ≟ bool       = no λ ()
-- (sum  a x) ≟ nat        = no λ ()
-- (sum  a x) ≟ (prod b y) = no λ ()

