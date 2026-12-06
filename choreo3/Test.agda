open import Data.Nat using (zero; suc; _*_) renaming (ℕ to Nat)

factCPS : ∀ {r : Set} → Nat → (Nat → r) → r
factCPS zero k = k 1
factCPS (suc n) k = factCPS n (λ m → k (suc n * m))



factCSP 3 f
= factCSP 2 (λ n → f (3 * n))
= factCSP 1 (λ m → (λ n → f (3 * n)) (2 * m))
= factCSP 0 (λ x → (λ m → (λ n → f (3 * n)) (2 * m)) (1 * x))
= (λ x → (λ m → (λ n → f (3 * n)) (2 * m)) (1 * x)) 1
= (λ m → (λ n → f (3 * n)) (2 * m)) (1 * 1)
= (λ n → f (3 * n)) (2 * (1 * 1))
= f (3 * (2 * (1 * 1)))