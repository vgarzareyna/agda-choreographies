# Choreo3 

My third attempt at creating a choreographic programming library.
This is being developed in parallel to Choreo2 (in my free time).
Whenever I learn one way NOT to do things over in Choreo2, I try
to implement things better over here. `:)`

## TODO
- [ ] `LocalContext`'s `lookup`, etc. (look at the implementation and notes over at Choreo2)
- [ ] `GlobalBinding = (λ _ → Role) ∩ Val` (LocalBinding with a new value for the Role), with it's `Dec (a ≡ b)`
- [ ] `AGlobalBinding = Σ Ty GlobalBinding`, with it's `Dec (a ≡ b)`
- [ ] `GlobalContext = List AGlobalBinding`, with it's `Dec (a ≡ b)`, `Dec (Γ ∋ x → Δ ∋ x)`, `Dec (Δ ∋ x → Γ ∋ x)`, `Dec ((Δ ∋ x) ⇔ (Γ ∋ x))`, `lookup`, etc. (look at the implementation and notes over at Choreo2)
- [ ] `Choreo` with `end`, `local`, `comm`
