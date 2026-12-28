module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace OddOrder

/-- Admissible index pairs in the two cyclic groups. -/
def pairs (m n r : ℕ) : Finset (ℕ × ℕ) :=
  (m.divisors ×ˢ n.divisors).filter (fun p => r ^ p.2 % p.1 = 1 % p.1)

/-- Number and order sum computed directly from all admissible pairs. -/
def stats (m n r : ℕ) : ℕ × ℕ :=
  ((pairs m n r).card, ∑ p ∈ pairs m n r, (m / p.1) * (n / p.2))

end OddOrder
