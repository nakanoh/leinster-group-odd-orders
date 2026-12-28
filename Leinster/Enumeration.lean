module

public import Leinster.Arithmetic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

namespace OddOrder

/-- A complete divisor table in an order suitable for kernel evaluation. -/
structure DivisorTable (n : ℕ) where
  entries : List ℕ
  positive : 0 < n
  distinct : entries.Nodup
  mem : ∀ x, x ∈ entries ↔ x ∣ n

namespace DivisorTable

/-- The divisors of the power of a prime, including both endpoints. -/
def primePower (p k : ℕ) (hp : p.Prime) : DivisorTable (p ^ k) where
  entries := (List.range (k + 1)).map (p ^ ·)
  positive := pow_pos hp.pos k
  distinct := List.nodup_range.map (Nat.pow_right_injective hp.two_le)
  mem x := by
    rw [List.mem_map, Nat.dvd_prime_pow hp]
    simp only [List.mem_range, Nat.lt_succ_iff, eq_comm (a := x)]

private theorem first_dvd {a b c d m n : ℕ} (hc : m.Coprime n)
    (ha : a ∣ m) (hd : d ∣ n) (h : a * b = c * d) : a ∣ c := by
  apply (hc.of_dvd ha hd).dvd_of_dvd_mul_right
  rw [← h]
  exact Nat.dvd_mul_right a b

/-- Multiplication is injective on the two divisor lists when their moduli are coprime. -/
def combine {m n : ℕ} (a : DivisorTable m) (b : DivisorTable n)
    (hc : m.Coprime n) : DivisorTable (m * n) where
  entries := (a.entries ×ˢ b.entries).map (fun z => z.1 * z.2)
  positive := Nat.mul_pos a.positive b.positive
  distinct := by
    apply (a.distinct.product b.distinct).map_on
    rintro ⟨u, v⟩ h ⟨x, y⟩ h' he
    rw [List.mem_product, a.mem, b.mem] at h h'
    change u * v = x * y at he
    have eu := Nat.dvd_antisymm (first_dvd hc h.1 h'.2 he) (first_dvd hc h'.1 h.2 he.symm)
    subst x
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos h.1 a.positive) he)
  mem x := by
    rw [List.mem_map, Nat.dvd_mul]
    simp only [Prod.exists, List.mem_product, a.mem, b.mem, and_assoc]

end DivisorTable

/-- Any common period may be used to keep exponents small. -/
theorem reduce_period {r t d : ℕ} (h : r ^ t ≡ 1 [MOD d]) (s : ℕ) :
    r ^ s % d = r ^ (s % t) % d := by
  have he := (h.pow (s / t)).mul_left (r ^ (s % t))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at he
  exact he

theorem period_in_zmod {m r t n : ℕ} (h : r ^ t ≡ 1 [MOD m]) (hd : t ∣ n) :
    (r : ZMod m) ^ n = 1 := by
  have he := reduce_period h n
  rw [Nat.mod_eq_zero_of_dvd hd, pow_zero] at he
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

/-- The order test uses the exponent modulo a certified period. -/
def accepted (r t : ℕ) (p : ℕ × ℕ) : Bool :=
  r ^ (p.2 % t) % p.1 == 1 % p.1

def tally {m n : ℕ} (a : DivisorTable m) (b : DivisorTable n)
    (r t : ℕ) : ℕ × ℕ :=
  let l := (a.entries ×ˢ b.entries).filter (accepted r t)
  (l.length, (l.map (fun p => (m / p.1) * (n / p.2))).sum)

/-- Completeness, absence of repetitions and preservation of weights justify the tally. -/
theorem stats_eq_tally {m n r t : ℕ} (a : DivisorTable m) (b : DivisorTable n)
    (h : r ^ t ≡ 1 [MOD m]) :
    stats m n r = tally a b r t := by
  have he : pairs m n r = ((a.entries ×ˢ b.entries).filter (accepted r t)).toFinset := by
    ext ⟨d,s⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, a.positive.ne',
      b.positive.ne', ne_eq, not_false_eq_true, and_true, List.mem_toFinset,
      List.mem_filter, List.mem_product, a.mem, b.mem, accepted, beq_iff_eq]
    by_cases hd : d ∣ m
    · rw [reduce_period (h.of_dvd hd) s]
    · simp [hd]
  have nd := (a.distinct.product b.distinct).filter (accepted r t)
  unfold stats tally
  rw [he, List.toFinset_card_of_nodup nd, List.sum_toFinset _ nd]

end OddOrder
