module

public import Leinster.TwoStats
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The two-prime expansion

For a fixed divisor of the kernel order, division by the second index
reindexes the admissible terms by all divisors of the quotient order
divided by the action period. For two distinct primes this gives four
terms, including one for the least common multiple of the two periods.
-/

@[expose] public section
namespace OddOrder

/-- Sum of all positive divisors. -/
def divisorSum (n : ℕ) : ℕ := ∑ i ∈ n.divisors, i

/-- The four contributions, in the order of the indices 1, p, q and pq. -/
def twoSum (p q n t u : ℕ) : ℕ :=
  p * q * divisorSum n + q * divisorSum (n / t) +
    p * divisorSum (n / u) + divisorSum (n / (t.lcm u))

private def contribution (m n r d : ℕ) : ℕ :=
  ∑ s ∈ n.divisors, if r ^ s % d = 1 % d then (m / d) * (n / s) else 0

private theorem contribution_eq {m n r d t : ℕ} (hn : n ≠ 0) (ht : t ∣ n)
    (h : ∀ s : ℕ, r ^ s % d = 1 % d ↔ t ∣ s) :
    contribution m n r d = (m / d) * divisorSum (n / t) := by
  unfold contribution divisorSum
  rw [Finset.mul_sum, ← Nat.divisors_filter_dvd_of_dvd hn (Nat.div_dvd_of_dvd ht),
    Finset.sum_filter, ← Nat.sum_div_divisors n (fun x => if x ∣ n / t then m / d * x else 0)]
  apply Finset.sum_congr rfl
  intro s hs
  have hd := (Nat.mem_divisors.mp hs).1
  have he : n / s ∣ n / t ↔ t ∣ s := by
    rw [Nat.dvd_div_iff_mul_dvd ht, Nat.mul_comm t, ← Nat.dvd_div_iff_mul_dvd
      (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hn]
  simp only [he, h]

private theorem two_divisors {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (p * q).divisors = {1, p, q, p*q} := by
  ext x
  rw [Nat.mem_divisors, Nat.dvd_mul, and_iff_left (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)]
  simp only [Nat.dvd_prime hp, Nat.dvd_prime hq, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp
  · rintro (h|h|h|h) <;> subst x
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, rfl⟩
    · exact ⟨p, 1, Or.inr rfl, Or.inl rfl, mul_one p⟩
    · exact ⟨1, q, Or.inl rfl, Or.inr rfl, one_mul q⟩
    · exact ⟨p, q, Or.inr rfl, Or.inr rfl, rfl⟩

/-- The weighted sum computed by the index pairs has the four-term expansion. -/
theorem stats_two_formula {p q n r t u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hn : n ≠ 0)
    (ht : t ∣ n) (hu : u ∣ n)
    (ha : ∀ s : ℕ, r ^ s % p = 1 % p ↔ t ∣ s)
    (hb : ∀ s : ℕ, r ^ s % q = 1 % q ↔ u ∣ s) :
    (stats (p*q) n r).2 = twoSum p q n t u := by
  have hc : ∀ s : ℕ, r ^ s % (p*q) = 1 % (p*q) ↔ t.lcm u ∣ s := by
    intro s
    rw [Nat.lcm_dvd_iff, ← ha, ← hb]
    exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hne)).symm
  have h1 : ∀ s : ℕ, r ^ s % 1 = 1 % 1 ↔ 1 ∣ s := by simp [Nat.mod_one]
  have psmall : p < p*q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have qsmall : q < p*q := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have h0 : (1 : ℕ) ∉ ({p, q, p*q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, hp.one_lt.ne, hq.one_lt.ne,
      (hp.one_lt.trans psmall).ne, or_self, not_false_eq_true]
  have hP : p ∉ ({q, p*q} : Finset ℕ) := by simp [hne, psmall.ne]
  have hQ : q ∉ ({p*q} : Finset ℕ) := by simp [qsmall.ne]
  have he : (stats (p*q) n r).2 = ∑ d ∈ (p*q).divisors, contribution (p*q) n r d := by
    unfold stats pairs
    rw [Finset.sum_filter, Finset.sum_product]
    rfl
  rw [he, two_divisors hp hq, Finset.sum_insert h0, Finset.sum_insert hP, Finset.sum_insert hQ,
    Finset.sum_singleton, contribution_eq hn (one_dvd n) h1, contribution_eq hn ht ha,
    contribution_eq hn hu hb, contribution_eq hn (Nat.lcm_dvd ht hu) hc,
    Nat.div_one, Nat.div_one, Nat.mul_div_cancel_left q hp.pos,
    Nat.mul_div_cancel p hq.pos, Nat.div_self (Nat.mul_pos hp.pos hq.pos), one_mul]
  simp only [twoSum, add_assoc]

private theorem exact_period {r p : ℕ} (t : ℕ) (ht : 0 < t) (h : r ^ t ≡ 1 [MOD p])
    (hmin : ∀ j ∈ List.range t, r ^ j % p = 1 % p → j = 0) :
    ∀ s : ℕ, r ^ s % p = 1 % p ↔ t ∣ s := by
  intro s
  rw [reduce_period h, Nat.dvd_iff_mod_eq_zero]
  exact ⟨hmin _ (List.mem_range.mpr (Nat.mod_lt s ht)), fun hs => by rw [hs, pow_zero]⟩

-- All five secondary certificates, with exact periods proved by residue checks.

theorem twoSum_8003 : twoSum 7 2801 1044435 3 5 = 40956474090 := by
  rw [← stats_two_formula (r := 8003) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (exact_period 3 (by decide) (by decide +kernel) (by decide +kernel))
    (exact_period 5 (by decide) (by decide +kernel) (by decide +kernel))]
  exact congrArg Prod.snd stats_8003

theorem twoSum_939 : twoSum 31 157 19699875 15 39 = 191758583250 := by
  rw [← stats_two_formula (r := 939) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (exact_period 15 (by decide) (by decide +kernel) (by decide +kernel))
    (exact_period 39 (by decide) (by decide +kernel) (by decide +kernel))]
  exact congrArg Prod.snd stats_939

theorem twoSum_16984 : twoSum 7 2801 7311045 3 35 = 286695318630 := by
  rw [← stats_two_formula (r := 16984) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (exact_period 3 (by decide) (by decide +kernel) (by decide +kernel))
    (exact_period 35 (by decide) (by decide +kernel) (by decide +kernel))]
  exact congrArg Prod.snd stats_16984

theorem twoSum_7702 : twoSum 61 271 26579475 15 27 = 878770602450 := by
  rw [← stats_two_formula (r := 7702) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (exact_period 15 (by decide) (by decide +kernel) (by decide +kernel))
    (exact_period 27 (by decide) (by decide +kernel) (by decide +kernel))]
  exact congrArg Prod.snd stats_7702

theorem twoSum_159 : twoSum 13 19 80700821019 3 3 = 39866205583386 := by
  rw [← stats_two_formula (r := 159) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by decide)
    (exact_period 3 (by decide) (by decide +kernel) (by decide +kernel))
    (exact_period 3 (by decide) (by decide +kernel) (by decide +kernel))]
  exact congrArg Prod.snd stats_159

end OddOrder
