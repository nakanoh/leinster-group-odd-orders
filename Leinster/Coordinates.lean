module

public import Leinster.Data

/-!
# Prime coordinates of the designated representatives

Each triple consists of a prime, the residue of the scalar, and its exact
multiplicative order. These auxiliary checks are independent of the use
of the common period when tallying the normal subgroups.
-/

@[expose] public section
namespace OddOrder

/-- The factors are distinct odd primes whose product is the kernel order.
Each residue acts with the indicated nontrivial period on that factor. -/
def coordinates (m n r : ℕ) (cs : List (ℕ × ℕ × ℕ)) : Prop :=
  (cs.map Prod.fst).prod = m ∧
  cs.Pairwise (fun a b => a.1 < b.1) ∧
  ∀ c ∈ cs, c.1.Prime ∧ 2 < c.1 ∧ r % c.1 = c.2.1 ∧
    1 < c.2.2 ∧ c.2.2 ∣ n ∧ orderOf (c.2.1 : ZMod c.1) = c.2.2

private theorem coordinates_of_checks {m n r : ℕ} {cs : List (ℕ × ℕ × ℕ)}
    (hp : ∀ c ∈ cs, Nat.Prime c.1)
    (checks : (cs.map Prod.fst).prod = m ∧
      cs.Pairwise (fun a b => a.1 < b.1) ∧
      ∀ c ∈ cs, 2 < c.1 ∧ r % c.1 = c.2.1 ∧ 1 < c.2.2 ∧ c.2.2 ∣ n ∧
        c.2.1 ^ c.2.2 % c.1 = 1 % c.1 ∧
        ∀ i ∈ List.range c.2.2, 0 < i → c.2.1 ^ i % c.1 ≠ 1 % c.1) :
    coordinates m n r cs := by
  refine ⟨checks.1, checks.2.1, ?_⟩
  intro c hc
  obtain ⟨hodd, hr, ht, hd, he, hmin⟩ := checks.2.2 c hc
  refine ⟨hp c hc, hodd, hr, ht, hd, (orderOf_eq_iff (Nat.zero_lt_of_lt ht)).mpr ⟨?_, ?_⟩⟩
  · simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr he
  · intro i hi hi' hi1
    apply hmin i (List.mem_range.mpr hi) hi'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_one, hi1]

theorem coordinates_653 :
    coordinates 1729 22491 653
      [(7, 2, 3), (13, 3, 3), (19, 7, 3)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_26388 :
    coordinates 384493 43875 26388
      [(31, 7, 15), (79, 2, 39), (157, 12, 3)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_5609 :
    coordinates 19607 1044435 5609
      [(7, 2, 3), (2801, 7, 5)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_4719 :
    coordinates 4867 19699875 4719
      [(31, 7, 15), (157, 9, 39)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_16984 :
    coordinates 19607 7311045 16984
      [(7, 2, 3), (2801, 178, 35)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_15994 :
    coordinates 16531 26579475 15994
      [(61, 12, 15), (271, 5, 27)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_1674337 :
    coordinates 2529731 3211845 1674337
      [(61, 9, 5), (113, 16, 7), (367, 83, 3)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_159 :
    coordinates 247 80700821019 159
      [(13, 3, 3), (19, 7, 3)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

theorem coordinates_155483478 :
    coordinates 193478347 1942875 155483478
      [(31, 2, 5), (79, 23, 3), (199, 2, 99), (397, 16, 11)] :=
  coordinates_of_checks (by norm_num [List.forall_mem_cons]) (by decide +kernel)

end OddOrder
