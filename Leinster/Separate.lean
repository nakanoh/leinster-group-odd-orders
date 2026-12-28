module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Separation by residues

We reduce each list modulo a divisor p of the kernel order. The reduced
scalars have common period L. A small exhaustive check forces the
exponent relating any two such residues to be one modulo L. Raising
representatives to k then removes the remaining ambiguity and leaves
distinct residues modulo the full kernel order. The last row uses
p = 79 * 199 and two reduced scalars.
-/

@[expose] public section

namespace OddOrder

private theorem separate {m : ℕ} {rs : List ℕ} (p : ℕ) (residues : List ℕ) (L k : ℕ)
    (hd : p ∣ m) (hl : 0 < L)
    (ha : ∀ x ∈ rs, x % p ∈ residues)
    (hp : ∀ a ∈ residues, a ^ L % p = 1 % p)
    (hu : ∀ a ∈ residues, ∀ i ∈ List.range L, a ^ i % p ∈ residues → i = 1 % L)
    (hk : ∀ x ∈ rs, x ^ (k * L) % m = 1 % m)
    (hn : rs.Nodup) (hs : (rs.map (fun x => x ^ k % m)).Nodup)
    {r t : ℕ} (hr : r ∈ rs) (ht : t ∈ rs)
    (j : ℕ) (h : (r : ZMod m) = (t : ZMod m) ^ j) : r = t := by
  have hred := congrArg (ZMod.castHom hd (ZMod p)) h
  rw [map_natCast, map_pow, map_natCast,
    ← (ZMod.natCast_eq_natCast_iff (t % p) t p).mpr (Nat.mod_modEq t p)] at hred
  have hL : ((t % p : ℕ) : ZMod p) ^ L = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff ((t % p) ^ L) 1 p).mpr (hp _ (ha _ ht))
  have hj : j ≡ 1 [MOD L] := by
    apply hu _ (ha _ ht) (j % L) (List.mem_range.mpr (Nat.mod_lt _ hl))
    have he : (t % p) ^ (j % L) % p = r % p := by
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      rw [Nat.cast_pow, pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hL, ← hred]
    rw [he]
    exact ha _ hr
  have htL : ((t : ZMod m) ^ k) ^ L = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one, pow_mul] using
      (ZMod.natCast_eq_natCast_iff (t ^ (k * L)) 1 m).mpr (hk _ ht)
  apply (List.nodup_map_iff_inj_on hn).mp hs _ hr _ ht
  apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
  rw [Nat.cast_pow, Nat.cast_pow, h, ← pow_mul, Nat.mul_comm j k, pow_mul,
    pow_eq_pow_of_modEq hj htL, pow_one]

theorem separate1 {r t : ℕ}
    (hr : r ∈ ([653, 562, 919, 828] : List ℕ))
    (ht : t ∈ ([653, 562, 919, 828] : List ℕ))
    (j : ℕ) (h : (r : ZMod 1729) = (t : ZMod 1729) ^ j) : r = t := by
  exact separate 7 [2] 3 1 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr ht j h

theorem separate2 {r t : ℕ}
    (hr : r ∈ ([26388, 332513, 298940, 220572] : List ℕ))
    (ht : t ∈ ([26388, 332513, 298940, 220572] : List ℕ))
    (j : ℕ) (h : (r : ZMod 384493) = (t : ZMod 384493) ^ j) : r = t := by
  exact separate 31 [7] 15 13 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr ht j h

theorem separate4 {r t : ℕ}
    (hr : r ∈ ([4719, 4006] : List ℕ))
    (ht : t ∈ ([4719, 4006] : List ℕ))
    (j : ℕ) (h : (r : ZMod 4867) = (t : ZMod 4867) ^ j) : r = t := by
  exact separate 31 [7] 15 13 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr ht j h

theorem separate6 {r t : ℕ}
    (hr : r ∈ ([15994, 15201] : List ℕ))
    (ht : t ∈ ([15994, 15201] : List ℕ))
    (j : ℕ) (h : (r : ZMod 16531) = (t : ZMod 16531) ^ j) : r = t := by
  exact separate 61 [12] 15 9 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr ht j h

theorem separate8 {r t : ℕ}
    (hr : r ∈ ([159, 68] : List ℕ))
    (ht : t ∈ ([159, 68] : List ℕ))
    (j : ℕ) (h : (r : ZMod 247) = (t : ZMod 247) ^ j) : r = t := by
  exact separate 13 [3] 3 1 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr ht j h

theorem separate9 {r t : ℕ}
    (hr : r ∈ ([155483478, 49240960, 90665795, 173028114, 136476789, 132090630, 61912086,
      99925464, 127704471, 185211889, 34924106, 122159935, 163584770, 52468742,
      15917417, 11531258, 134831061, 172844439, 7145099, 64652517] : List ℕ))
    (ht : t ∈ ([155483478, 49240960, 90665795, 173028114, 136476789, 132090630, 61912086,
      99925464, 127704471, 185211889, 34924106, 122159935, 163584770, 52468742,
      15917417, 11531258, 134831061, 172844439, 7145099, 64652517] : List ℕ))
    (j : ℕ) (h : (r : ZMod 193478347) = (t : ZMod 193478347) ^ j) : r = t := by
  exact separate 15721 [2788, 7765] 99 5 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hr ht j h

end OddOrder
