module

public import Leinster.Group
public import Leinster.Cyclic

/-!
# Rectangular subgroups

The action preserves each additive subgroup of the first coordinate.
To prove normality we reduce that coordinate modulo the prescribed index.
In the smaller ring, every element of the second coordinate subgroup acts
by the identity.
-/

@[expose] public section

namespace OddOrder

theorem scale_mem {m : ℕ} [NeZero m] (K : AddSubgroup (ZMod m))
    (a : ZMod m) {x : ZMod m} (hx : x ∈ K) : a * x ∈ K := by
  simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val] using K.nsmul_mem hx a.val

theorem multiples_zero {m d : ℕ} [NeZero m] (hd : d ∣ m) (x : ZMod m) :
    x ∈ multiples m d ↔ ZMod.castHom hd (ZMod d) x = 0 := by
  rw [multiples_val hd, ZMod.castHom_apply, ← ZMod.natCast_val,
    ZMod.natCast_eq_zero_iff]

/-- A subgroup with prescribed additive coordinate subgroups. -/
def rect (m n r d s : ℕ) [NeZero m] [NeZero n] [Valid m n r] :
    Subgroup (Elt m n r) where
  carrier := {g | g.x ∈ multiples m d ∧ g.i ∈ multiples n s}
  one_mem' := ⟨(multiples m d).zero_mem, (multiples n s).zero_mem⟩
  mul_mem' := by
    intro a b ha hb
    exact ⟨(multiples m d).add_mem ha.1
      (scale_mem _ ((r : ZMod m) ^ a.i.val) hb.1),
      (multiples n s).add_mem ha.2 hb.2⟩
  inv_mem' := by
    intro a ha
    exact ⟨(multiples m d).neg_mem (scale_mem _ ((r : ZMod m) ^ (-a.i).val) ha.1),
      (multiples n s).neg_mem ha.2⟩

variable {m n r d s : ℕ} [NeZero m] [NeZero n] [Valid m n r]

theorem rect_normal (hd : d ∣ m) (hs : s ∣ n) (h : r ^ s % d = 1 % d) :
    (rect m n r d s).Normal := by
  constructor
  intro a ha g
  let u := g * a * g⁻¹
  have hu : u * g = g * a := inv_mul_cancel_right _ _
  have hi : u.i = a.i := by
    apply add_right_cancel (b := g.i)
    exact (show u.i + g.i = g.i + a.i from congrArg Elt.i hu).trans (add_comm _ _)
  refine ⟨?_, hi.symm ▸ ha.2⟩
  have hp : (r : ZMod d) ^ a.i.val = 1 := by
    have hs' : (r : ZMod d) ^ s = 1 := by
      simpa only [Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    obtain ⟨k, hk⟩ := (multiples_val hs a.i).mp ha.2
    rw [hk, pow_mul, hs', one_pow]
  have hx : u.x + (r : ZMod m) ^ u.i.val * g.x =
      g.x + (r : ZMod m) ^ g.i.val * a.x := congrArg Elt.x hu
  rw [hi] at hx
  have hred := congrArg (ZMod.castHom hd (ZMod d)) hx
  rw [map_add, map_add, map_mul, map_mul, map_pow, map_natCast, hp,
    one_mul, (multiples_zero hd a.x).mp ha.1, mul_zero, add_zero] at hred
  exact (multiples_zero hd u.x).mpr (add_right_cancel (hred.trans (zero_add _).symm))

theorem rect_card (hd : d ∣ m) (hs : s ∣ n) :
    Nat.card (rect m n r d s) = (m / d) * (n / s) := by
  let e : rect m n r d s ≃ multiples m d × multiples n s :=
    { toFun := fun g => (⟨g.val.x, g.property.1⟩, ⟨g.val.i, g.property.2⟩)
      invFun := fun p => ⟨⟨p.1.val, p.2.val⟩, p.1.property, p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, multiples_card hd, multiples_card hs]

theorem rect_inj {d' s' : ℕ} (hd : d ∣ m) (hs : s ∣ n) (hd' : d' ∣ m) (hs' : s' ∣ n)
    (h : rect m n r d s = rect m n r d' s') : d = d' ∧ s = s' := by
  have coincide (a : Elt m n r) :
      (a.x ∈ multiples m d ∧ a.i ∈ multiples n s) ↔
        (a.x ∈ multiples m d' ∧ a.i ∈ multiples n s') :=
    show a ∈ rect m n r d s ↔ a ∈ rect m n r d' s' by rw [h]
  refine ⟨multiples_inj hd hd' ?_, multiples_inj hs hs' ?_⟩
  · ext x
    simpa only [AddSubgroup.zero_mem, and_true] using coincide ⟨x, 0⟩
  · ext i
    simpa only [AddSubgroup.zero_mem, true_and] using coincide ⟨0, i⟩

theorem rect_demand (hd : d ∣ m) (h : (rect m n r d s).Normal) :
    r ^ s % d = 1 % d := by
  let g : Elt m n r := ⟨1, 0⟩
  let a : Elt m n r := ⟨0, s⟩
  have ha : a ∈ rect m n r d s :=
    ⟨(multiples m d).zero_mem, AddSubgroup.mem_zmultiples _⟩
  let u := g * a * g⁻¹
  have hu : u * g = g * a := inv_mul_cancel_right _ _
  have hi : u.i = (s : ZMod n) := by
    apply add_right_cancel (b := g.i)
    exact (show u.i + g.i = g.i + ↑s from congrArg Elt.i hu).trans (add_comm _ _)
  have hx : u.x + (r : ZMod m) ^ u.i.val * 1 =
      1 + (r : ZMod m) ^ g.i.val * 0 := congrArg Elt.x hu
  rw [hi, action_nat, mul_one, mul_zero, add_zero] at hx
  have hred := congrArg (ZMod.castHom hd (ZMod d)) hx
  have hu0 := (multiples_zero hd u.x).mp (h.conj_mem _ ha g).1
  rw [map_add, hu0, zero_add, map_one, map_pow, map_natCast] at hred
  apply (ZMod.natCast_eq_natCast_iff' _ _ d).mp
  rw [Nat.cast_pow, Nat.cast_one]
  exact hred

end OddOrder
