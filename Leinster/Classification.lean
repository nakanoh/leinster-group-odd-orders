module

public import Leinster.Rect
public import Leinster.Arithmetic
public import Mathlib.Data.SetLike.Fintype

/-!
# The normal subgroup bijection

Conjugation by the quotient generator singles out the kernel component of
every element of a normal subgroup. We then classify both intersections
with the coordinate axes, using no coprimality between the two group orders.
-/

@[expose] public section

namespace OddOrder

variable {m n r : ℕ} [NeZero m] [NeZero n] [v : Valid m n r]

def firstAxis (N : Subgroup (Elt m n r)) : AddSubgroup (ZMod m) where
  carrier := {x | Elt.mk x 0 ∈ N}
  zero_mem' := N.one_mem
  add_mem' := by
    intro x y hx hy
    have h : (⟨x, 0⟩ : Elt m n r) * ⟨y, 0⟩ = ⟨x + y, 0⟩ := by
      apply Elt.ext <;> simp
    exact (congrArg (· ∈ N) h).mp (N.mul_mem hx hy)
  neg_mem' := by
    intro x hx
    have h : (⟨x, 0⟩ : Elt m n r)⁻¹ = ⟨-x, 0⟩ := by
      apply Elt.ext <;> simp
    exact (congrArg (· ∈ N) h).mp (N.inv_mem hx)

def secondAxis (N : Subgroup (Elt m n r)) : AddSubgroup (ZMod n) where
  carrier := {i | Elt.mk 0 i ∈ N}
  zero_mem' := N.one_mem
  add_mem' := by
    intro x y hx hy
    have h : (⟨0, x⟩ : Elt m n r) * ⟨0, y⟩ = ⟨0, x + y⟩ := by
      apply Elt.ext <;> simp
    exact (congrArg (· ∈ N) h).mp (N.mul_mem hx hy)
  neg_mem' := by
    intro x hx
    have h : (⟨0, x⟩ : Elt m n r)⁻¹ = ⟨0, -x⟩ := by
      apply Elt.ext <;> simp
    exact (congrArg (· ∈ N) h).mp (N.inv_mem hx)

/-- Factor out the commutator as a pure kernel element. -/
theorem split_first {N : Subgroup (Elt m n r)} (hn : N.Normal)
    (g : Elt m n r) (hg : g ∈ N) : g.x ∈ firstAxis N := by
  let z : Elt m n r := ⟨0, 1⟩
  let c : Elt m n r := ⟨((r : ZMod m) - 1) * g.x, 0⟩
  have hc : c * g = z * g * z⁻¹ := by
    apply mul_right_cancel (b := z)
    rw [inv_mul_cancel_right]
    apply Elt.ext
    · simp [z, c, action_one m n r, sub_mul]
    · simp [z, c, add_comm]
  have hm : ((r : ZMod m) - 1) * g.x ∈ firstAxis N :=
    (N.mul_mem_cancel_right hg).mp (hc.symm ▸ hn.conj_mem g hg z)
  obtain ⟨u, hu⟩ := v.unit
  rw [← hu] at hm
  exact (u.inv_mul_cancel_left g.x) ▸ scale_mem _ (↑(u⁻¹)) hm

theorem split_mem {N : Subgroup (Elt m n r)} (hn : N.Normal) (g : Elt m n r) :
    g ∈ N ↔ g.x ∈ firstAxis N ∧ g.i ∈ secondAxis N := by
  have h : (⟨g.x, 0⟩ : Elt m n r) * ⟨0, g.i⟩ = g := by
    apply Elt.ext <;> simp
  constructor
  · intro hg
    have hx := split_first hn g hg
    exact ⟨hx, (N.mul_mem_cancel_left (show Elt.mk g.x 0 ∈ N from hx)).mp (h.symm ▸ hg)⟩
  · rintro ⟨hx, hi⟩
    rw [← h]
    exact N.mul_mem hx hi

omit v in
theorem pairs_mem (p : ℕ × ℕ) :
    p ∈ pairs m n r ↔ p.1 ∣ m ∧ p.2 ∣ n ∧ r ^ p.2 % p.1 = 1 % p.1 := by
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
    NeZero.ne m, NeZero.ne n, ne_eq, not_false_eq_true, and_true, and_assoc]

def fromPair (p : ↥(pairs m n r)) : {H : Subgroup (Elt m n r) // H.Normal} :=
  let h := (pairs_mem p.val).mp p.property
  ⟨rect m n r p.val.1 p.val.2, rect_normal h.1 h.2.1 h.2.2⟩

theorem bijective_fromPair :
    Function.Bijective (fromPair (m := m) (n := n) (r := r)) := by
  constructor
  · intro p q he
    have hp := (pairs_mem p.val).mp p.property
    have hq := (pairs_mem q.val).mp q.property
    have h := rect_inj hp.1 hp.2.1 hq.1 hq.2.1 (r := r) (congrArg Subtype.val he)
    exact Subtype.ext (Prod.ext h.1 h.2)
  · rintro ⟨N, hn⟩
    obtain ⟨d, hd, he⟩ := multiples_exists (firstAxis N)
    obtain ⟨s, hs, hf⟩ := multiples_exists (secondAxis N)
    have hN : N = rect m n r d s := by
      ext g
      rw [split_mem hn, he, hf]
      rfl
    have h := rect_demand hd (s := s) (r := r) (n := n) (hN ▸ hn)
    exact ⟨⟨(d,s), (pairs_mem _).mpr ⟨hd, hs, h⟩⟩, Subtype.ext hN.symm⟩

noncomputable def normalEquiv :
    ↥(pairs m n r) ≃ {H : Subgroup (Elt m n r) // H.Normal} :=
  Equiv.ofBijective fromPair bijective_fromPair

open scoped Classical in
theorem normal_stats :
    (Fintype.card {H : Subgroup (Elt m n r) // H.Normal},
      ∑ H : {H : Subgroup (Elt m n r) // H.Normal}, Nat.card H) = stats m n r := by
  let e := normalEquiv (m := m) (n := n) (r := r)
  apply Prod.ext
  · exact (Fintype.card_congr e).symm.trans (Fintype.card_coe _)
  · change (∑ H : {H : Subgroup (Elt m n r) // H.Normal}, Nat.card H) =
      ∑ p ∈ pairs m n r, (m / p.1) * (n / p.2)
    rw [← Finset.sum_coe_sort (pairs m n r)]
    symm
    apply Fintype.sum_equiv e
    intro p
    have hp := (pairs_mem p.val).mp p.property
    exact (rect_card (r := r) hp.1 hp.2.1).symm

end OddOrder
