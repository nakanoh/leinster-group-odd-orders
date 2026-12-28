module

public import Leinster.Group

/-!
# The five two-prime actions

Chinese remaindering turns the action on a cyclic kernel of order `p * q`
into the two given scalar actions. The two-prime data use a different
generator of the cyclic quotient in three rows. Rescaling that quotient
gives an explicit isomorphism in each case.
-/

@[expose] public section

namespace OddOrder

theorem action_pair {p q r a b : ℕ} (hc : p.Coprime q)
    (h : r % p = a ∧ r % q = b) (x : ZMod (p * q)) (i : ℕ) :
    ZMod.chineseRemainder hc ((r : ZMod (p * q)) ^ i * x) =
      ((a : ZMod p) ^ i * (ZMod.chineseRemainder hc x).1,
        (b : ZMod q) ^ i * (ZMod.chineseRemainder hc x).2) := by
  have he : ZMod.chineseRemainder hc (r : ZMod (p * q)) = ((a : ZMod p), (b : ZMod q)) := by
    rw [map_natCast]
    apply Prod.ext
    · exact (ZMod.natCast_eq_natCast_iff r a p).mpr
        (h.1 ▸ (Nat.mod_modEq r p).symm : r ≡ a [MOD p])
    · exact (ZMod.natCast_eq_natCast_iff r b q).mpr
        (h.2 ▸ (Nat.mod_modEq r q).symm : r ≡ b [MOD q])
  rw [map_mul, map_pow, he]
  rfl

private theorem action_order {r p t : ℕ} (ht : 0 < t)
    (h : r ^ t % p = 1 % p)
    (hn : ∀ i ∈ List.range t, 0 < i → r ^ i % p ≠ 1 % p) :
    orderOf (r : ZMod p) = t := by
  apply (orderOf_eq_iff ht).mpr
  constructor
  · simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  · intro i hi hi' he
    apply hn i (List.mem_range.mpr hi) hi'
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.cast_pow, Nat.cast_one, he]

/-- The first coordinate stays fixed and the second is multiplied by `j`. -/
def rescale {m n r t : ℕ} [NeZero m] [NeZero n] [Valid m n r] [Valid m n t]
    (j : ℕ) (hj : j.Coprime n) (h : r ≡ t ^ j [MOD m]) :
    Elt m n r ≃* Elt m n t where
  toFun g := ⟨g.x, (j : ZMod n) * g.i⟩
  invFun g := ⟨g.x, ↑((ZMod.unitOfCoprime j hj)⁻¹) * g.i⟩
  left_inv g := by
    apply Elt.ext
    · rfl
    · exact (ZMod.unitOfCoprime j hj).inv_mul_cancel_left g.i
  right_inv g := by
    apply Elt.ext
    · rfl
    · exact (ZMod.unitOfCoprime j hj).mul_inv_cancel_left g.i
  map_mul' g f := by
    have he : (r : ZMod m) ^ g.i.val = (t : ZMod m) ^ ((j : ZMod n) * g.i).val := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h, Nat.cast_pow, ← pow_mul,
        ← action_nat m n t (j * g.i.val), Nat.cast_mul, ZMod.natCast_zmod_val]
    apply Elt.ext
    · exact congrArg (fun z => g.x + z * f.x) he
    · exact mul_add _ _ _

theorem crt8003 : 8003 % 7 = 2 ∧ 8003 % 2801 = 2401 := by decide

theorem orders8003 :
    orderOf (2 : ZMod 7) = 3 ∧ orderOf (2401 : ZMod 2801) = 5 :=
  ⟨action_order (r := 2) (by decide) (by decide) (by decide +kernel),
    action_order (r := 2401) (by decide) (by decide) (by decide +kernel)⟩

def two8003 (_v : Valid 19607 1044435 5609) (_w : Valid 19607 1044435 8003) :
    Elt 19607 1044435 8003 ≃* Elt 19607 1044435 5609 :=
  rescale 4 (by decide) (by decide +kernel)

theorem crt939 : 939 % 31 = 9 ∧ 939 % 157 = 154 := by decide

theorem orders939 :
    orderOf (9 : ZMod 31) = 15 ∧ orderOf (154 : ZMod 157) = 39 :=
  ⟨action_order (r := 9) (by decide) (by decide) (by decide +kernel),
    action_order (r := 154) (by decide) (by decide) (by decide +kernel)⟩

def two939 (_v : Valid 4867 19699875 4719) (_w : Valid 4867 19699875 939) :
    Elt 4867 19699875 939 ≃* Elt 4867 19699875 4719 :=
  rescale 59 (by decide) (by decide +kernel)

theorem crt16984 : 16984 % 7 = 2 ∧ 16984 % 2801 = 178 := by decide

theorem orders16984 :
    orderOf (2 : ZMod 7) = 3 ∧ orderOf (178 : ZMod 2801) = 35 :=
  ⟨action_order (r := 2) (by decide) (by decide) (by decide +kernel),
    action_order (r := 178) (by decide) (by decide) (by decide +kernel)⟩

theorem crt7702 : 7702 % 61 = 16 ∧ 7702 % 271 = 114 := by decide

theorem orders7702 :
    orderOf (16 : ZMod 61) = 15 ∧ orderOf (114 : ZMod 271) = 27 :=
  ⟨action_order (r := 16) (by decide) (by decide) (by decide +kernel),
    action_order (r := 114) (by decide) (by decide) (by decide +kernel)⟩

def two7702 (_v : Valid 16531 26579475 15994) (_w : Valid 16531 26579475 7702) :
    Elt 16531 26579475 7702 ≃* Elt 16531 26579475 15994 :=
  rescale 8 (by decide) (by decide +kernel)

theorem crt159 : 159 % 13 = 3 ∧ 159 % 19 = 7 := by decide

theorem orders159 :
    orderOf (3 : ZMod 13) = 3 ∧ orderOf (7 : ZMod 19) = 3 :=
  ⟨action_order (r := 3) (by decide) (by decide) (by decide +kernel),
    action_order (r := 7) (by decide) (by decide) (by decide +kernel)⟩

end OddOrder
