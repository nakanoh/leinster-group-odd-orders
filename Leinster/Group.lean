module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Cyclic-by-cyclic groups in coordinates

The periodicity equation gives a well-defined action on residue classes.
The difference from the identity is a unit, which is used in the proof
that a normal subgroup splits into its two coordinate intersections.
-/

@[expose] public section

namespace OddOrder

@[ext] structure Elt (m n r : ℕ) where
  x : ZMod m
  i : ZMod n

class Valid (m n r : ℕ) : Prop where
  periodic : (r : ZMod m) ^ n = 1
  unit : IsUnit ((r : ZMod m) - 1)

instance {m n r : ℕ} [NeZero m] [NeZero n] [Valid m n r] : Mul (Elt m n r) where
  mul a b := ⟨a.x + (r : ZMod m) ^ a.i.val * b.x, a.i + b.i⟩

variable {m n r : ℕ}

def coords (m n r : ℕ) : Elt m n r ≃ ZMod m × ZMod n where
  toFun g := (g.x, g.i)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [NeZero m] [NeZero n] : Fintype (Elt m n r) :=
  Fintype.ofEquiv _ (coords m n r).symm

theorem card_elt (m n r : ℕ) [NeZero m] [NeZero n] :
    Fintype.card (Elt m n r) = m * n := by
  rw [Fintype.card_congr (coords m n r), Fintype.card_prod, ZMod.card, ZMod.card]

theorem action_nat (m n r : ℕ) [v : Valid m n r] (a : ℕ) :
    (r : ZMod m) ^ (a : ZMod n).val = (r : ZMod m) ^ a := by
  rw [ZMod.val_natCast]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq a n) v.periodic

theorem action_one (m n r : ℕ) [Valid m n r] :
    (r : ZMod m) ^ (1 : ZMod n).val = r := by
  simpa using action_nat m n r 1

theorem action_add (m r : ℕ) [NeZero n] [Valid m n r] (a b : ZMod n) :
    (r : ZMod m) ^ (a + b).val = (r : ZMod m) ^ a.val * (r : ZMod m) ^ b.val := by
  rw [ZMod.val_add, ← pow_add, ← ZMod.val_natCast n, action_nat]

variable [NeZero m] [NeZero n] [Valid m n r]

instance : Group (Elt m n r) where
  one := ⟨0, 0⟩
  inv a := ⟨-((r : ZMod m) ^ (-a.i).val * a.x), -a.i⟩
  mul_assoc a b c := by
    apply Elt.ext
    · change a.x + (r : ZMod m) ^ a.i.val * b.x + (r : ZMod m) ^ (a.i + b.i).val * c.x =
        a.x + (r : ZMod m) ^ a.i.val * (b.x + (r : ZMod m) ^ b.i.val * c.x)
      rw [action_add, mul_add, mul_assoc, add_assoc]
    · exact add_assoc _ _ _
  one_mul a := by
    apply Elt.ext
    · change 0 + (r : ZMod m) ^ (0 : ZMod n).val * a.x = a.x
      simp
    · exact zero_add _
  mul_one a := by
    apply Elt.ext
    · change a.x + (r : ZMod m) ^ a.i.val * 0 = a.x
      simp
    · exact add_zero _
  inv_mul_cancel a := by
    apply Elt.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _

@[simp] theorem mul_x (a b : Elt m n r) :
    (a * b).x = a.x + (r : ZMod m) ^ a.i.val * b.x := rfl

@[simp] theorem mul_i (a b : Elt m n r) : (a * b).i = a.i + b.i := rfl

@[simp] theorem inv_x (a : Elt m n r) :
    a⁻¹.x = -((r : ZMod m) ^ (-a.i).val * a.x) := rfl

@[simp] theorem inv_i (a : Elt m n r) : a⁻¹.i = -a.i := rfl

@[simp] theorem one_x : (1 : Elt m n r).x = 0 := rfl

@[simp] theorem one_i : (1 : Elt m n r).i = 0 := rfl

end OddOrder
