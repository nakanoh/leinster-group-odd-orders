module

public import Leinster.Two

/-!
# An invariant of the cyclic action

Projecting the image of the kernel to the target cyclic quotient gives
an additive map fixed by multiplication by `r`. Since `r - 1` acts
surjectively, the projection is zero. The first coordinate of the image
is therefore an injective additive map on the kernel. It commutes with
all scalars and intertwines the two generator actions. Surjectivity on
the cyclic quotient forces the resulting exponent to be a unit. Together
with quotient rescaling this characterizes isomorphism for fixed kernel
and quotient orders.
-/

@[expose] public section

namespace OddOrder

theorem iso_unit_pow {m n r t : ℕ} [NeZero m] [NeZero n] [Valid m n r] [Valid m n t]
    (e : Elt m n r ≃* Elt m n t) : ∃ j : ℕ, j.Coprime n ∧ (r : ZMod m) = (t : ZMod m) ^ j := by
  let K : ZMod m → Elt m n r := fun x => ⟨x, 0⟩
  let z : Elt m n r := ⟨0, 1⟩
  have hk (x y : ZMod m) : e (K (x + y)) = e (K x) * e (K y) := by
    rw [← map_mul]
    congr 1
    change Elt.mk (x + y) 0 = Elt.mk (x + (r : ZMod m) ^ (0 : ZMod n).val * y) (0 + 0)
    simp
  have hz (x : ZMod m) : e z * e (K x) = e (K ((r : ZMod m) * x)) * e z := by
    rw [← map_mul, ← map_mul]
    congr 1
    change Elt.mk (0 + (r : ZMod m) ^ (1 : ZMod n).val * x) (1 + 0) =
      Elt.mk ((r : ZMod m) * x + (r : ZMod m) ^ (0 : ZMod n).val * 0) (0 + 1)
    simp only [ZMod.val_one_eq_one_mod, pow_eq_pow_of_modEq (Nat.mod_modEq 1 n)
      (Valid.periodic (m := m) (n := n) (r := r)), pow_one, zero_add, mul_zero, add_zero]
  have hzero (x : ZMod m) : (e (K x)).i = 0 := by
    obtain ⟨u, hu⟩ := Valid.unit (m := m) (n := n) (r := r)
    let y : ZMod m := ↑(u⁻¹) * x
    have hy : (r : ZMod m) * y = x + y := by
      have h : ((r : ZMod m) - 1) * y = x := by
        rw [← hu]
        exact u.mul_inv_cancel_left x
      rw [sub_mul, one_mul] at h
      exact sub_eq_iff_eq_add.mp h
    have h := congrArg Elt.i (hz y)
    rw [hy, hk] at h
    change (e z).i + (e (K y)).i = (e (K x)).i + (e (K y)).i + (e z).i at h
    rw [add_comm (e z).i, add_assoc] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  let f : ZMod m →+ ZMod m := AddMonoidHom.mk'
    (fun x => (e (K x)).x) (by
      intro x y
      rw [hk]
      change (e (K x)).x + (t : ZMod m) ^ (e (K x)).i.val * (e (K y)).x =
        (e (K x)).x + (e (K y)).x
      rw [hzero, ZMod.val_zero, pow_zero, one_mul])
  have hinj : Function.Injective f := by
    intro x y he
    have hh : e (K x) = e (K y) := by
      apply Elt.ext
      · exact he
      · rw [hzero, hzero]
    exact congrArg Elt.x (e.injective hh)
  have hscalar (x : ZMod m) : f x = x * f 1 := by
    simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one] using map_nsmul f x.val 1
  refine ⟨(e z).i.val, ?_, hinj ?_⟩
  · let Q : ZMod n → Elt m n r := fun i => ⟨0, i⟩
    let g : ZMod n →+ ZMod n := AddMonoidHom.mk'
      (fun i => (e (Q i)).i) (by
        intro i j
        have hQ : Q (i + j) = Q i * Q j := by
          apply Elt.ext
          · simp [Q]
          · rfl
        rw [hQ, map_mul, mul_i])
    obtain ⟨⟨x, i⟩, he⟩ := e.surjective ⟨0, 1⟩
    have he' : g i = 1 := by
      have hu : (⟨x, i⟩ : Elt m n r) = K x * Q i := by
        apply Elt.ext <;> simp [K, Q]
      rw [hu, map_mul] at he
      have hv := congrArg Elt.i he
      rw [mul_i, hzero, zero_add] at hv
      exact hv
    have hg : g i = i * g 1 := by
      simpa only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one] using map_nsmul g i.val 1
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact isUnit_iff_exists_inv'.mpr ⟨i, hg.symm.trans he'⟩
  have h := congrArg Elt.x (hz 1)
  change (e z).x + (t : ZMod m) ^ (e z).i.val * (e (K 1)).x =
    (e (K ((r : ZMod m) * 1))).x + (t : ZMod m) ^ (e (K ((r : ZMod m) * 1))).i.val * (e z).x at h
  rw [mul_one, hzero, ZMod.val_zero, pow_zero, one_mul, add_comm (e z).x] at h
  rw [hscalar ((t : ZMod m) ^ (e z).i.val)]
  exact (add_right_cancel h).symm

theorem iso_pow {m n r t : ℕ} [NeZero m] [NeZero n] [Valid m n r] [Valid m n t]
    (e : Elt m n r ≃* Elt m n t) : ∃ j : ℕ, (r : ZMod m) = (t : ZMod m) ^ j := by
  obtain ⟨j, _, hj⟩ := iso_unit_pow e
  exact ⟨j, hj⟩

theorem iso_iff {m n r t : ℕ} [NeZero m] [NeZero n] [Valid m n r] [Valid m n t] :
    Nonempty (Elt m n r ≃* Elt m n t) ↔
      ∃ j : ℕ, j.Coprime n ∧ r ≡ t ^ j [MOD m] := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨j, hj, he⟩ := iso_unit_pow e
    refine ⟨j, hj, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [Nat.cast_pow, he]
  · rintro ⟨j, hj, he⟩
    exact ⟨rescale j hj he⟩

end OddOrder
