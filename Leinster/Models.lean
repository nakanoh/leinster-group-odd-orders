module

public import Leinster.Statement
public import Leinster.Classification
public import Leinster.Iso

/-! # Finite models and families from checked index sums -/

@[expose] public section

namespace OddOrder

open LeinsterGroup

variable {m n r N C : ℕ}

theorem valid_of (h : (r : ZMod m) ^ n = 1) (hr : 1 ≤ r)
    (hc : (r - 1).Coprime m) : Valid m n r := by
  refine ⟨h, ?_⟩
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [Nat.cast_sub hr, Nat.cast_one] at hu
  exact hu

def model (m n r : ℕ) [NeZero m] [NeZero n] [Valid m n r] : Model :=
  ⟨Elt m n r, inferInstance, inferInstance⟩

theorem not_commutative [NeZero m] [NeZero n] [v : Valid m n r] (hm : m ≠ 1) :
    ¬ ∀ a b : Elt m n r, a * b = b * a := by
  intro he
  have e := congrArg Elt.x (he ⟨0, 1⟩ ⟨1, 0⟩)
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr hm
  exact v.unit.ne_zero (sub_eq_zero.mpr (by simpa [action_one m n r] using e))

theorem profile_of [NeZero m] [NeZero n] [Valid m n r]
    (hm : m ≠ 1) (ho : m * n = N) (odd : N % 2 = 1)
    (hs : stats m n r = (C, 2 * N)) :
    Profile (Elt m n r) N C (2 * N) := by
  have hc := (card_elt m n r).trans ho
  have h := normal_stats.trans hs
  refine ⟨hc, Nat.odd_iff.mpr (hc ▸ odd), not_commutative hm,
    congrArg Prod.fst h, congrArg Prod.snd h, ?_⟩
  unfold IsLeinster
  rw [hc]
  exact congrArg Prod.snd h

def RowProof (row : Entry) : Prop :=
  ∃ F : Fin row.actions.length → Model,
    (∀ i, Profile (F i).carrier row.order row.count (2 * row.order) ∧
      Realizes (F i) row.m row.n (row.actions.get i)) ∧
    ∀ i j, ((F i).carrier ≃* (F j).carrier) → i = j

theorem buildRow (m n N C : ℕ) (rs : List ℕ) [NeZero m] [NeZero n]
    (hm : m ≠ 1) (ho : m * n = N) (odd : N % 2 = 1) (nd : rs.Nodup)
    (checked : ∀ r ∈ rs, Valid m n r ∧ stats m n r = (C, 2 * N))
    (sep : ∀ {r t : ℕ}, r ∈ rs → t ∈ rs → ∀ j : ℕ,
      (r : ZMod m) = (t : ZMod m) ^ j → r = t) :
    RowProof ⟨N, C, m, n, rs⟩ := by
  let v (i : Fin rs.length) := (checked _ (rs.get_mem i)).1
  let F (i : Fin rs.length) : Model := @model m n (rs.get i) _ _ (v i)
  refine ⟨F, ?_, ?_⟩
  · intro i
    have vi := v i
    exact ⟨profile_of hm ho odd (checked _ (rs.get_mem i)).2, coords m n (rs.get i), fun _ _ => rfl⟩
  · intro i j e
    have vi := v i
    have vj := v j
    obtain ⟨k, hk⟩ := iso_pow (m := m) (n := n) (r := rs.get i) (t := rs.get j) e
    exact nd.get_inj_iff.mp (sep (rs.get_mem i) (rs.get_mem j) k hk)

/-- Re-express a cyclic model in the actual two prime coordinates. -/
theorem buildTwo (p q n a b r N C : ℕ) [NeZero (p*q)] [NeZero n]
    (hc : p.Coprime q) (hp : p*q ≠ 1) (ho : p*q*n = N) (odd : N % 2 = 1)
    (hab : r % p = a ∧ r % q = b) (v : Valid (p*q) n r)
    (hs : stats (p*q) n r = (C, 2*N)) :
    TwoPrime p q n a b N C := by
  let f := ZMod.chineseRemainder hc
  let e := (coords (p*q) n r).trans (Equiv.prodCongr f.toEquiv (Equiv.refl (ZMod n)))
  refine ⟨model (p*q) n r, profile_of hp ho odd hs, e, ?_⟩
  intro g h
  change (f (g.x + (r : ZMod (p*q)) ^ g.i.val * h.x), g.i + h.i) =
      (((f g.x).1 + (a : ZMod p) ^ g.i.val * (f h.x).1,
        (f g.x).2 + (b : ZMod q) ^ g.i.val * (f h.x).2), g.i + h.i)
  rw [map_add, action_pair hc hab]
  rfl

end OddOrder
