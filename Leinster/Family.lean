module

public import Leinster.Witnesses
public import Leinster.Supplement

/-! # Combining the nine rows into one pairwise nonisomorphic family -/

@[expose] public section

namespace OddOrder

open LeinsterGroup

theorem allRows (i : Fin catalogue.length) : RowProof (catalogue.get i) := by
  have all : ∀ r ∈ catalogue, RowProof r := by
    simp only [catalogue, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff]
    exact ⟨row1, row2, row3, row4, row5, row6, row7, row8, row9, fun _ => trivial⟩
  exact all _ (catalogue.get_mem i)

theorem distinct : (catalogue.map Entry.order).Nodup := by decide +kernel

theorem order_injective :
    Function.Injective (fun i : Fin catalogue.length => (catalogue.get i).order) := by
  intro i j he
  rw [← Fin.cast_inj (List.length_map (f := Entry.order) (as := catalogue)).symm]
  apply distinct.get_inj_iff.mp
  simpa using he

theorem size : Fintype.card Slot = 37 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  decide +kernel

noncomputable def family (s : Slot) : Model := (allRows s.1).choose s.2

theorem family_spec (s : Slot) : AtSlot s (family s) :=
  (allRows s.1).choose_spec.1 s.2

theorem family_distinct (s t : Slot) (e : (family s).carrier ≃* (family t).carrier) :
    s = t := by
  have he : (catalogue.get s.1).order = (catalogue.get t.1).order :=
    (family_spec s).1.1.symm.trans
      ((Fintype.card_congr e.toEquiv).trans (family_spec t).1.1)
  have hi := order_injective he
  rcases s with ⟨i, a⟩
  rcases t with ⟨j, b⟩
  change i = j at hi
  subst j
  have hab := (allRows i).choose_spec.2 a b e
  rw [hab]

end OddOrder
