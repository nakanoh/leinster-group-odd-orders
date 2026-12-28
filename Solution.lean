module

public import Leinster.Family

@[expose] public section

namespace LeinsterGroup

open OddOrder

/-- The first witness has exactly 150 normal subgroups, including both
the trivial and the full subgroup. Its normal order sum is 77,773,878. -/
theorem odd_order_38886939 :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G), Profile G 38886939 150 77773878 := by
  have v := valid_653
  exact ⟨Elt 1729 22491 653, inferInstance, inferInstance,
    profile_of (by decide) rfl (by decide) stats_653⟩

/-- Nine distinct odd orders and 37 mutually nonisomorphic finite groups
with the exact profiles and multiplication laws in the catalogue. -/
theorem nine_orders_thirty_seven :
    catalogue.length = 9 ∧ (catalogue.map Entry.order).Nodup ∧
    (∀ row ∈ catalogue, row.actions ≠ []) ∧ Fintype.card Slot = 37 ∧
    ∃ F : Slot → Model, (∀ s, AtSlot s (F s)) ∧
      ∀ s t, ((F s).carrier ≃* (F t).carrier) → s = t := by
  exact ⟨rfl, distinct, by decide +kernel, size, family, family_spec, family_distinct⟩

/-- Five of the same orders in prime coordinates with the prescribed
scalars. These examples make no additional contribution to the count 37. -/
theorem two_prime_witnesses :
    TwoPrime 7 2801 1044435 2 2401 20478237045 90 ∧
    TwoPrime 31 157 19699875 9 154 95879291625 142 ∧
    TwoPrime 7 2801 7311045 2 178 143347659315 102 ∧
    TwoPrime 61 271 26579475 16 114 439385301225 138 ∧
    TwoPrime 13 19 80700821019 3 7 19933102791693 702 := by
  exact ⟨pair_8003, pair_939, pair_16984, pair_7702, pair_159⟩

end LeinsterGroup
