module

public import Leinster.Statement
public import Leinster.TwoFormula

/-!
# Certificate cross-checks

The scalar tuples below occur in precisely the order printed by the
independent orbit enumeration within each group order. These identities
also document the Chinese remainder convention used in the catalogue.
-/

@[expose] public section

namespace OddOrder

open LeinsterGroup

def residues (row : Entry) (primes : List ℕ) : List (List ℕ) :=
  row.actions.map fun r => primes.map fun p => r % p

theorem residues_38886939 :
    residues (catalogue.get ⟨0, by decide⟩) [7, 13, 19] =
    [[2, 3, 7], [2, 3, 11], [2, 9, 7], [2, 9, 11]] := by
  decide +kernel

theorem residues_16869630375 :
    residues (catalogue.get ⟨1, by decide⟩) [31, 79, 157] =
    [[7, 2, 12], [7, 2, 144], [7, 4, 12], [7, 4, 144]] := by
  decide +kernel

theorem residues_20478237045 :
    residues (catalogue.get ⟨2, by decide⟩) [7, 2801] =
    [[2, 7]] := by
  decide +kernel

theorem residues_95879291625 :
    residues (catalogue.get ⟨3, by decide⟩) [31, 157] =
    [[7, 9], [7, 81]] := by
  decide +kernel

theorem residues_143347659315 :
    residues (catalogue.get ⟨4, by decide⟩) [7, 2801] =
    [[2, 178]] := by
  decide +kernel

theorem residues_439385301225 :
    residues (catalogue.get ⟨5, by decide⟩) [61, 271] =
    [[12, 5], [12, 25]] := by
  decide +kernel

theorem residues_8125103863695 :
    residues (catalogue.get ⟨6, by decide⟩) [61, 113, 367] =
    [[9, 16, 83]] := by
  decide +kernel

theorem residues_19933102791693 :
    residues (catalogue.get ⟨7, by decide⟩) [13, 19] =
    [[3, 7], [3, 11]] := by
  decide +kernel

theorem residues_375904243427625 :
    residues (catalogue.get ⟨8, by decide⟩) [31, 79, 199, 397] =
    [[2, 23, 2, 16], [2, 23, 2, 256], [2, 23, 2, 126], [2, 23, 2, 31],
     [2, 23, 2, 99], [2, 23, 2, 393], [2, 23, 2, 333], [2, 23, 2, 167],
     [2, 23, 2, 290], [2, 23, 2, 273], [2, 23, 4, 16], [2, 23, 4, 256],
     [2, 23, 4, 126], [2, 23, 4, 31], [2, 23, 4, 99], [2, 23, 4, 393],
     [2, 23, 4, 333], [2, 23, 4, 167], [2, 23, 4, 290], [2, 23, 4, 273]] := by
  decide +kernel

private theorem table_totals {n : ℕ} (a : DivisorTable n) :
    (n.divisors.card, divisorSum n) = (a.entries.length, a.entries.sum) := by
  have he : n.divisors = a.entries.toFinset := by
    ext x
    rw [List.mem_toFinset, a.mem, Nat.mem_divisors, and_iff_left a.positive.ne']
  unfold divisorSum
  rw [he, List.toFinset_card_of_nodup a.distinct, List.sum_toFinset _ a.distinct]
  simp

private def table7497 : DivisorTable 7497 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.primePower 3 2 (by norm_num))
      (DivisorTable.primePower 7 2 (by norm_num)) (by decide))
    (DivisorTable.primePower 17 1 (by norm_num)) (by decide)

theorem first_breakdown :
    (Nat.divisors 1729 |>.card, divisorSum 1729) = (8, 2240) ∧
    (Nat.divisors 22491 |>.card, divisorSum 22491) = (24, 41040) ∧
    (Nat.divisors 7497 |>.card, divisorSum 7497) = (18, 13338) ∧
    stats 1729 22491 653 =
      (24 + 7 * 18, 1729 * divisorSum 22491 + (2240 - 1729) * divisorSum 7497) := by
  have h1 := table_totals kernelTable1
  have h2 := table_totals quotientTable1
  have h3 := table_totals table7497
  refine ⟨h1.trans (by decide +kernel), h2.trans (by decide +kernel),
    h3.trans (by decide +kernel), ?_⟩
  have s2 : divisorSum 22491 = 41040 := (congrArg Prod.snd h2).trans (by decide +kernel)
  have s3 : divisorSum 7497 = 13338 := (congrArg Prod.snd h3).trans (by decide +kernel)
  rw [s2, s3]
  exact stats_653

private def tableLarge : DivisorTable 26900273673 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.combine
          (DivisorTable.primePower 3 2 (by norm_num))
          (DivisorTable.primePower 7 2 (by norm_num)) (by decide))
        (DivisorTable.primePower 13 2 (by norm_num)) (by decide))
      (DivisorTable.primePower 61 2 (by norm_num)) (by decide))
    (DivisorTable.primePower 97 1 (by norm_num)) (by decide)

theorem two_breakdown :
    divisorSum 80700821019 = 154685054160 ∧
    divisorSum 26900273673 = 50272642602 ∧
    twoSum 13 19 80700821019 3 3 = 247 * 154685054160 + 33 * 50272642602 := by
  refine ⟨?_, ?_, twoSum_159⟩
  · exact (congrArg Prod.snd (table_totals quotientTable8)).trans (by decide +kernel)
  · exact (congrArg Prod.snd (table_totals tableLarge)).trans (by decide +kernel)

end OddOrder
