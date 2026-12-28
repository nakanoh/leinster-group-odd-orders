module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 4. -/
def kernelTable4 : DivisorTable 4867 :=
  DivisorTable.combine
    (DivisorTable.primePower 31 1 (by norm_num))
    (DivisorTable.primePower 157 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 4. -/
def quotientTable4 : DivisorTable 19699875 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.primePower 3 3 (by norm_num))
        (DivisorTable.primePower 5 3 (by norm_num)) (by decide))
      (DivisorTable.primePower 13 1 (by norm_num)) (by decide))
    (DivisorTable.primePower 449 1 (by norm_num)) (by decide)

theorem period_4719 : 4719 ^ 195 ≡ 1 [MOD 4867] := by decide +kernel

theorem periodic_4719 : (4719 : ZMod 4867) ^ 19699875 = 1 :=
  period_in_zmod period_4719 (by decide)

theorem stats_4719 : stats 4867 19699875 4719 = (142, 191758583250) := by
  rw [stats_eq_tally kernelTable4 quotientTable4 period_4719]
  decide +kernel

theorem period_4006 : 4006 ^ 195 ≡ 1 [MOD 4867] := by decide +kernel

theorem periodic_4006 : (4006 : ZMod 4867) ^ 19699875 = 1 :=
  period_in_zmod period_4006 (by decide)

theorem stats_4006 : stats 4867 19699875 4006 = (142, 191758583250) := by
  rw [stats_eq_tally kernelTable4 quotientTable4 period_4006]
  decide +kernel

end OddOrder
