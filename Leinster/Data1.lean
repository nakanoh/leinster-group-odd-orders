module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 1. -/
def kernelTable1 : DivisorTable 1729 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.primePower 7 1 (by norm_num))
      (DivisorTable.primePower 13 1 (by norm_num)) (by decide))
    (DivisorTable.primePower 19 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 1. -/
def quotientTable1 : DivisorTable 22491 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.primePower 3 3 (by norm_num))
      (DivisorTable.primePower 7 2 (by norm_num)) (by decide))
    (DivisorTable.primePower 17 1 (by norm_num)) (by decide)

theorem period_653 : 653 ^ 3 ≡ 1 [MOD 1729] := by decide +kernel

theorem periodic_653 : (653 : ZMod 1729) ^ 22491 = 1 :=
  period_in_zmod period_653 (by decide)

theorem stats_653 : stats 1729 22491 653 = (150, 77773878) := by
  rw [stats_eq_tally kernelTable1 quotientTable1 period_653]
  decide +kernel

theorem period_562 : 562 ^ 3 ≡ 1 [MOD 1729] := by decide +kernel

theorem periodic_562 : (562 : ZMod 1729) ^ 22491 = 1 :=
  period_in_zmod period_562 (by decide)

theorem stats_562 : stats 1729 22491 562 = (150, 77773878) := by
  rw [stats_eq_tally kernelTable1 quotientTable1 period_562]
  decide +kernel

theorem period_919 : 919 ^ 3 ≡ 1 [MOD 1729] := by decide +kernel

theorem periodic_919 : (919 : ZMod 1729) ^ 22491 = 1 :=
  period_in_zmod period_919 (by decide)

theorem stats_919 : stats 1729 22491 919 = (150, 77773878) := by
  rw [stats_eq_tally kernelTable1 quotientTable1 period_919]
  decide +kernel

theorem period_828 : 828 ^ 3 ≡ 1 [MOD 1729] := by decide +kernel

theorem periodic_828 : (828 : ZMod 1729) ^ 22491 = 1 :=
  period_in_zmod period_828 (by decide)

theorem stats_828 : stats 1729 22491 828 = (150, 77773878) := by
  rw [stats_eq_tally kernelTable1 quotientTable1 period_828]
  decide +kernel

end OddOrder
