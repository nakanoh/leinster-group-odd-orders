module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 6. -/
def kernelTable6 : DivisorTable 16531 :=
  DivisorTable.combine
    (DivisorTable.primePower 61 1 (by norm_num))
    (DivisorTable.primePower 271 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 6. -/
def quotientTable6 : DivisorTable 26579475 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.primePower 3 3 (by norm_num))
        (DivisorTable.primePower 5 2 (by norm_num)) (by decide))
      (DivisorTable.primePower 13 2 (by norm_num)) (by decide))
    (DivisorTable.primePower 233 1 (by norm_num)) (by decide)

theorem period_15994 : 15994 ^ 135 ≡ 1 [MOD 16531] := by decide +kernel

theorem periodic_15994 : (15994 : ZMod 16531) ^ 26579475 = 1 :=
  period_in_zmod period_15994 (by decide)

theorem stats_15994 : stats 16531 26579475 15994 = (138, 878770602450) := by
  rw [stats_eq_tally kernelTable6 quotientTable6 period_15994]
  decide +kernel

theorem period_15201 : 15201 ^ 135 ≡ 1 [MOD 16531] := by decide +kernel

theorem periodic_15201 : (15201 : ZMod 16531) ^ 26579475 = 1 :=
  period_in_zmod period_15201 (by decide)

theorem stats_15201 : stats 16531 26579475 15201 = (138, 878770602450) := by
  rw [stats_eq_tally kernelTable6 quotientTable6 period_15201]
  decide +kernel

end OddOrder
