module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 5. -/
def kernelTable5 : DivisorTable 19607 :=
  DivisorTable.combine
    (DivisorTable.primePower 7 1 (by norm_num))
    (DivisorTable.primePower 2801 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 5. -/
def quotientTable5 : DivisorTable 7311045 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.primePower 3 1 (by norm_num))
        (DivisorTable.primePower 5 1 (by norm_num)) (by decide))
      (DivisorTable.primePower 7 5 (by norm_num)) (by decide))
    (DivisorTable.primePower 29 1 (by norm_num)) (by decide)

theorem period_16984 : 16984 ^ 105 ≡ 1 [MOD 19607] := by decide +kernel

theorem periodic_16984 : (16984 : ZMod 19607) ^ 7311045 = 1 :=
  period_in_zmod period_16984 (by decide)

theorem stats_16984 : stats 19607 7311045 16984 = (102, 286695318630) := by
  rw [stats_eq_tally kernelTable5 quotientTable5 period_16984]
  decide +kernel

end OddOrder
