module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 3. -/
def kernelTable3 : DivisorTable 19607 :=
  DivisorTable.combine
    (DivisorTable.primePower 7 1 (by norm_num))
    (DivisorTable.primePower 2801 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 3. -/
def quotientTable3 : DivisorTable 1044435 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.primePower 3 1 (by norm_num))
        (DivisorTable.primePower 5 1 (by norm_num)) (by decide))
      (DivisorTable.primePower 7 4 (by norm_num)) (by decide))
    (DivisorTable.primePower 29 1 (by norm_num)) (by decide)

theorem period_5609 : 5609 ^ 15 ≡ 1 [MOD 19607] := by decide +kernel

theorem periodic_5609 : (5609 : ZMod 19607) ^ 1044435 = 1 :=
  period_in_zmod period_5609 (by decide)

theorem stats_5609 : stats 19607 1044435 5609 = (90, 40956474090) := by
  rw [stats_eq_tally kernelTable3 quotientTable3 period_5609]
  decide +kernel

end OddOrder
