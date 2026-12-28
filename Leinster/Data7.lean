module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 7. -/
def kernelTable7 : DivisorTable 2529731 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.primePower 61 1 (by norm_num))
      (DivisorTable.primePower 113 1 (by norm_num)) (by decide))
    (DivisorTable.primePower 367 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 7. -/
def quotientTable7 : DivisorTable 3211845 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.combine
          (DivisorTable.primePower 3 1 (by norm_num))
          (DivisorTable.primePower 5 1 (by norm_num)) (by decide))
        (DivisorTable.primePower 7 1 (by norm_num)) (by decide))
      (DivisorTable.primePower 13 2 (by norm_num)) (by decide))
    (DivisorTable.primePower 181 1 (by norm_num)) (by decide)

theorem period_1674337 : 1674337 ^ 105 ≡ 1 [MOD 2529731] := by decide +kernel

theorem periodic_1674337 : (1674337 : ZMod 2529731) ^ 3211845 = 1 :=
  period_in_zmod period_1674337 (by decide)

theorem stats_1674337 : stats 2529731 3211845 1674337 = (162, 16250207727390) := by
  rw [stats_eq_tally kernelTable7 quotientTable7 period_1674337]
  decide +kernel

end OddOrder
