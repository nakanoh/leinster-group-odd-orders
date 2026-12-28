module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 8. -/
def kernelTable8 : DivisorTable 247 :=
  DivisorTable.combine
    (DivisorTable.primePower 13 1 (by norm_num))
    (DivisorTable.primePower 19 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 8. -/
def quotientTable8 : DivisorTable 80700821019 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.combine
          (DivisorTable.primePower 3 3 (by norm_num))
          (DivisorTable.primePower 7 2 (by norm_num)) (by decide))
        (DivisorTable.primePower 13 2 (by norm_num)) (by decide))
      (DivisorTable.primePower 61 2 (by norm_num)) (by decide))
    (DivisorTable.primePower 97 1 (by norm_num)) (by decide)

theorem period_159 : 159 ^ 3 ≡ 1 [MOD 247] := by decide +kernel

theorem periodic_159 : (159 : ZMod 247) ^ 80700821019 = 1 :=
  period_in_zmod period_159 (by decide)

theorem stats_159 : stats 247 80700821019 159 = (702, 39866205583386) := by
  rw [stats_eq_tally kernelTable8 quotientTable8 period_159]
  decide +kernel

theorem period_68 : 68 ^ 3 ≡ 1 [MOD 247] := by decide +kernel

theorem periodic_68 : (68 : ZMod 247) ^ 80700821019 = 1 :=
  period_in_zmod period_68 (by decide)

theorem stats_68 : stats 247 80700821019 68 = (702, 39866205583386) := by
  rw [stats_eq_tally kernelTable8 quotientTable8 period_68]
  decide +kernel

end OddOrder
