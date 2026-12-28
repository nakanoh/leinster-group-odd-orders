module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder


/-- Divisors of the cyclic kernel order in case 2. -/
def kernelTable2 : DivisorTable 384493 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.primePower 31 1 (by norm_num))
      (DivisorTable.primePower 79 1 (by norm_num)) (by decide))
    (DivisorTable.primePower 157 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 2. -/
def quotientTable2 : DivisorTable 43875 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.primePower 3 3 (by norm_num))
      (DivisorTable.primePower 5 3 (by norm_num)) (by decide))
    (DivisorTable.primePower 13 1 (by norm_num)) (by decide)

theorem period_26388 : 26388 ^ 195 ≡ 1 [MOD 384493] := by decide +kernel

theorem periodic_26388 : (26388 : ZMod 384493) ^ 43875 = 1 :=
  period_in_zmod period_26388 (by decide)

theorem stats_26388 : stats 384493 43875 26388 = (134, 33739260750) := by
  rw [stats_eq_tally kernelTable2 quotientTable2 period_26388]
  decide +kernel

theorem period_332513 : 332513 ^ 195 ≡ 1 [MOD 384493] := by decide +kernel

theorem periodic_332513 : (332513 : ZMod 384493) ^ 43875 = 1 :=
  period_in_zmod period_332513 (by decide)

theorem stats_332513 : stats 384493 43875 332513 = (134, 33739260750) := by
  rw [stats_eq_tally kernelTable2 quotientTable2 period_332513]
  decide +kernel

theorem period_298940 : 298940 ^ 195 ≡ 1 [MOD 384493] := by decide +kernel

theorem periodic_298940 : (298940 : ZMod 384493) ^ 43875 = 1 :=
  period_in_zmod period_298940 (by decide)

theorem stats_298940 : stats 384493 43875 298940 = (134, 33739260750) := by
  rw [stats_eq_tally kernelTable2 quotientTable2 period_298940]
  decide +kernel

theorem period_220572 : 220572 ^ 195 ≡ 1 [MOD 384493] := by decide +kernel

theorem periodic_220572 : (220572 : ZMod 384493) ^ 43875 = 1 :=
  period_in_zmod period_220572 (by decide)

theorem stats_220572 : stats 384493 43875 220572 = (134, 33739260750) := by
  rw [stats_eq_tally kernelTable2 quotientTable2 period_220572]
  decide +kernel

end OddOrder
