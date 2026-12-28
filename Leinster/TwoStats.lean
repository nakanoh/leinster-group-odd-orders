module

public import Leinster.Data

/-!
# Additional scalar representatives in the two-factor tables

The remaining two representatives are already in the main enumeration.
These results are supplementary computations at the same group orders.
-/

@[expose] public section
namespace OddOrder

theorem period_8003 : 8003 ^ 15 ≡ 1 [MOD 19607] := by decide +kernel

theorem periodic_8003 : (8003 : ZMod 19607) ^ 1044435 = 1 :=
  period_in_zmod period_8003 (by decide)

theorem stats_8003 : stats 19607 1044435 8003 = (90, 40956474090) := by
  rw [stats_eq_tally kernelTable3 quotientTable3 period_8003]
  decide +kernel

theorem period_939 : 939 ^ 195 ≡ 1 [MOD 4867] := by decide +kernel

theorem periodic_939 : (939 : ZMod 4867) ^ 19699875 = 1 :=
  period_in_zmod period_939 (by decide)

theorem stats_939 : stats 4867 19699875 939 = (142, 191758583250) := by
  rw [stats_eq_tally kernelTable4 quotientTable4 period_939]
  decide +kernel

theorem period_7702 : 7702 ^ 135 ≡ 1 [MOD 16531] := by decide +kernel

theorem periodic_7702 : (7702 : ZMod 16531) ^ 26579475 = 1 :=
  period_in_zmod period_7702 (by decide)

theorem stats_7702 : stats 16531 26579475 7702 = (138, 878770602450) := by
  rw [stats_eq_tally kernelTable6 quotientTable6 period_7702]
  decide +kernel

end OddOrder
