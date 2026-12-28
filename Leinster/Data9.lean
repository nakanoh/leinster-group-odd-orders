module

public import Leinster.Enumeration

@[expose] public section
namespace OddOrder

set_option exponentiation.threshold 512

/-- Divisors of the cyclic kernel order in case 9. -/
def kernelTable9 : DivisorTable 193478347 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.primePower 31 1 (by norm_num))
        (DivisorTable.primePower 79 1 (by norm_num)) (by decide))
      (DivisorTable.primePower 199 1 (by norm_num)) (by decide))
    (DivisorTable.primePower 397 1 (by norm_num)) (by decide)

/-- Divisors of the cyclic quotient order in case 9. -/
def quotientTable9 : DivisorTable 1942875 :=
  DivisorTable.combine
    (DivisorTable.combine
      (DivisorTable.combine
        (DivisorTable.primePower 3 2 (by norm_num))
        (DivisorTable.primePower 5 3 (by norm_num)) (by decide))
      (DivisorTable.primePower 11 1 (by norm_num)) (by decide))
    (DivisorTable.primePower 157 1 (by norm_num)) (by decide)

theorem period_155483478 : 155483478 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_155483478 : (155483478 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_155483478 (by decide)

theorem stats_155483478 : stats 193478347 1942875 155483478 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_155483478]
  decide +kernel

theorem period_49240960 : 49240960 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_49240960 : (49240960 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_49240960 (by decide)

theorem stats_49240960 : stats 193478347 1942875 49240960 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_49240960]
  decide +kernel

theorem period_90665795 : 90665795 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_90665795 : (90665795 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_90665795 (by decide)

theorem stats_90665795 : stats 193478347 1942875 90665795 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_90665795]
  decide +kernel

theorem period_173028114 : 173028114 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_173028114 : (173028114 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_173028114 (by decide)

theorem stats_173028114 : stats 193478347 1942875 173028114 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_173028114]
  decide +kernel

theorem period_136476789 : 136476789 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_136476789 : (136476789 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_136476789 (by decide)

theorem stats_136476789 : stats 193478347 1942875 136476789 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_136476789]
  decide +kernel

theorem period_132090630 : 132090630 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_132090630 : (132090630 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_132090630 (by decide)

theorem stats_132090630 : stats 193478347 1942875 132090630 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_132090630]
  decide +kernel

theorem period_61912086 : 61912086 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_61912086 : (61912086 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_61912086 (by decide)

theorem stats_61912086 : stats 193478347 1942875 61912086 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_61912086]
  decide +kernel

theorem period_99925464 : 99925464 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_99925464 : (99925464 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_99925464 (by decide)

theorem stats_99925464 : stats 193478347 1942875 99925464 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_99925464]
  decide +kernel

theorem period_127704471 : 127704471 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_127704471 : (127704471 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_127704471 (by decide)

theorem stats_127704471 : stats 193478347 1942875 127704471 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_127704471]
  decide +kernel

theorem period_185211889 : 185211889 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_185211889 : (185211889 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_185211889 (by decide)

theorem stats_185211889 : stats 193478347 1942875 185211889 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_185211889]
  decide +kernel

theorem period_34924106 : 34924106 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_34924106 : (34924106 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_34924106 (by decide)

theorem stats_34924106 : stats 193478347 1942875 34924106 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_34924106]
  decide +kernel

theorem period_122159935 : 122159935 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_122159935 : (122159935 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_122159935 (by decide)

theorem stats_122159935 : stats 193478347 1942875 122159935 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_122159935]
  decide +kernel

theorem period_163584770 : 163584770 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_163584770 : (163584770 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_163584770 (by decide)

theorem stats_163584770 : stats 193478347 1942875 163584770 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_163584770]
  decide +kernel

theorem period_52468742 : 52468742 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_52468742 : (52468742 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_52468742 (by decide)

theorem stats_52468742 : stats 193478347 1942875 52468742 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_52468742]
  decide +kernel

theorem period_15917417 : 15917417 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_15917417 : (15917417 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_15917417 (by decide)

theorem stats_15917417 : stats 193478347 1942875 15917417 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_15917417]
  decide +kernel

theorem period_11531258 : 11531258 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_11531258 : (11531258 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_11531258 (by decide)

theorem stats_11531258 : stats 193478347 1942875 11531258 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_11531258]
  decide +kernel

theorem period_134831061 : 134831061 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_134831061 : (134831061 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_134831061 (by decide)

theorem stats_134831061 : stats 193478347 1942875 134831061 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_134831061]
  decide +kernel

theorem period_172844439 : 172844439 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_172844439 : (172844439 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_172844439 (by decide)

theorem stats_172844439 : stats 193478347 1942875 172844439 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_172844439]
  decide +kernel

theorem period_7145099 : 7145099 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_7145099 : (7145099 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_7145099 (by decide)

theorem stats_7145099 : stats 193478347 1942875 7145099 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_7145099]
  decide +kernel

theorem period_64652517 : 64652517 ^ 495 ≡ 1 [MOD 193478347] := by decide +kernel

theorem periodic_64652517 : (64652517 : ZMod 193478347) ^ 1942875 = 1 :=
  period_in_zmod period_64652517 (by decide)

theorem stats_64652517 : stats 193478347 1942875 64652517 = (266, 751808486855250) := by
  rw [stats_eq_tally kernelTable9 quotientTable9 period_64652517]
  decide +kernel

end OddOrder
