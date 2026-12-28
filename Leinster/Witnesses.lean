module

public import Leinster.Models
public import Leinster.Coordinates
public import Leinster.Separate
public import Leinster.TwoFormula

/-!
# Explicit witnesses

Every action below has a verified period, a unit difference from one,
and a checked normal subgroup tally. Separation within each row uses
the common scalar invariant. The five additional descriptions use the
specific residues of the two-prime certificate.
-/

@[expose] public section

namespace OddOrder

open LeinsterGroup

theorem valid_653 : Valid 1729 22491 653 :=
  valid_of periodic_653 (by decide) (by decide)

theorem valid_562 : Valid 1729 22491 562 :=
  valid_of periodic_562 (by decide) (by decide)

theorem valid_919 : Valid 1729 22491 919 :=
  valid_of periodic_919 (by decide) (by decide)

theorem valid_828 : Valid 1729 22491 828 :=
  valid_of periodic_828 (by decide) (by decide)

theorem row1 : RowProof (catalogue.get ⟨0, by decide⟩) := by
  refine buildRow 1729 22491 38886939 150
    [653, 562, 919, 828]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨⟨valid_653, stats_653⟩,
      ⟨valid_562, stats_562⟩,
      ⟨valid_919, stats_919⟩,
      valid_828, stats_828⟩
  · exact separate1

theorem valid_26388 : Valid 384493 43875 26388 :=
  valid_of periodic_26388 (by decide) (by decide)

theorem valid_332513 : Valid 384493 43875 332513 :=
  valid_of periodic_332513 (by decide) (by decide)

theorem valid_298940 : Valid 384493 43875 298940 :=
  valid_of periodic_298940 (by decide) (by decide)

theorem valid_220572 : Valid 384493 43875 220572 :=
  valid_of periodic_220572 (by decide) (by decide)

theorem row2 : RowProof (catalogue.get ⟨1, by decide⟩) := by
  refine buildRow 384493 43875 16869630375 134
    [26388, 332513, 298940, 220572]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨⟨valid_26388, stats_26388⟩,
      ⟨valid_332513, stats_332513⟩,
      ⟨valid_298940, stats_298940⟩,
      valid_220572, stats_220572⟩
  · exact separate2

theorem valid_5609 : Valid 19607 1044435 5609 :=
  valid_of periodic_5609 (by decide) (by decide)

theorem valid_8003 : Valid 19607 1044435 8003 :=
  valid_of periodic_8003 (by decide) (by decide)

theorem row3 : RowProof (catalogue.get ⟨2, by decide⟩) := by
  refine buildRow 19607 1044435 20478237045 90
    [5609]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨valid_5609, stats_5609⟩
  · intro r t hr ht _ _
    simp only [List.mem_singleton] at hr ht
    exact hr.trans ht.symm

theorem valid_4719 : Valid 4867 19699875 4719 :=
  valid_of periodic_4719 (by decide) (by decide)

theorem valid_4006 : Valid 4867 19699875 4006 :=
  valid_of periodic_4006 (by decide) (by decide)

theorem valid_939 : Valid 4867 19699875 939 :=
  valid_of periodic_939 (by decide) (by decide)

theorem row4 : RowProof (catalogue.get ⟨3, by decide⟩) := by
  refine buildRow 4867 19699875 95879291625 142
    [4719, 4006]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨⟨valid_4719, stats_4719⟩,
      valid_4006, stats_4006⟩
  · exact separate4

theorem valid_16984 : Valid 19607 7311045 16984 :=
  valid_of periodic_16984 (by decide) (by decide)

theorem row5 : RowProof (catalogue.get ⟨4, by decide⟩) := by
  refine buildRow 19607 7311045 143347659315 102
    [16984]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨valid_16984, stats_16984⟩
  · intro r t hr ht _ _
    simp only [List.mem_singleton] at hr ht
    exact hr.trans ht.symm

theorem valid_15994 : Valid 16531 26579475 15994 :=
  valid_of periodic_15994 (by decide) (by decide)

theorem valid_15201 : Valid 16531 26579475 15201 :=
  valid_of periodic_15201 (by decide) (by decide)

theorem valid_7702 : Valid 16531 26579475 7702 :=
  valid_of periodic_7702 (by decide) (by decide)

theorem row6 : RowProof (catalogue.get ⟨5, by decide⟩) := by
  refine buildRow 16531 26579475 439385301225 138
    [15994, 15201]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨⟨valid_15994, stats_15994⟩,
      valid_15201, stats_15201⟩
  · exact separate6

theorem valid_1674337 : Valid 2529731 3211845 1674337 :=
  valid_of periodic_1674337 (by decide) (by decide)

theorem row7 : RowProof (catalogue.get ⟨6, by decide⟩) := by
  refine buildRow 2529731 3211845 8125103863695 162
    [1674337]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨valid_1674337, stats_1674337⟩
  · intro r t hr ht _ _
    simp only [List.mem_singleton] at hr ht
    exact hr.trans ht.symm

theorem valid_159 : Valid 247 80700821019 159 :=
  valid_of periodic_159 (by decide) (by decide)

theorem valid_68 : Valid 247 80700821019 68 :=
  valid_of periodic_68 (by decide) (by decide)

theorem row8 : RowProof (catalogue.get ⟨7, by decide⟩) := by
  refine buildRow 247 80700821019 19933102791693 702
    [159, 68]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨⟨valid_159, stats_159⟩,
      valid_68, stats_68⟩
  · exact separate8

theorem valid_155483478 : Valid 193478347 1942875 155483478 :=
  valid_of periodic_155483478 (by decide) (by decide)

theorem valid_49240960 : Valid 193478347 1942875 49240960 :=
  valid_of periodic_49240960 (by decide) (by decide)

theorem valid_90665795 : Valid 193478347 1942875 90665795 :=
  valid_of periodic_90665795 (by decide) (by decide)

theorem valid_173028114 : Valid 193478347 1942875 173028114 :=
  valid_of periodic_173028114 (by decide) (by decide)

theorem valid_136476789 : Valid 193478347 1942875 136476789 :=
  valid_of periodic_136476789 (by decide) (by decide)

theorem valid_132090630 : Valid 193478347 1942875 132090630 :=
  valid_of periodic_132090630 (by decide) (by decide)

theorem valid_61912086 : Valid 193478347 1942875 61912086 :=
  valid_of periodic_61912086 (by decide) (by decide)

theorem valid_99925464 : Valid 193478347 1942875 99925464 :=
  valid_of periodic_99925464 (by decide) (by decide)

theorem valid_127704471 : Valid 193478347 1942875 127704471 :=
  valid_of periodic_127704471 (by decide) (by decide)

theorem valid_185211889 : Valid 193478347 1942875 185211889 :=
  valid_of periodic_185211889 (by decide) (by decide)

theorem valid_34924106 : Valid 193478347 1942875 34924106 :=
  valid_of periodic_34924106 (by decide) (by decide)

theorem valid_122159935 : Valid 193478347 1942875 122159935 :=
  valid_of periodic_122159935 (by decide) (by decide)

theorem valid_163584770 : Valid 193478347 1942875 163584770 :=
  valid_of periodic_163584770 (by decide) (by decide)

theorem valid_52468742 : Valid 193478347 1942875 52468742 :=
  valid_of periodic_52468742 (by decide) (by decide)

theorem valid_15917417 : Valid 193478347 1942875 15917417 :=
  valid_of periodic_15917417 (by decide) (by decide)

theorem valid_11531258 : Valid 193478347 1942875 11531258 :=
  valid_of periodic_11531258 (by decide) (by decide)

theorem valid_134831061 : Valid 193478347 1942875 134831061 :=
  valid_of periodic_134831061 (by decide) (by decide)

theorem valid_172844439 : Valid 193478347 1942875 172844439 :=
  valid_of periodic_172844439 (by decide) (by decide)

theorem valid_7145099 : Valid 193478347 1942875 7145099 :=
  valid_of periodic_7145099 (by decide) (by decide)

theorem valid_64652517 : Valid 193478347 1942875 64652517 :=
  valid_of periodic_64652517 (by decide) (by decide)

theorem row9 : RowProof (catalogue.get ⟨8, by decide⟩) := by
  refine buildRow 193478347 1942875 375904243427625 266
    [155483478, 49240960, 90665795, 173028114, 136476789, 132090630, 61912086, 99925464,
      127704471, 185211889, 34924106, 122159935, 163584770, 52468742, 15917417,
      11531258, 134831061, 172844439, 7145099, 64652517]
    (by decide) rfl (by decide) (by decide +kernel) ?_ ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, forall_const, and_true]
    exact ⟨⟨valid_155483478, stats_155483478⟩,
      ⟨valid_49240960, stats_49240960⟩,
      ⟨valid_90665795, stats_90665795⟩,
      ⟨valid_173028114, stats_173028114⟩,
      ⟨valid_136476789, stats_136476789⟩,
      ⟨valid_132090630, stats_132090630⟩,
      ⟨valid_61912086, stats_61912086⟩,
      ⟨valid_99925464, stats_99925464⟩,
      ⟨valid_127704471, stats_127704471⟩,
      ⟨valid_185211889, stats_185211889⟩,
      ⟨valid_34924106, stats_34924106⟩,
      ⟨valid_122159935, stats_122159935⟩,
      ⟨valid_163584770, stats_163584770⟩,
      ⟨valid_52468742, stats_52468742⟩,
      ⟨valid_15917417, stats_15917417⟩,
      ⟨valid_11531258, stats_11531258⟩,
      ⟨valid_134831061, stats_134831061⟩,
      ⟨valid_172844439, stats_172844439⟩,
      ⟨valid_7145099, stats_7145099⟩,
      valid_64652517, stats_64652517⟩
  · exact separate9

theorem pair_8003 : TwoPrime 7 2801 1044435 2 2401 20478237045 90 :=
  buildTwo 7 2801 1044435 2 2401 8003 20478237045 90
    (by decide) (by decide) rfl (by decide) crt8003 valid_8003 stats_8003

theorem pair_939 : TwoPrime 31 157 19699875 9 154 95879291625 142 :=
  buildTwo 31 157 19699875 9 154 939 95879291625 142
    (by decide) (by decide) rfl (by decide) crt939 valid_939 stats_939

theorem pair_16984 : TwoPrime 7 2801 7311045 2 178 143347659315 102 :=
  buildTwo 7 2801 7311045 2 178 16984 143347659315 102
    (by decide) (by decide) rfl (by decide) crt16984 valid_16984 stats_16984

theorem pair_7702 : TwoPrime 61 271 26579475 16 114 439385301225 138 :=
  buildTwo 61 271 26579475 16 114 7702 439385301225 138
    (by decide) (by decide) rfl (by decide) crt7702 valid_7702 stats_7702

theorem pair_159 : TwoPrime 13 19 80700821019 3 7 19933102791693 702 :=
  buildTwo 13 19 80700821019 3 7 159 19933102791693 702
    (by decide) (by decide) rfl (by decide) crt159 valid_159 stats_159

attribute [local instance] valid_5609 valid_8003 valid_4719 valid_939 valid_15994 valid_7702

/-- The three changed generators give the same models up to isomorphism. -/
theorem overlaps :
    Nonempty ((model 19607 1044435 8003).carrier ≃* (model 19607 1044435 5609).carrier) ∧
    Nonempty ((model 4867 19699875 939).carrier ≃* (model 4867 19699875 4719).carrier) ∧
    Nonempty ((model 16531 26579475 7702).carrier ≃* (model 16531 26579475 15994).carrier) :=
  ⟨⟨two8003 valid_5609 valid_8003⟩, ⟨two939 valid_4719 valid_939⟩,
    ⟨two7702 valid_15994 valid_7702⟩⟩

end OddOrder
