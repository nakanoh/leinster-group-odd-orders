module

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Sigma

/-!
# Odd orders of Leinster groups

Each position in a row is one group. The entire family is required to
be pairwise nonisomorphic, including positions in the same row. The
first order bounds the least odd order from above. These finite examples
leave the unboundedness question open.
-/

@[expose] public section

namespace LeinsterGroup

open scoped Classical in
/-- Sum over every normal subgroup, as in Formal Conjectures at d3dbc6f0.
Copyright 2026 The Formal Conjectures Authors. Apache-2.0. -/
def IsLeinster (G : Type*) [Group G] [Fintype G] : Prop :=
  ∑ H : {H : Subgroup G // H.Normal}, Nat.card H = 2 * Fintype.card G

open scoped Classical in
/-- Exact order, oddness, noncommutativity, normal count, normal order sum
and the Leinster identity for a finite group. -/
def Profile (G : Type) [Group G] [Fintype G] (order count total : ℕ) : Prop :=
  Fintype.card G = order ∧ Odd (Fintype.card G) ∧
  (¬ ∀ a b : G, a * b = b * a) ∧
  Fintype.card {H : Subgroup G // H.Normal} = count ∧
  (∑ H : {H : Subgroup G // H.Normal}, Nat.card H) = total ∧ IsLeinster G

/-- A finite group bundled so that different indices may have different carriers. -/
structure Model where
  carrier : Type
  group : Group carrier
  finite : Fintype carrier

attribute [instance] Model.group Model.finite

/-- In these bijective coordinates multiplication is the cyclic semidirect
product with the quotient generator acting by the scalar r. -/
def Realizes (X : Model) (m n r : ℕ) : Prop :=
  ∃ e : X.carrier ≃ ZMod m × ZMod n, ∀ g h : X.carrier,
    e (g * h) = ((e g).1 + (r : ZMod m) ^ (e g).2.val * (e h).1, (e g).2 + (e h).2)

/-- A group order, normal subgroup count, kernel order, quotient order and actions. -/
structure Entry where
  order : ℕ
  count : ℕ
  m : ℕ
  n : ℕ
  actions : List ℕ

/-- The first scalar of each row is the designated cyclic certificate witness. -/
def catalogue : List Entry :=
  [⟨38886939, 150, 1729, 22491, [653, 562, 919, 828]⟩,
   ⟨16869630375, 134, 384493, 43875, [26388, 332513, 298940, 220572]⟩,
   ⟨20478237045, 90, 19607, 1044435, [5609]⟩,
   ⟨95879291625, 142, 4867, 19699875, [4719, 4006]⟩,
   ⟨143347659315, 102, 19607, 7311045, [16984]⟩,
   ⟨439385301225, 138, 16531, 26579475, [15994, 15201]⟩,
   ⟨8125103863695, 162, 2529731, 3211845, [1674337]⟩,
   ⟨19933102791693, 702, 247, 80700821019, [159, 68]⟩,
   ⟨375904243427625, 266, 193478347, 1942875,
    [155483478, 49240960, 90665795, 173028114, 136476789, 132090630, 61912086,
     99925464, 127704471, 185211889, 34924106, 122159935, 163584770, 52468742,
     15917417, 11531258, 134831061, 172844439, 7145099, 64652517]⟩]

/-- A row together with a position in its list of actions. -/
abbrev Slot := (i : Fin catalogue.length) × Fin (catalogue.get i).actions.length

/-- The prescribed group invariants and the action at a given position. -/
def AtSlot (s : Slot) (X : Model) : Prop :=
  let row := catalogue.get s.1
  Profile X.carrier row.order row.count (2 * row.order) ∧
    Realizes X row.m row.n (row.actions.get s.2)

/-- The two prime coordinates with their actual scalar actions, and the
cyclic quotient. The parameters specify the entire multiplication law. -/
def TwoPrime (p q n a b order count : ℕ) : Prop :=
  ∃ X : Model, Profile X.carrier order count (2 * order) ∧
    ∃ e : X.carrier ≃ (ZMod p × ZMod q) × ZMod n, ∀ g h : X.carrier,
      e (g * h) =
        (((e g).1.1 + (a : ZMod p) ^ (e g).2.val * (e h).1.1,
          (e g).1.2 + (b : ZMod q) ^ (e g).2.val * (e h).1.2), (e g).2 + (e h).2)

-- Only this isolated statement module has Comparator holes.
-- The proof library and Solution do not import it.
set_option warn.sorry false

/-- The first witness has exactly 150 normal subgroups, including both
the trivial and the full subgroup. Its normal order sum is 77,773,878. -/
theorem odd_order_38886939 :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G), Profile G 38886939 150 77773878 := by
  sorry

/-- Nine distinct odd orders and 37 mutually nonisomorphic finite groups
with the exact profiles and multiplication laws in the catalogue. -/
theorem nine_orders_thirty_seven :
    catalogue.length = 9 ∧ (catalogue.map Entry.order).Nodup ∧
    (∀ row ∈ catalogue, row.actions ≠ []) ∧ Fintype.card Slot = 37 ∧
    ∃ F : Slot → Model, (∀ s, AtSlot s (F s)) ∧
      ∀ s t, ((F s).carrier ≃* (F t).carrier) → s = t := by
  sorry

/-- Five of the same orders in prime coordinates with the prescribed
scalars. These examples make no additional contribution to the count 37. -/
theorem two_prime_witnesses :
    TwoPrime 7 2801 1044435 2 2401 20478237045 90 ∧
    TwoPrime 31 157 19699875 9 154 95879291625 142 ∧
    TwoPrime 7 2801 7311045 2 178 143347659315 102 ∧
    TwoPrime 61 271 26579475 16 114 439385301225 138 ∧
    TwoPrime 13 19 80700821019 3 7 19933102791693 702 := by
  sorry

end LeinsterGroup
