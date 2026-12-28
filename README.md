# Thirty-seven nonisomorphic odd-order Leinster groups

There is a nonabelian group of order **38,886,939** with exactly **150**
normal subgroups. Their orders sum to **77,773,878**, twice the order of
the group. Four pairwise nonisomorphic groups in this construction have
that profile.

The full construction gives **37 pairwise nonisomorphic groups at nine
distinct odd orders**. Each line gives the exact normal subgroup count
and sum for each listed group. The last column counts the examples
proved here and gives a lower bound on the number of isomorphism classes
at that order.

| Order | Kernel m | Quotient n | First action r | Normal subgroups | Order sum | Examples |
|---:|---:|---:|---:|---:|---:|---:|
| 38,886,939 | 1729 | 22491 | 653 | 150 | 77,773,878 | 4 |
| 16,869,630,375 | 384493 | 43875 | 26388 | 134 | 33,739,260,750 | 4 |
| 20,478,237,045 | 19607 | 1044435 | 5609 | 90 | 40,956,474,090 | 1 |
| 95,879,291,625 | 4867 | 19699875 | 4719 | 142 | 191,758,583,250 | 2 |
| 143,347,659,315 | 19607 | 7311045 | 16984 | 102 | 286,695,318,630 | 1 |
| 439,385,301,225 | 16531 | 26579475 | 15994 | 138 | 878,770,602,450 | 2 |
| 8,125,103,863,695 | 2529731 | 3211845 | 1674337 | 162 | 16,250,207,727,390 | 1 |
| 19,933,102,791,693 | 247 | 80700821019 | 159 | 702 | 39,866,205,583,386 | 2 |
| 375,904,243,427,625 | 193478347 | 1942875 | 155483478 | 266 | 751,808,486,855,250 | 20 |

The two earlier examples discussed in [Nieuwveld's note](https://www.math.ru.nl/~bosma/Students/JorisNieuwveld/A_note_on_Leinster_groups.pdf)
have orders 2,710,624,455 and 355,433,039,577. The former divided by
38,886,939 is approximately 69.705. The construction gives an upper
bound on the least odd order. Minimality, an exhaustive classification,
priority and the unboundedness question remain outside the claims here.

## Statements to audit

[Challenge.lean](Challenge.lean) lists all 37 scalars and the three
statements below. Its only imports are from Mathlib. The declaration of
`LeinsterGroup.IsLeinster` matches the [fixed Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/LeinsterGroup.lean).
The sum runs over **all normal subgroups**, including the trivial subgroup
and the whole group. The weights are their actual cardinalities.

| Declaration in namespace `LeinsterGroup` | Content |
|---|---|
| `odd_order_38886939` | Existence with the exact order, normal count and sum in the first row. |
| `nine_orders_thirty_seven` | Nine different orders with nonempty action lists, 37 positions, one group with the stated profile and multiplication law at each position. An isomorphism between any two positions forces the positions to be equal. |
| `two_prime_witnesses` | All five two-prime descriptions with the prescribed actions on each prime coordinate. |

[Solution.lean](Solution.lean) proves the same three statements.
The statement-only Challenge has three intentional Comparator holes.
Its local warning setting covers those declarations alone. The proof
library and Solution are independent of Challenge and contain no proof
holes. The proof-side copy of the definitions is in
[Leinster/Statement.lean](Leinster/Statement.lean).

## Why the enumeration is complete

1. **The group law.** On the two residue groups use
   `(x,i)(y,j) = (x + r^i y, i+j)`. The relation `r^n = 1 mod m`
   makes the action well defined. The group has order `m n`.
   Every witness also satisfies `gcd(r−1,m) = 1`. See
   [Group](Leinster/Group.lean) and [Models](Leinster/Models.lean).
2. **Splitting.** If a normal subgroup contains `(x,i)`, conjugation
   by `(0,1)` and cancellation give `((r−1)x,0)`. The first-axis
   intersection is closed under multiplication by every residue. Since
   `r−1` is a unit, the subgroup contains `(x,0)` and hence `(0,i)`.
   This works even when the two cyclic orders have a common divisor.
   In the first row their greatest common divisor is 7.
3. **Classification.** Each axis intersection consists of multiples of
   a unique divisor of its modulus. For indices `d | m` and `s | n`,
   conjugation by a kernel generator forces `r^s = 1 mod d`.
   Conversely this condition makes the action of the second intersection
   trivial after reducing the first coordinate modulo `d`, which proves
   normality. [Cyclic](Leinster/Cyclic.lean), [Rect](Leinster/Rect.lean)
   and [Classification](Leinster/Classification.lean) construct the
   bijection `OddOrder.normalEquiv`. The cardinality of each subgroup is
   `(m/d)(n/s)`. The theorem `normal_stats` reindexes the actual
   normal-subgroup sum and count along the bijection.
4. **Evaluation.** [Enumeration](Leinster/Enumeration.lean) constructs
   complete duplicate-free divisor tables from certified prime powers
   and coprime products. Reducing exponents modulo a certified period
   preserves all residue tests. The Data1 through Data9 modules use
   kernel reduction to compute each count and weighted sum. Lean checks
   the completeness arguments, the arithmetic and the final equality.
   Python and the JSON files are outside this trust path.
5. **Nonisomorphism.** [Iso](Leinster/Iso.lean) proves that for fixed
   factors an isomorphism exists exactly when the first action is a
   power of the second with exponent coprime to the quotient order.
   Indeed the induced map from the kernel to the target quotient vanishes
   because multiplication by `r−1` is surjective. The resulting injective
   additive map on the kernel intertwines scalar actions. The quotient
   map is surjective, so its scalar is a unit. Rescaling gives the converse.
   [Separate](Leinster/Separate.lean) excludes the power relation between
   different representatives within a row. In the last row, for example,
   reduction modulo 15,721 forces the exponent to be 1 modulo 99. The
   fifth powers modulo 193,478,347 distinguish all twenty representatives.
   [Family](Leinster/Family.lean) separates rows using group cardinality.

For the first example the action has order 3 on each of the factors
7, 13 and 19. When 3 divides the second index all eight first indices
are available. Otherwise just one is available. The count is
`24 + 7 × 18 = 150`. The sum is
`1729 × 41040 + (2240 − 1729) × 13338 = 77773878`.
[Supplement](Leinster/Supplement.lean) checks these divisor totals and
the residue tuples of the entire catalogue against the orbit enumeration.

## Five two-prime descriptions

| Row | Primes | Actions | Periods | Combined scalar |
|---:|---|---|---|---:|
| 3 | 7, 2801 | 2, 2401 | 3, 5 | 8003 |
| 4 | 31, 157 | 9, 154 | 15, 39 | 939 |
| 5 | 7, 2801 | 2, 178 | 3, 35 | 16984 |
| 6 | 61, 271 | 16, 114 | 15, 27 | 7702 |
| 8 | 13, 19 | 3, 7 | 3, 3 | 159 |

[Two](Leinster/Two.lean) proves the Chinese remainder transport of the
action. [TwoFormula](Leinster/TwoFormula.lean) proves the four-term
divisor-sum formula for two primes and evaluates all five instances.
Rows 5 and 8 already use the first scalar of the catalogue. For rows 3,
4 and 6, the alternate scalars are the fourth, 59th and eighth powers
of the respective first scalars. The explicit isomorphisms in
`OddOrder.overlaps` explain why these descriptions add no classes.

## Reproduction

Use Lean **4.36.0** and the pinned
[Mathlib revision](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The lockfile pins all
transitive dependencies. The ZIP includes sources, evidence and logs.
A fresh installation needs access to the pinned dependencies or a
matching local cache. Run these commands from the extracted project root.

```sh
sha256sum -c SHA256SUMS
python3 scripts/check-inputs.py
lake exe cache get
lake --wfail build
lake env python3 scripts/verify.py
lake env python3 scripts/audit-library.py
lake comparator
```

The cache command is optional. The Python scripts use only the standard
library. The verification script runs one `leanchecker` invocation per
module. Its negative tests work on temporary copies with an unmodified
control for each original. `REPLAY_JOBS=1` requests sequential replay.

## Verification record

| Check | Local outcome | Evidence |
|---|---|---|
| Toolchain, dependency pins and upstream definition | Matched | [Environment](logs/environment.log) |
| Clean `lake --wfail build` | 3,048 jobs, zero warnings and errors | [Build](logs/build.log) |
| Module replay | 29 of 29 passed, including Challenge and Solution | [Replay](logs/leanchecker.log) |
| `#print axioms` | Each main theorem uses only `propext`, `Quot.sound`, `Classical.choice` | [Main](logs/axioms.log) and [263 public theorems](logs/library-audit.log) |
| Changed count, sums, order, family size, scalar and repeated representative | All seven rejected by Lean | [Negative controls](logs/tamper.log) |
| Default sandboxed `lake comparator` | Blocked while mounting the sandbox | [Bubblewrap](logs/comparator-bwrap.log) |
| Local comparison of freshly produced exports | Statements matched, Lean kernel accepted, con-ron and NanoDa accepted the solution export | [Exports](logs/exports.log) |

The normal Comparator launch failed before project resolution because
bubblewrap could not create `/root` on the read-only filesystem. The
supplementary export comparison ran **without bubblewrap** and does
not certify the sandboxed build. The exact local procedure is in
[scripts/exports.sh](scripts/exports.sh). It runs the bundled exporter
on the locally built modules, calls Comparator with both export files
and runs the two additional kernels on the same solution. Use it only
on a trusted local checkout. No registry submission or review occurred.

## Provenance and scope

The supplied Batch 15B archive had SHA256
`db98a19e0f47f3e6f9009d941c6f363e7ec5d00f2397080a840e46cfa78b3c75`.
[Input hashes](logs/inputs.log) identify the source notes, verifiers and
data files. The original [cyclic](evidence/cyclic.json) and
[two-prime](evidence/two-prime.json) certificate bytes are included for
comparison. [Input alignment](logs/input-alignment.log) records the exact scalar comparisons.
[Source checks](logs/source-checks.log) record both original
verification programs, both cross-checks and all 197 original mutation
tests. These programs are historical evidence. The theorem statements
do not depend on the correctness of the search, programs or input data.

The project is licensed under [Apache-2.0](LICENSE). The definition
of `IsLeinster` is from the Formal Conjectures Authors, copyright 2026,
under the same licence. The human project lead supplied the research
target and evidence. AI agents produced the Lean code and local checks.
See [formalization.yaml](formalization.yaml) for attribution and scope.
