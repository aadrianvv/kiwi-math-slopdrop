---
id: Wave 36.3
rank: 229
path: partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Ahlswede–Cai–Zhang conjecture known for t = 2 (Keevash–Sudakov 2006) and t ≥ unspecified t0 (Alon–Lubetzky 2009)
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The Ahlswede–Cai–Zhang bound P_t(n) ≤ C(2t,t)2^(n−2t) for 3 ≤ t ≤ 12 is proved by Keevash–Sudakov deletion, a new density bound for irreducible binary affine slices, and two exact finite computations that replay in 0.3 s; every step I checked holds.
---

## 1. Statement reviewed

For 3 ≤ t ≤ 12 and all n: if every A ∈ 𝒜, B ∈ ℬ (families of subsets of [n]) satisfy
|A ∩ B| = t, then |𝒜||ℬ| ≤ C(2t,t)·2^{n−2t}, with equality for n ≥ 2t − 1 (a single
(2t−1)-set against all sets meeting it in exactly t points). This is the conjecture of
Ahlswede, Cai and Zhang (Adv. Appl. Math. 10 (1989) 75–94; scan behind the file's link opened,
first page read), in the form stated by Keevash–Sudakov (JCTA 113 (2006), text before Thm 1.2,
for n ≥ 2ℓ − 1). The entry settles ten fixed values of t, uniformly in n. The catalog says
"explicit small parameter range t = 3..12 (extending prior t=2 and unspecified large-t
thresholds)", which matches. "Self-posed" in the source column is slightly odd for a
published conjecture, but the entry links Alon–Lubetzky, where the conjecture is restated. No
Lean badge. I added a Statement paragraph with quantifiers.

## 2. Correctness

Read in full: deletion, irreducible size bounds, (i), (ii), the finishing case analysis and
the replay code.

- Deletion: if a coordinate has frequency ≤ 1/2 in 𝒜, keep the members avoiding it and project
  ℬ; projection is injective if some A contains the coordinate, else loses ≤ a factor 2.
  Product ≤ 2·P_t(n−1) ≤ c_t 2^n by induction ✓ (this is KS Lemma 2.3 with L = {t}).
- Irreducible: |A| ≤ 2t − 1 and n − |A| ≤ 2t − 3 by double counting, so n ≤ 4t − 4 ✓ (KS Lemma 2.1
  gives 4t − 3).
- Affine set-up: U ⊥ span(ℬ) and b₀ ∉ V, so dim U + dim V ≤ n − 1; inclusion-maximal families
  are the full binary points of their affine hulls ✓.
- (i): a constraint with ≥ 4 nonzero coefficients accepts ≤ (6+4)/16 (two antichains, Erdős
  k-Sperner); 1-variable ≤ 1/2; 2-variable exactly one excluded pattern; 3-variable at best six
  points excluding an antipodal pair ✓. Two distinct exclusion events overlap in ≤ 1/8, so
  α > 5/8 allows ≤ 1 event; 0 events or a 3-variable event leave a balanced coordinate; so
  |A| ∈ {1, 3} ✓.
- (ii): Sperner levels give (70+56)/256 < 33/64, 5/8 on 4–5 variables, 35/64 on 6–7 ✓. Core
  growth: a constraint with ≥ 2 outside variables gives ≤ 3ρ/4 < 1/2; one outside variable
  needs coefficient ±1 and the core part at the matching constant, and a nonconstant core part
  cuts the density to ≤ ρ/2 + 1/4 (counting z-pairs with both endpoints allowed, ≥ (ρ − 1/2)2^s)
  ✓. The chains 5/8 → 9/16 → 17/32 → 33/64, 9/16 → 17/32 → 33/64 and 35/64 → 67/128 → 131/256
  give the three dimension thresholds as stated ✓.
- Finishing: all constants recomputed exactly: 25/128 < c_t for t ≤ 8 (c_8 = 0.19638 versus
  0.19531); 45/256 ≤ c_9, c_10; 81/512 ≤ c_11, c_12; 85/512 ≤ c_11; 165/1024 = 0.161133 ≤
  c_12 = 0.161180 (tight but true). The thresholds where 400, 1440 and 2720 fall below c_t 2^n
  are n = 12, 14 and 15, exactly as used ✓. Singleton case: max of C(m,t)/2^m is c_t ✓. Two-member
  irreducible family impossible ✓. Three members: each coordinate in ≥ 2 members; the other
  family picks j from each private group and t − 2j from the common part ✓.

Independent checks (scratch scripts, not bundled):
- Exhaustive for parameter dimension d ≤ 4: every subset S of {0,1}^d of density > 5/8 that
  spans affinely, is cut out exactly by its {0,1}-valued affine functions of mean ≠ 1/2, and has
  no balanced coordinate: only the four 3-point sets in d = 2 occur, as (i) says.
- Random search (220 000 trials, d = 2..9, sparse ±1/±2 constraints) for irreducible slices
  above the (ii) thresholds: none; largest densities found 35/64 at d = 6, below 9/16. This is
  only a sanity check.

## 3. Edge cases and hypotheses

n < t gives empty families. Equality range n ≥ 2t − 1 matches the conjecture as stated by
Keevash–Sudakov (Alon–Lubetzky state the construction for n ≥ 2ℓ; both give the same value).
The induction uses only the upper bound at n − 1, valid for all n. A maximizing pair can be taken
inclusion-maximal and with both families nonempty.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Ahlswede–Cai–Zhang, Adv. Appl. Math. 10 (1989) 75–94 | the conjecture | scanned PDF behind the link opened; title page read |
| Keevash–Sudakov, JCTA 113 (2006) 1536–1542 | t = 2, deletion (Lemma 2.3), irreducible bounds (Lemma 2.1), concluding remark on small ℓ | PDF opened and read (§1, §2, §4) |
| Alon–Lubetzky, arXiv math/0608173 (Combinatorica 2009) | large-t result, ℓ0 unspecified | PDF opened; abstract, §1 and concluding remarks read |
| Melo–Winter, arXiv 1712.01763 (JCTA 164 (2019)) | context: 3/4 gap for subspace–cube intersections | arXiv abstract read |
| Groenland–Johnston, arXiv 1810.02729 | context: large intersection sizes are 2^{k−1}+2^i or 35·2^{k−6} | arXiv abstract read; consistent with the thresholds 9/16, 17/32, 33/64, 35/64 used here |

## 5. Prior work

Queries. arXiv API: `all:"uniformly cross intersecting"` (only Alon–Lubetzky), two further
queries timed out. Semantic Scholar citations of Alon–Lubetzky (10) and of Keevash–Sudakov (9):
fractional cross-intersecting families, disjoint pairs with restricted intersection,
hardness-of-approximation papers, a 2026 multicolour Turán paper; none treats ℓ = 3..12. Web:
"Ahlswede Cai Zhang conjecture … all t", "ℓ = 3" variants: only Alon–Lubetzky and
Keevash–Sudakov. Zenodo: `"uniformly cross intersecting"`, `"uniformly cross-intersecting"`,
`"0608173"`, `description:(Ahlswede AND Cai AND Zhang)`, `description:(Lubetzky AND
intersecting)`, `title:("cross-intersecting")` (4 records, none on this problem; one, 25029734,
concerns exact-one cross-intersection, relevant to Wave 34.5), and the three phrase queries
`"cross-intersecting"`, `"cross intersecting"`, `"Ahlswede"` (first 75 titles each): nothing on
P_t(n). ZENODO-OVERLAPS.md has no row for Wave 36.3. Classification NO-EARLIER-MATCH
(negative search). If correct, the entry is a genuine advance on a 1989 conjecture for ten
values of t.

## 6. Reproducibility

`python3 checks/cross_intersection_small.py` from the entry directory: exit 0, 0.23 s wall.
Output: three-set configuration counts 90, 346, …, 35440 (102080 total) and maxima
1, 10, 55 (t=9, n=9..11), 1, 11 (t=10), 1, 12, 78 (t=11), 1, 13, 91 (t=12), with 16 777 closures
for (12, 14). Code read: the three-set loop covers t ≤ n ≤ 4t − 4 and all a ≤ b ≤ c with
b ≥ 1 (two positive groups, symmetric WLOG) in exact integer arithmetic; the finite scan is a
Close-by-One closed-biclique enumeration over all subsets of size ≥ t, which is complete, and
asserts both the hard-coded value C(n,t) and the inequality actually needed. The computation is
THEOREM-CRITICAL for the three-member case and the finite ground sets listed; everything else
is by hand (MIXED). I added this split and the exact command to the file.

## 7. Changes made

- 7a60b87 [Wave 36.3] Add precise statement, credit lemma numbers and replay role
- [Wave 36.3] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Confidence is medium only because (ii) is an intricate case analysis that I checked by
hand and by random search, not exhaustively. Optional catalog credit text: "Ahlswede–Cai–Zhang
conjecture (1989); t = 2 by Keevash–Sudakov (JCTA 2006, Thm 1.2), sufficiently large t by
Alon–Lubetzky (Combinatorica 2009); deletion is Keevash–Sudakov Lemma 2.3." Rank 229 looks low
for a proof of ten open cases of a 1989 conjecture, if it survives expert reading; a Lean or
expert check of (ii) would justify moving it up.
