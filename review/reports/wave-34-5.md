---
id: Wave 34.5
rank: 234
path: self-posed/wave-34-5-cross-one-extremizers/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — maximizers are Alon–Lubetzky's extremal family (5) at ℓ = 1 (proved there only for ℓ ≥ ℓ0); bound is Frankl–Rödl
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The classification of product-maximizing exact-one cross-intersecting pairs, the sharp 3/4 containment threshold and the count are correct (count and threshold rechecked exhaustively to n = 7); the four types are Alon–Lubetzky's conjectured extremal family at ℓ = 1, now credited.
---

## 1. Statement reviewed

Families 𝒜, ℬ ⊆ 2^[n], both nonempty, with |A ∩ B| = 1 for all cross pairs. Then |𝒜||ℬ| ≤ 2^{n−1};
equality holds exactly for the four core types (c = 1..4) with every other coordinate a fresh
free bit on one side and 0 on the other; any pair with product > (3/4)2^{n−1} is contained in a
maximizer, and 3/4 is sharp for n ≥ 3; the number of labelled ordered maximizers is
n2^{n−1} + 2C(n,2)2^{n−2} + 6C(n,3)2^{n−3} + 6C(n,4)2^{n−4}.

Self-posed follow-up to MO 516995 (posted 18 Nov 2026; question text and comments read through
the Stack Exchange API; no answers), which asks for a characterisation of such pairs, "or maybe
only those … maximal". The file says clearly it classifies product maximizers, not all
inclusion-maximal pairs, and that the size question MO 518056 (answered 22 Nov 2026 by
A. Kulikov with an F₂ dimension argument) is not counted. Catalog and RANKING wording match. No
Lean badge.

## 2. Correctness

Read in full. §1: affine hulls with p + q ≤ n − 1 (orthogonality, a₀ ∉ U); product > 3/4 forces
p + q = n − 1 and each density > 3/4; an affine function with ≥ 2 nonzero coefficients is binary
on ≤ 3/4 of the cube (four values r, r+s, r+t, r+s+t) ✓; hence every coordinate is a constant or
a literal and the hulls can be filled to full cubes, keeping all cross products equal to 1 ✓.
§2: Σ_i a_i b_i ≡ 1 with each product 1, a half-cube or a quarter-cube indicator (A- and
B-variables are independent); the four decompositions 1, ½+½, ½+¼+¼, 4×¼ and their analysis ✓;
an inactive coordinate has one side identically 0 and carries ≤ 1 variable; counting n − 1
variables forces c − 1 active variables and a fresh variable at each inactive coordinate ✓.
Sharpness example (three singletons against the whole 3-set) and the affine-span argument that
it extends to no maximizer ✓. §3 count: 1, 2, 6, 6 realizations per core ✓.

Independent check (scratch script, not bundled): closed-biclique enumeration of the
compatibility graph on all subsets for n ≤ 7. The number of closed pairs of product 2^{n−1} is
1, 6, 30, 134, 540, 1992, 6832, equal to the formula for n = 1..7. No closed pair has product strictly
between (3/4)2^{n−1} and 2^{n−1}. Closed pairs of product exactly (3/4)2^{n−1} exist for n = 3..7
(2, 60, 630, 4310, 23100), which confirms sharpness (closed pairs extend to nothing).

## 3. Edge cases and hypotheses

n = 1, 2 (only types with c ≤ n; formula omits larger cores) ✓. Both families nonempty is
assumed, as needed. Sharpness is claimed only for n ≥ 3; for n ≤ 2 there is no pair at 3/4 that is
not in a maximizer (scan: 0).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Alon–Lubetzky, arXiv math/0608173 (Combinatorica 29 (2009)) | product bound eq. (1); the extremal family (5) of Thm 1.1; §7 question | PDF opened; §1 and §7 read; family (5) specialised to ℓ = 1 by hand: κ = 1, τ = 0 → type 1; κ = 1, τ = 1 and κ = 2, τ = 0 → type 2; κ = 2, τ = 1 → type 3; κ = 2, τ = 2 → type 4 |
| Frankl–Rödl, Trans. AMS 300 (1987) (added, via Alon–Lubetzky) | origin of P_ℓ(n) ≤ 2^{n−1} | attribution as stated in Alon–Lubetzky §1; original not opened |
| Melo–Winter, arXiv 1712.01763, JCTA 164 (2019) 60–71, Thm 3.1 | 3/4 gap | PDF opened; Thm 3.1 read (second largest size 2^k − 2^{k−2}) |
| MO 516995, MO 518056 | source question, size question | read via the Stack Exchange API |

## 5. Prior work

Queries. Web: exact-one cross-intersecting families with product 2^{n−1} and equality
characterisation (Alon–Lubetzky; Füredi–Gyárfás–Király on 1-cross-intersecting set pair systems,
which is a different quantity). Semantic Scholar citations of Alon–Lubetzky (listed in the
Wave 36.3 report): none treats ℓ = 1 maximizers. Zenodo: `"516995"`, `"518056"`, `"1-meet"`,
`title:("cross-exact-one")` (0); `"exact-one"` (40, one relevant); `title:("cross-intersecting")`
(4, one relevant). The relevant record is Z. He, *Exact-one cross-intersecting set families:
rectangular partitions and saturation*, Zenodo 10.5281/zenodo.25029734, v1.0, created
2026-12-10T02:24:41 UTC. I downloaded and read the PDF (7 pages). It answers the same MO question
in a different direction: it describes all pairs by rectangle partitions of the index table,
generates all inclusion-maximal pairs by two exact-cover systems, and proves the product bound
2^{n−1} in an appendix. It explicitly does not classify maximizers ("This use of the product bound
does not classify the saturated pairs"), and has no stability statement or count. So it is not a
same-theorem match, and I suggest no overlap notice. The shared ingredient, the product bound, is
classical.
ZENODO-OVERLAPS.md has no row for Wave 34.5.

Classification NEW-EXTENSION: the four types are the Alon–Lubetzky extremal family at ℓ = 1, which
they prove characterises the maximizers only for ℓ ≥ ℓ0, and their §7 asks whether it holds for all
ℓ. The entry proves this for ℓ = 1, which is a short argument, and adds the sharp 3/4 stability and
the count. The old file credited Alon–Lubetzky only for "prototypes" and did not say that the
classification is their family. The scope line and a new "Prior work and what is new" section now
say this.

## 6. Reproducibility

`python3 checks/cross_one_extremizers.py` from the entry directory: exit 0, 0.06 s. Output
"1 1 / 2 6 / 3 30 / 4 134 labelled ordered extremal pairs; sharp containment test passed". It
enumerates every family 𝒜 on n ≤ 4 points with its full compatible family, and compares the
maximizers with the generated list and the > 3/4 pairs with containment. SANITY-ONLY, because the proof
is by hand. Replay note added to the file.

## 7. Changes made

- a859883 [Wave 34.5] Credit Alon-Lubetzky extremal family and Frankl-Rodl bound; add prior-work section
- [Wave 34.5] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Requested `catalog.tsv` credit column (replacement text): "Product bound: Frankl–Rödl
(eq. (1) of Alon–Lubetzky 2006). The four maximizer types are Alon–Lubetzky's extremal family (5)
at l=1, proved there only for l ≥ l0; 3/4 gap: Melo–Winter 2019 Thm 3.1. New: proof of the l=1
classification, sharp 3/4 stability and count." Scope column can stay. Rank 234 is about right;
if anything it is slightly high, because the classification is the ℓ = 1 case of a published
structural statement and the proof is short. The Zenodo note 25029734 (10 Dec 2026, 02:24 UTC)
is on the same MO question but proves a different theorem; no notice suggested.
