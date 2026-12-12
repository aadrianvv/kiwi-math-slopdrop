---
id: Wave 41.2
rank: 97
path: partials/wave-41-2-two-width-ferrers-all-color-profiles/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — Latin Tableau Conjecture for two-width shapes; extends Chow–Fan–Goemans–Vondrák (2003) Thm 3 / Lemma 5; uses Chow–Tiefenbruck (EJC 2025) Prop. 5 and Thm 14
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The flow-plus-detachment proof that every Ferrers shape with at most two row lengths has all dominance-feasible color profiles is correct; the closure, the F(k) formula and the two-valued-CDS case were already in Chow et al. (2003) and Chow–Tiefenbruck (2025) and are now credited, the new part being the general two-width case.
---

## 1. Statement reviewed

λ has B rows of length C+E and D rows of length C (B,C,D,E ≥ 1; rectangles treated separately).
F(k) = max number of cells covered by k colors in a proper coloring (rows and columns rainbow).
Claim: a nonincreasing q with Σq = |λ| is the color-multiplicity vector of a proper coloring iff
Σ_{i≤k} q_i ≤ F(k) for all k; hence a dominant coloring exists. Source MO 203962 (Chow, 2015;
opened via SE API, no answers; edits to 2025 point to Chow–Tiefenbruck): "Does a Ferrers diagram
always have a dominant proper coloring?" The entry answers it on the two-width class and says the
general question is open (filed under partials): accurate. In the literature this is the Latin
Tableau Conjecture restricted to two-width shapes.

## 2. Correctness

No Lean. Checked in full:
- Reduction to block counts (a_i, r_i, s_i): capacity constraints at the four clusters are
  necessary; sufficiency via cluster-by-cluster detachment: neighbor incidences split into
  bundles of exactly h (multiplicity invariant), color vertices of degree ≤ h, Kőnig h-edge
  coloring gives replica labels; invariant preserved; final graph simple with complete blocks and
  each color a matching. Correct.
- Two-resource flow: bounds l_i ≤ r_i ≤ U, h_i ≤ s_i ≤ V, r_i + s_i ≤ q_i, consistent because
  F(1) ≤ min(B+C, C+E, B+D) (three vertex covers); the four cut families give exactly the five
  displayed conditions, including min(U, q_i − h_i) = min(U, q_i) (since U ≤ B) and the joint cut.
- Each condition from the prefix hypothesis via the stop-loss identity and the cover bounds
  F(k) ≤ Ck + R, Bk + S, Uk + (T − R), Vk + (T − S), (U+V)k + A. Correct.
- Dominance: F concave (min of affine cut functions), differences realize F. Closed form: the
  formula's terms are the six first-rows/first-columns corner cuts plus two further valid cuts,
  so it equals F(k).
No issue found.

## 3. Edge cases and hypotheses

Rectangles (one row length) handled by the one-pair detachment. Recomputed: over all
1 ≤ B,C,D,E ≤ 12 the CDS has 2 distinct values for 18850 shapes and 3–5 values for 1886
(e.g. (3,7,6,3): (9^4,8,7^3,4,3)); the bundled constructor (proof's own algorithm) produced and
verified dominant colorings for all 80 shapes with block sizes ≤ 6 whose CDS has ≥ 3 values
(ad hoc run, not bundled).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 203962 | source | opened (SE API: body with edits, comments) |
| Chow–Fan–Goemans–Vondrák, Adv. Appl. Math. 31 (2003) 334–358 (wide.pdf) | Thm 3 (wide two-width, conjugate type), Prop. 12 (Folkman–Fulkerson); (added) Lemma 5 | opened, §6–7 read |
| Chow–Tiefenbruck, EJC 32(2) (2025) #P2.48, arXiv:2408.04086 | LTC, first four parts; (added) Prop. 5 closure, Prop. 3, Thm 14 corner formula | opened, §1–3 read |
| Bahmanian, *Amalgamations and Detachments of Graphs and Hypergraphs* (Auburn thesis) | detachment background | record page opened (title/abstract) |
| (checked, not cited) Daugherty et al., arXiv:2610.29291 (Oct 2026) | Latin (conjugate-type) classes | abstract and theorem list read; does not contain this result |

## 5. Prior work

Queries: arXiv API `abs:"Latin tableau"`, `abs:"Latin tableaux"`, `abs:"wide partition"`,
`abs:"chromatic difference sequence"`, `abs:"Ferrers" AND abs:"edge coloring"`, `abs:"Young
diagram" AND abs:"proper coloring" AND abs:"row"`, `abs:"Ferrers diagram" AND abs:colouring AND
abs:dominan*`, `abs:"Ferrers board" AND abs:color*`; read the MO edit history and the CT and
CFGV papers. Findings: (1) the all-profile form is equivalent to dominance by CT Prop. 5;
(2) F(k)'s formula is CT Thm 14; (3) by CFGV Lemma 5 (chain condition trivial with ≤ 2 CDS values)
the dominant coloring was already available for two-width shapes whose CDS has ≤ 2 distinct values
(≈ 91% of small shapes) — this generalizes the CFGV Thm 3 route beyond wide shapes, but was not
stated anywhere I found; (4) no paper proves the conjecture for all two-width shapes. The
entry's scope line credited Thm 3 and CT's four parts but not (1)–(3); now credited.
NEW-EXTENSION.

## 6. Reproducibility

From the entry directory: `python3 checks/ferrers_two_width_construct.py` exit 0, 0.02 s, five
shapes with dominant profiles and verified colorings (matches baseline last line);
`python3 checks/ferrers_two_width_profiles.py` exit 0, 0.17 s, "direct enumeration confirms 411
color profiles on all tested boards with area≤12" (matches baseline). Code read: the constructor
implements the proof's flow and detachment and asserts properness and type; the profile check
compares with exhaustive colorings using F from all vertex cuts (independent of the closed form).
SANITY-ONLY. Added replay commands and expected output to the proof.

## 7. Changes made

- 7641bda [Wave 41.2] Credit Chow-Tiefenbruck Prop. 5 / Thm 14, Chow et al. Lemma 5, add replay
- fca2fa2 [Wave 41.2] Clarify the Lemma 5 route and the share of two-valued CDS shapes
- (this commit) [Wave 41.2] Add review report

## 8. Open gaps and coordinator requests

No gaps. Shared-file request — `catalog.tsv` credit column: "Latin Tableau Conjecture for
two-width shapes. Credits Chow et al. 2003 (Thm 3, wide two-width; Lemma 5 already gives the
two-valued-CDS case) and Chow–Tiefenbruck 2025 (first four parts; Prop. 5 closure, so all-profile
⇔ dominant; Thm 14 corner formula for F(k)). New: all two-width shapes via two-resource flow and
detachment." Rank 97 is reasonable for a clean special case of a named conjecture.
