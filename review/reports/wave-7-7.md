---
id: Wave 7.7
rank: 258
path: partials/wave-7-7-graded-poset-matching-gaps-real-roots/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — question is Stembridge 2007 §7 / Ferroni–Higashitani §6; only the 6-element crown is in Cao–Fu (arXiv 2610.40496, Oct 2026)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The descent formula (1) and the upper-half-plane transfer argument correctly prove real-rootedness of the order-polytope h*-polynomial for layered posets with a global matching of omitted consecutive-level pairs; (1) matches brute force on 400 random members and real-rootedness holds on 115 larger ones.
---

## 1. Statement reviewed

P has levels L_1, …, L_h (h ≥ 2), |L_1|, |L_h| ≥ 2 and internal levels of size ≥ 3. Every pair at
consecutive levels is comparable except those in matchings M_i, whose union is a matching. Every pair
two or more levels apart is comparable, and there are no comparabilities within a level. Theorem:
h*(O(P); t) has only real, negative zeros. For h = 2 this covers every matching deletion from
K_{a,b}, a, b ≥ 2.

Source: Liu–Xin–Zhang, arXiv 2412.07164 (10 Dec 2024), Open Problem 1.3 (PDF read): "For any
graded poset P, prove that the h*-polynomial h*(x;P) is real-rooted", attributed there to
Ferroni–Higashitani §6 and Stembridge §7. I checked Stembridge's §7 question 1 in his preprint, and
it is the same question. The entry proves a special family, and it shows the family is graded.
Header, catalog and RANKING all say the general question is open. The catalog phrase "including linked
nonuniform junctions" has no counterpart in the file; I read it as "several levels, unequal widths"
and propose clearer wording in §8. No Lean badge.

## 2. Correctness

Read in full.
- Graded claim: each gap of two levels has a middle element, because the middle level has ≥ 3
  elements and each endpoint excludes at most one; covers join consecutive levels only ✓.
- Formula (1): at most one omitted pair is inverted at each boundary, the inverted pair is adjacent,
  and the pinning construction is reversible. I did not re-derive every step of the bijection.
  Instead I compared (1) with a brute-force descent enumeration over all linear extensions
  (natural labelling by level) for 400 random members, heights 2–5, up to 16 elements: all equal
  (e.g. K_{3,3} minus a perfect matching gives 1+11t+24t²+11t³+t⁴).
- Change of variable: for Im z > 0, w = √(−z) has Re w > 0 > Im w, and x = 1/w − w has Im x > 0 ✓.
  By γ-expansion, P_j(x) = A_j(z)/w^{j−1} = Σ(−1)^l γ_l x^{j−1−2l}, a real monic polynomial of
  parity j − 1 ✓. Negative reals map monotonically onto ℝ, so Eulerian interlacing gives
  g_j = x + c − Σβ/(x − r) with β > 0 ✓.
- Normalisation: each term carries w^{N−h}·(−1)^{|S|}·Πk_i·ΠP_{n_i−d_i}; no A_0 appears
  (n_i − d_i ≥ 1) ✓. The F/G recursion encodes d_i correctly ✓. Nonvanishing of F_i and G_i, using
  Im a ≤ 0 for a = k/R ✓.
- Transfer identity: F_i/G_i = g − c/(g − a) with c = g² − g_m g, checked algebraically ✓.
- Recurrence: P_{j+1} = ((j+1)xP_j − (x²+4)P_j')/2 follows from A_{j+1} = (1+jz)A_j + z(1−z)A_j'.
  I re-derived 2c = (x²+4)g' − xg and the pole contributions β(2x² − xr + 4)/(x−r)². The pair sum
  is 2(2x⁴ + 4x² + 4r²)/(x² − r²)² ✓, and the linear part gives 4, so c ≥ 2 on the real axis ✓.
- Q_λ = P_{m−2}((g − λ)² − c) has m − 1 real zeros: one per gap of g = λ, plus one at each end,
  with the end signs checked ✓. Hence g ± s is never real in the upper half-plane. Continuity from
  x = iY (c bounded, g ≈ x) gives |Im s| < Im g ✓.
- Matrix step: for the complex symmetric M, Im(v*Mv) = v*(Im M)v, and Im M is positive definite ✓.
  Conclusion H(z) ≠ 0 off the real axis, nonnegative coefficients and H(0) = 1 ✓.

Numerical confirmation (scratch scripts): real-rootedness of (1) by exact Sturm counts on squarefree
parts for 115 random members (h = 2..8, widths to 12, up to 65 elements). All pass; 45 have a
repeated root, e.g. widths (7,8,4,7,9,3,9) with matching sizes (7,0,2,5,1,1) give a double root.
The theorem does not claim simple roots, so this is consistent. A first test that counted only distinct
roots reported that case as a failure, which was wrong; I note it for anyone repeating the check.

## 3. Edge cases and hypotheses

n_1 = 2 gives g_2 = x ✓. An empty matching at a boundary (k = 0) is allowed ✓. The internal width
must be ≥ 3, used both for gradedness and for P_{m−2} to be defined. The file says that
shared-endpoint omissions and arbitrary consecutive-level incomparabilities are not covered.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Liu–Xin–Zhang, arXiv 2412.07164, Open Problem 1.3 | the question | PDF read (§1) |
| Stembridge, Trans. AMS 359 (2007), §7 (added) | origin of the question | author's preprint PDF read (§1, §7) |
| Stanley's descent formula; Eulerian interlacing; γ-positivity of A_j | black boxes | classical; statements checked against the use |
| Haglund–Visontai, Eur. J. Combin. 33 (2012) 477–487 (DOI in file) | the recurrence A_{j+1} = (1+jz)A_j + z(1−z)A_j' | Crossref metadata only; the recurrence is classical and I re-derived its use |
| Chasse–Grabarek–Visontai, arXiv 1405.1638 | context (Turán expressions) | arXiv abstract read |
| Cao–Fu, arXiv 2610.40496v2 | crown = cycle convention; overlap at the 6-crown | PDF read (§1 definition) |
| Braun–Jal, arXiv 2607.00922 | context (snake posets) | abstract read |
| Gasharov, JCTA 82 (1998) (added) | unimodality for graded rank ≤ 2 | abstract as reported by a search tool; paper not opened |
| Lundström–Saud Maia Leite, arXiv 2504.05123 | crown conjecture 5.18 | PDF searched; no matching-gap family |

## 5. Prior work

Queries. arXiv API: `abs:"order polytopes" AND abs:"real-rooted"` (2609.17250, 2607.00922,
2412.07164). Other API queries hit 503 errors or timeouts, and I used arxiv.org/abs pages for the
specific papers. Web: real-rooted h* of the complete bipartite poset minus a matching / "standard
example" (Cao–Fu, Braun–Jal, Ferroni–Higashitani survey); Gasharov's 1998 paper (unimodality only).
Zenodo: `description:("order polytope") AND description:("real-rooted")` (1 record: Z. He 24959052,
8 Dec 2026, on face polynomials of crown order polytopes, a different polynomial and poset);
`title:("order polytope")`, `title:("order polytopes")` (unrelated);
`description:("graded poset") AND description:("real-rooted")` (unrelated);
`description:("Neggers")` (unrelated); `"2412.07164"`,
`description:("matching") AND description:("order polytope")`,
`description:("h*-polynomial") AND description:("graded")`,
`description:("Eulerian") AND description:("order polytope")` (0). ZENODO-OVERLAPS.md has no row
for Wave 7.7.

Classification NO-EARLIER-MATCH (negative search). The only member of the family I found in the
literature is K_{3,3} minus a perfect matching = the 6-crown of Cao–Fu (29 Oct 2026); larger
K_{n,n} minus a perfect matching is not their crown, as the file correctly warns. Unimodality and
symmetry for these posets are known in general (Reiner–Welker, Brändén); real-rootedness is the
new part. The file now says this.

## 6. Reproducibility

No bundled computation, and the proof needs none (⬜). My scratch checks are described in §2, and a
short paragraph listing them is in the file.

## 7. Changes made

- b38bda1 [Wave 7.7] Credit the origin of the question and known unimodality; state what is new
- [Wave 7.7] Add review report (this file)

## 8. Open gaps and coordinator requests

None open. Requested `catalog.tsv` / `RANKING.md` result text (replacement for "Proved
real-rootedness for unbounded layered matching-gap families, including linked nonuniform
junctions."): "Proved real-rootedness for layered posets of any height whose consecutive levels are
complete except for omitted pairs forming one global matching (end levels of size at least 2,
internal levels at least 3), including every matching deletion from a complete bipartite poset."
Rank 258 looks low for a real-rootedness theorem on an infinite, unbounded-height graded family
with a non-trivial analytic proof. Something near the other Neggers–Stanley-type partials would be
more consistent.
