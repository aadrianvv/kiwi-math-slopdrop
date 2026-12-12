---
id: Wave 34.2
rank: 107
path: bijections-and-methods/wave-34-2-mellit-ulu-nu/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — identity asserted and computer-checked by Mellit (MO 475410) with an unwritten Yokonuma–Hecke proof idea; this proof follows that route (Yokonuma relations, Geck–Pfeiffer reduction) plus an explicit cell count
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The proof of |gU ∩ UL| = |gU ∩ N| in GL_n(F_q) is correct; its reduction lives in the Yokonuma–Hecke algebra (the route Mellit indicated), which the entry had described as avoiding Hecke methods, so the scope/credit line was corrected and Yokonuma and Geck–Pfeiffer credited.
---

## 1. Statement reviewed

For all q, n and g ∈ GL_n(F_q): #{(u,l,u') ∈ U×L×U : ulu' = g} = #{(m,u) ∈ N×U : mu = g}, i.e.
U̲L̲U̲ = N̲U̲ in C[G]. Source MO 475410 (Mellit 2024, fetched via API; no answers, no comments): the
identity is stated, checked by computer, and Mellit writes that it reformulates as an identity in
the centre of the Yokonuma–Hecke algebra where he thinks he has an unwritten proof; he asks for "a
combinatorial (bijective) or geometric proof". The entry proves the identity exactly as stated, but
not bijectively, and its reduction is carried out in e C[G] e = the Yokonuma–Hecke algebra. The
original text said it used "not Hecke characters or an unwritten identity" and the scope line said
"Alternate geometric proof only"; both now say plainly that the route is the Yokonuma–Hecke one
Mellit indicated. Added a Statement paragraph.

## 2. Correctness

Read in full. §1: T_a = q^{l(a)} e a e (checked |UaU| = q^{l}|U|); T_sT_a = T_{sa} for length increase;
quadratic relation with coefficient q of e (identity coefficient |UsU|/|U|² = q/|U|, UsU = (UsU)⁻¹);
invertibility of T_s via T_sT_{sts} = T_{ts}; C_N central (N conjugation-invariant, C_N h = |U|N̲h =
h C_N for h ∈ H); C_L = |U|T_{w0}² (using T_{w0} = |U| e w0 e and w0 e w0 = e_L) and T_{w0}² central;
f(h) = τ(Ch) is a trace on H. Geck–Pfeiffer moves: the three cases (equal length with l(sa) = l(a)∓1;
drop by 2 with the quadratic relation producing only strictly shorter terms) checked; minimal length
n − c, no repeated generator in a reduced word of a minimal element (merges never separate), tree
orientation flips connect all Coxeter words of an interval. τ(C T_a) = q^{l(a)}·coef_C(a⁻¹), so f ≡ 0
⇔ C = 0. §2: shape of aU for forward cyclic shift blocks (block upper triangular, free
above-diagonal blocks, k(k−1)/2 free entries per block); UL ⇔ trailing principal minors 1, and
blockwise for block upper triangular; UL count: each trailing minor is linear in its top-right
entry with cofactor ± product of subdiagonals; N count: det(tI−A) = t·det(tI−B) + (−1)^k det A
(the cofactor of the corner is upper triangular with diagonal −a_i), B upper Hessenberg, Krylov
basis independent of the last column, B^r e₁ an affine bijection of the last column ⇒ unique
companion polynomial. Both give q^{(k−1)(k−2)/2} if det = 1, else 0. No issues. Independent brute
force (not bundled): identity holds coset by coset for (n,q) = (3,2), (3,3), (4,2).

## 3. Edge cases and hypotheses

k = 1 blocks (fixed points), det ≠ 1 (both empty), n = 1 trivial. Torus labels are carried
through every Geck–Pfeiffer move, so the final cells include arbitrary diagonal parts — covered
by §2, which allows any nonzero a_i.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Mellit, MO 475410 | source | opened (SE API) |
| Geck–Kim–Pfeiffer, J. Algebra 229 (2000) 570–600 | minimal-length property for S_n (as recalled there) | Crossref metadata (title, volume, pages) only; not opened |
| Geck–Pfeiffer, Adv. Math. 102 (1993); GP book (2000) Thm 3.2.9, §8.2 (added) | primary source of the reduction | from memory and Crossref (book chapter metadata); not opened — flagged |
| Yokonuma, C. R. Acad. Sci. Paris 264 (1967) (added) | Yokonuma–Hecke presentation | not opened; the needed relations are re-proved in the entry |

The proof is self-contained apart from the Geck–Pfeiffer statement for S_n (every permutation is
reached from a minimal-length element of its class by simple conjugations with nonincreasing
length), which is a standard theorem.

## 5. Prior work

Queries: web '"ULU" "NU" unipotent matrices coset upper unitriangular Mellit proof finite field';
arXiv API abs:unipotent AND Yokonuma AND Mellit; all:"ULU=NU"; abs:"unipotent matrices" AND coset
AND unitriangular (no hits); au:Mellit (25 most recent titles scanned; 1905.10685 "Cell
decompositions of character varieties" and 2507.12454 grepped — no ULU/NU statement). No written
proof found. `NO-EARLIER-MATCH` for a written proof; the method is the one the source sketches.

## 6. Reproducibility

No computation in the proof; none bundled; baseline has no entry. Brute-force confirmation recorded
in the file as a remark.

## 7. Changes made

- f744f78 [Wave 34.2] Correct credit: proof runs in the Yokonuma-Hecke algebra; add statement and prior work (also adds the campaign header line)
- (this commit) [Wave 34.2] Add review report

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column replacement: "Written proof along the Yokonuma–Hecke
route Mellit indicated (MO 475410): Geck–Pfeiffer minimal-length reduction plus an explicit cell
count; not the requested bijection." Scope column replacement: "Mellit MO475410 finite-field
ULU=NU identity: Yokonuma–Hecke/Geck–Pfeiffer reduction and explicit count on minimal-length
cells." Rank 107 looks reasonable.
