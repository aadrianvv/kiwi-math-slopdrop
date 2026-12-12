---
id: Wave 51.8
rank: 149
path: self-posed/wave-51-8-empty-simplex-second-dilate-minimum/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — refines the accepted MO 503275 answer (Bîsceanu 2026, Vol ≥ 1+h*_2+h*_{d−1}); box-point group standard (Stapledon IMRN 2016 §3, DKNS 2025)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: For empty lattice d-simplices with an interior lattice point in 2S, the bound Vol ≥ h*_2+h*_{d−1}+⌈(d−3)/2⌉ (sharp, d≥4) and the minimum volume ⌈(d+1)/2⌉ with a unique minimizer are correct; credit to the accepted MO answer and to the standard group method added; the improvement over the MO answer is modest (only for d≥6).
---

## 1. Statement reviewed

$d\ge3$, $S$ empty lattice $d$-simplex with $\mathrm{int}(2S)\cap\mathbb Z^d\ne\emptyset$, $\mathrm{Vol}_{\mathbb Z}=d!\,\mathrm{vol}$. Claims: (a) $\min\mathrm{Vol}_{\mathbb Z}(S)=\lceil(d+1)/2\rceil$, unique up to unimodular equivalence; (b) for $d\ge4$, $\mathrm{Vol}_{\mathbb Z}(S)\ge|2S\cap\mathbb Z^d|-\binom{d+2}2+|\mathrm{int}(2S)\cap\mathbb Z^d|+\lceil(d-3)/2\rceil$, sharp in every $d\ge4$. Source MO 503275 (Yromed, 30 Oct 2025), opened via SE API: asks for a better lower bound on the volume in terms of $n$ and $\#(2S\cap\mathbb Z^n)$. One answer (Bîsceanu, 19 Apr 2026, accepted): $n!\mathrm{vol}\ge1+c_2+c_{n-1}$ for $n\ge4$. The entry is correctly filed as self-posed; it states its relation to that answer. Conventions and the question added to the file; a Scope & Prior-Work Credit header line (missing) added.

## 2. Correctness

Read in full; checked: height bounds $2\le h(u)\le d-1$ for $u\ne0$; $h(-u)=|\mathrm{supp}\,u|-h(u)$; subadditivity of $h$; interior points of $2S$ ↔ full-support height-2 elements (a coefficient ≥1 would give a non-vertex lattice point of $S$, since $d+1\ge3$ coefficients are positive); $h^*_{d-1}=|\mathrm{int}(2S)\cap\mathbb Z^d|$ via inversion; the climbing argument (steps ≤2 from height 2 to $d-1$, intermediate heights in $\{3,\dots,d-2\}$, distinct multiples, disjoint from heights $0,2,d-1$ for $d\ge4$; for $d=4,5$ the extra term is 0). Minimum: coordinates multiples of $1/V$ ⇒ $2V\ge d+1$; numerator vector forced (all 1, or one 2); a coordinate $1/q$ ⇒ $g$ generates $G$; group determines the simplex up to unimodular maps. Construction recomputed by hand: $\det=q$; the generator's barycentric coordinates ($u_0=1/q$ or $2/q$) give the lattice point $(1,\dots,1)$ at height 2; heights $2k$ resp. $2k-\lfloor2k/q\rfloor$ strictly increasing from 2 to $d-1$. No error found.

## 3. Edge cases and hypotheses

$d=3$: heights 2 and $d-1$ coincide; bound (b) stated only for $d\ge4$; (a) gives 2 for $d=3$. $d=4$: $\{3,\dots,d-2\}$ empty, consistent with extra term 0. $(d-2)//2=\lceil(d-3)/2\rceil$ for all $d$ (used by the script).

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 503275 + answer 510439 (Bîsceanu) | $h^*_2$, $h^*_{d-1}$ identities; the bound being refined | opened (API), read |
| Doolittle–Katthän–Nill–Santos, FMS 13 (2025) e21, doi 10.1017/fms.2024.131 | group method (background) | Crossref metadata + arXiv abstract 2103.14925 |
| Stapledon, IMRN 2016 (arXiv:0904.3035) (added) | same box-point group for lattice-free simplices; $h^*$ inequalities (background) | opened PDF: abstract, Thm 1.1, (7), §3 setup |

## 5. Prior work

Queries. Zenodo API (newest, 25): `"empty simplices" AND dilation`, `"empty simplex" AND volume`, `"empty lattice simplices"`, `"empty lattice simplex"`, `Ehrhart AND "empty simplex"`, `"second dilate" AND simplex`, `Ehrhart AND simplex AND "interior lattice point" AND volume` (all 0); `"503275"` (1, unrelated); `"lattice simplices" AND Ehrhart AND volume` (1: He, local Ehrhart polynomials — unrelated); `Ehrhart AND empty AND simplex` (same He record). arXiv API (date-sorted): `abs:"empty simplices" AND abs:Ehrhart` (0), `abs:"empty simplices" AND abs:volume` (DKNS, Iglesias-Valiño–Santos 4-simplices classification, unrelated), `abs:Ehrhart AND abs:empty AND abs:simplices` (4, unrelated), `abs:"lower bound theorem" AND abs:Ehrhart` (Hibi et al. minimal volume with interior points $c>0$ — not applicable, here $c=0$; Hofscheier–Katthän–Nill spanning polytopes), `au:Stapledon AND abs:"additive number theory"` (IMRN 2016). Stapledon's inequalities (e.g. $a_1\le a_i$, (7)) are of a different shape; I did not find the entry's count of intermediate heights or the minimum-volume classification. Not checked exhaustively: the literature on lattice simplices of given degree/codegree (Batyrev–Nill, Haase–Nill–Payne, Batyrev–Hofscheier) — a specialist might know the minimum-volume statement (a) in another form; confidence on novelty therefore medium. Classification NEW-EXTENSION of the MO answer.

## 6. Reproducibility

`python3 self-posed/wave-51-8-empty-simplex-second-dilate-minimum/checks/check-empty-simplex-second-dilate.py` → exit 0, 0.36 s, expected line (matches baseline). Code read: checks the cyclic group heights and equality in (b) for $3\le d\le100$; it does not build the vertex matrix (checked by hand above). SANITY-ONLY. Replay section added.

## 7. Changes made

- a6780b6 [Wave 51.8] Credit the accepted MO answer and Stapledon; add conventions, scope line and replay

## 8. Open gaps and coordinator requests

None mathematical. `catalog.tsv` credit column suggestion: "Refines the accepted MO 503275 answer (Bîsceanu 2026: Vol ≥ 1+h*_2+h*_{d−1}) by ⌈(d−3)/2⌉−1 (d≥6), sharp; minimum volume ⌈(d+1)/2⌉ with unique minimizer. Box-point group method standard (Stapledon 2016; Doolittle–Katthän–Nill–Santos 2025)." Rank 149 is about right or slightly high for a small refinement.
