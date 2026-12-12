---
id: Audit B8
rank: 61
path: partials/audit-b8-sumset-race-diameter-bounds/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — improves both sides of Fox–Kravitz–Zhang (EJC 2026) Thm 7, H+1 ≤ ν(H) ≪ H³
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The small-doubling/Kneser/Granville–Walker dichotomy correctly gives ν(H) ≫ H^{3/2} and the overlapped-layer construction gives ν(H) ≤ 24(H+1)²; the proof file gained a precise statement (the O(H²) half was only in a supporting file), a prior-work section and an accurate credit line.
---

## 1. Statement reviewed

$\nu(H)$ = least $N$ such that every sign vector in $\{\pm\}^H$ is realized as
$\mathrm{sgn}(|hA|-|hB|)$, $1\le h\le H$, by some $A,B\subseteq[0,N]\cap\mathbb Z$ — the definition of
Fox–Kravitz–Zhang (FKZ), EJC 33(1) (2026) #P1.56, §1.3 (opened; checked verbatim). Claim:
$H^{3/2}\ll\nu(H)\le24(H+1)^2$. FKZ Theorem 7: $H+1\le\nu(H)\ll H^3$; §4 asks for the asymptotics.
The upper bound is the theorem of `supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md` (exact values
$|hA|-|hB|=m_h$ with $A,B\subseteq[0,24(H+1)(K+1)]$, $K=\sum|m_h|$, $|A|,|B|=O(K+1+\sqrt{HK})$), applied
with $m_h=\pm1$. "Wave 14.6" in the catalog blurb refers to that supporting file; there is no separate entry.

## 2. Correctness

Read in full: PROOF.md, the quadratic construction, `root-race-affine-segments.md`,
`density-race-affine-entropy-addendum.md`, and the strip/anchor/grouping part of
`density-race-superlinear-lower.md`. Read for coherence: `density-race-log-free-audit.md` (Campos route).

- **Upper bound.** Second-difference identity $m_h=\sum_{r\ge h}(r-h+1)\gamma_r$; $\sum(r+1)\gamma_r=2m_1-m_2$;
  $2X=[0,2D]$; $jC_i=[0,jM]$ for $j\ge2$; layers $j\ge2$ union to $[2M,2hM]$; the two one-term layers
  differ only inside $M+(D,2D)=(4D,5D)$, below $2M=6D$ and above the base $[0,h]$ when $h\le D$; for
  $h>D$ all middle gaps (length $\le D-1$) are filled and $\gamma_r=0$ for $r\ge D$. Diameter $6D\le24(H+1)(K+1)$.
  All rechecked. In addition I ran a scratch brute force (not committed): for every sign vector with
  $H\le6$ the construction gives exactly $|hA|-|hB|=m_h$, max diameter 252 at $H=6$ (bound 1176).
- **Lower bound, small doubling.** LMS Theorem 1.4 (opened) is the *unrefined* count, no cardinality
  needed, case $m>(\log n)^2$: $|F_Y(m)|\le2^{(m+\beta)/2+2^{13}\alpha^{-2/3}m}$, $\beta=1$ in $\mathbb Z$; here
  $m=\lfloor\eta H\rfloor$, $n=N+1\approx cH^{3/2}$, so $\alpha\to\infty$. OK.
- **Large doubling.** Normalization preserves all $|hA|$; $|2U|\ge|2A|/3$; iterated Kneser with
  $J=\mathrm{stab}$ gives $|(R/2)(2U)|>(R/2)(L/6)\ge N\ge D$ unless full; central interval
  $[RD,(h-R)D]\subseteq hA$. Recomputed $R\approx12(c/\eta)\sqrt H$, $B\approx96(c^2/\eta)H$. OK.
- **Strip lemma.** $\le RD/B\le H/8$ large terms; anchor decomposition with padding by $0\in S$;
  Granville–Walker threshold $n\ge m-|T|+2$ (checked against the abstract: $N\ge b-\ell$ with
  $|A|=\ell+2$); semigroup gaps $<m^2=W$; $m(h-\ell)\ge12W$ needs $H\ge32m$, from $m\le B\le H/32$;
  equal slopes keep each $h_0$-group a single interval; per-residue fringe sets are upward closed mod
  $m$, hence one threshold per residue; group count $O(B/s)$ per residue, $O(B/m)$ in total. OK.
- **Affine pieces.** Spacings $L_{i+1}-L_i,\ U_{i+1}-U_i\ge mH/4\ge8W$; bad windows of $O(m)$ times
  each; between bad times clusters, fringes and cap status are fixed, so each strip count is affine;
  $O(B)$ pieces. OK.
- **Sign count.** $\le2(t+1)$ words per affine run (dense–dense), $\le1+t(t+1)/2$ against a fixed
  reference (line arrangement), AM–GM, $\exp(O(s\log(1+T/s)))$; three pair types sum to $<2^{T}$ after
  choosing $\eta$ then $c$. OK.

No error found. Confidence medium: the strip/affine-piece lemma is intricate and spread over three
supporting files, and only a single targeted read was done; the lower bound has no computational check.

## 3. Edge cases and hypotheses

Empty and singleton sets are in the small-doubling class. $|T|=2$ handled separately ($T=\{0,1\}$).
$S=\{0\}$ gives a constant defect. Strips disjoint for $h\ge2R$, true on the suffix. "H large" is used
throughout; the result is asymptotic, so this is harmless. The upper bound holds for all $H\ge1$.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| FKZ EJC 33 #P1.56 (arXiv:2506.05691) §1.3, Thms 6–7, §3–4 | definition, prior bounds, gadgets | opened and read |
| Liu–Mattos–Szabó arXiv:2407.04492v2 Thm 1.4 | count of small-sumset sets | opened and read (statement) |
| Campos arXiv:1811.05793 Thm 4.2 | alternative route | abstract only |
| Granville–Walker arXiv:2006.01041 Thm 1 | structure of $NT$ | abstract (threshold matches) |
| Kneser's theorem | covering radius | standard |

## 5. Prior work

Queries (arXiv API): `abs:"iterated sumsets"` (by date), `abs:Nathanson AND abs:sumset AND abs:sizes`,
`all:Kravitz AND all:sumset`; abstracts read for 2412.18598, 2505.11233, 2610.02216, 2611.07303,
2601.11490, 2609.01690; web search "Fox Kravitz Zhang relative sizes of iterated sumsets ν(H) diameter".
No later bound on $\nu(H)$. The upper bound is a modification of FKZ's own $\kappa(H)$ construction
(same gadgets, the $10H$ offset removed by letting the higher layers overlap), which FKZ did not
observe; the lower bound is new. Classification NEW-EXTENSION (both sides of FKZ Thm 7 improved).
GitHub search not reachable from this environment.

Header note: the old credit line said the source was "corrected ... fixing earlier mangled
arXiv:2407.04492 ID". 2407.04492 is the (correctly cited) Liu–Mattos–Szabó paper; the source's arXiv
id is 2506.05691. The new line says this explicitly. Original wording kept here for the record.

## 6. Reproducibility

Pure proof; no bundled computation. The scratch brute-force above was a reviewer sanity check only
and is not shipped.

## 7. Changes made

- 80b4401 [Audit B8] Add statement, prior-work section and accurate credit line
- 6649473 [Audit B8] Fix math markup in the added statement

## 8. Open gaps and coordinator requests

No gaps. `catalog.tsv` row Audit B8, credit column, replace with:
"Source Fox–Kravitz–Zhang, EJC 33 P1.56 (2026; arXiv:2506.05691), Thm 7: H+1 ≤ ν(H) ≪ H³. The O(H²) construction reuses their κ(H) gadgets without the 10H offset; the lower bound uses Kneser, Granville–Walker and Liu–Mattos–Szabó (arXiv:2407.04492). Exact exponent in [3/2, 2] remains open."
Catalog/RANKING blurb: replace "paired with the Wave 14.6 quadratic upper bound O(H^2)" by "paired with a quadratic upper bound O(H^2) (supporting construction)", since no Wave 14.6 entry exists.
Rank 61 looks reasonable.
