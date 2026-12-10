---
id: Wave 2.6
rank: 27
path: partials/wave-2-6-helly-five-all-dimensions/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NEW-EXTENSION — extends Averkov et al. 2017 (k≤4 all d) and Chestnut–Hildebrand–Zenklusen 2018 (d=2, k=5) to k=5 in all d≥3
replay: ADDED-PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: Averkov et al. Thm 2 (recurrence), Thm 5 (c(Z^d,4)=2^(d+1)), Lemma 9; supporting files 06 and 06h of the same entry
summary: c(Z^d,5) = 2, 7, 18, 2^(d+1)+5 (d≥4) is correct: the parity/XOR upper bound, the d=3 refinement, the 37-vertex d=4 witness and the opposite-orthant lift all check; d=1,2 are prior.
---

## 1. Statement reviewed

Definitions as in Averkov, González Merino, Henze, Paschke, Weltge (arXiv:1602.07839,
opened; Adv. Appl. Math. 89 (2017)): $c(S,k)$ = least $t$ such that whenever finitely many
convex sets have exactly $k$ common points of $S$, some $\le t$ of them do;
$g(S,k)=\max|\mathrm{vert}P|$ over lattice polytopes with exactly $k$ nonvertex lattice
points. (Note: the fifth author is M. Henze, not Schymura.) Claim:
$g(\mathbb Z^d,5)=c(\mathbb Z^d,5)=2,7,18$ for $d=1,2,3$ and $2^{d+1}+5$ for $d\ge4$.
Via Theorem 2 (5) and Theorem 5, $c(\mathbb Z^d,5)=\max\{2^{d+1}-1,g_d(5)\}$ for $d\ge2$.

## 2. Proof read

**Upper bound $g_d(5)\le2^{d+1}+5$ (06).**
1. Same-parity vertex pairs have midpoints in $X$; class size $s$ gives $\ge2s-3$ distinct
   midpoints, so $s\le4$. OK.
2. Size-4 class ⇒ parallelogram, $X$ = Varignon parallelogram + centre, vertices recovered
   from $X$ ⇒ at most one size-4 class; opposite side midpoints congruent mod 2 ⇒ $h\le3$.
   OK (recomputed $(b+d-a-c)/2=b-c\in2\mathbb Z^d$).
3. Size-3 class has parity = XOR of a noncollinear midpoint triple of $X$. OK.
4. **$h\le2$ paragraph (the earlier audit's tightening) — re-checked, correct.** XORs of
   three elements of $\{p,q\}$ lie in $\{p,q\}$, so ≤2 classes of size 3. A size-4 class
   forces exactly three parities: I recomputed in coordinates ($a=0,c=x,d=y,b=x+y$) that
   any coincidence of parity among centre $(x+y)/2$ and adjacent side midpoints $x/2,y/2$
   yields a sixth lattice midpoint $(x+y)/4$, $x/2+y/4$ or $x/4+y/2$, not in $X$. So surplus
   ≤2.
5. $h=3$: XOR set $\subseteq\{p,q,s,p+q+s\}$, plus one extra for a size-4 class: ≤5. OK.
6. $h=4$, affine rank ≤2: the four parities are an affine plane over $\mathbb F_2$, closed
   under 3-term XOR; no size-4 class: ≤4. OK.
7. $h=4$, rank 3: one repeated parity $a\equiv b$, $c=(a+b)/2\in X$ with a new parity,
   $d,e$ off line $ab$; ≤4 distinct-parity signatures + $p_d,p_e$ ($\{a,b,c\}$ collinear
   excluded) = 6; class $r$ has ≤1 vertex (on-line: new collinear point of $X$; off-line:
   $\{(u+a)/2,(u+b)/2\}=\{d,e\}$ with the forced order). Net ≤5. OK.
8. $h=5$: no collinear triple (lattice convexity of $X$: a vertex of $P$ cannot be a convex
   combination of other points of $P$); two vertices in the class of $w\in X$ force a
   parallelogram through $w$; at most one zero-XOR 4-subset ⇒ unique parallelogram; its
   four classes ≤2, fifth ≤1; triple XORs lie in the 3-flat spanned by the parities (8
   points, 5 used) ⇒ ≤3 classes of size 3; no parallelogram ⇒ ≤10−5. OK.

**$d=3$ bound $g_3(5)\le18$ (06h).** $h\le3$: a same-parity triple in $X$ is collinear and
then $X$ is 5 collinear points; otherwise multiplicities 2,2,1 and the case split
(re-checked including the renaming case $(a+b)/2=s$, $(d+e)/2\in\{a,b\}$) makes $X$ planar with
a midpoint among its five points ⇒ $Q$ has ≤4 vertices ⇒ Averkov Lemma 9 gives
$2(8-4)+4(4-2)=16$ (planar) or $2(8-2)+2(2-1)=14$ (collinear). Lemma 9 opened and its
hypotheses ($Q\ne\emptyset$, $h(\mathbb Z^3)=8$, $h(S')=4$ or 2) checked. $h=4$: planar ⇒16;
else the only affine dependence is on $\{a,b,c\}$, capacities $1+2+1+1$ on $X$'s classes
(class of $c$: pairs collinear with $c$, three vertices would be collinear) and ≤3 on the
other four ⇒17. $h=5$ ⇒ ≤18. OK.

**$d=4$ witness (06).** 37 generators; extremality arguments re-read (Y unique maximizer
of a coordinate; ±1 vectors via the face $x_j=x_k=-1$; G via faces $x_k=-1$, $x_i+x_j=2$);
lattice points: coordinates in $[-1,2]$, sum 1, case analysis complete. OK; also verified
by two independent exact computations.

**Lift (PROOF.md).** $Q_\pm$: 16 lattice points each, all vertices; weight table checked
(script in scratch: every $e_i$ uniquely maximizes the stated weight on $Q_\pm$); selected
P-vertices disjoint. Layers: lattice $z\in\{0,1\}^r\cup\{-1,0\}^r$; sections $Q_\pm$ or $P$;
exposure of nonzero $z$ by $(1,\dots,-1/(2r))$ recomputed ($|z|$ vs $\le\#0/(2r)<1$);
P-vertices remain vertices since each lies in at most one $Q$. Count
$37+32(2^r-1)=2^{d+1}+5$ recomputed. I added one sentence justifying the layer structure
(no lattice layer mixes $1$ and $-1$) — exposition.

**Recurrence.** $c(\mathbb Z^3,5)=\max(15,18)=18$; $d\ge4$: $\max(2^{d+1}-1,2^{d+1}+5)$. OK.

## 3. Edge cases and hypotheses

- $d=1$: $g(\mathbb Z,k)=2$, $c=2$ (also noted in Averkov et al., proof of Thm 3).
- $d=2$: the general bound gives 13 (not sharp); the value 7 is imported (prior).
- Lower-dimensional $P$ or $X$: the upper bound never assumes full dimension.
- Theorem 2 (5) requires $0<k\le|S|$; fine. Theorem 5 requires $n\ge2$; used only for $d\ge2$.
- Lattice choice $H=\{\sum x_i=1\}\cong\mathbb Z^4$ (drop last coordinate) is unimodular.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Averkov–González Merino–Henze–Paschke–Weltge, arXiv:1602.07839 | Def. 1, $g(S,k)$, Thm 2 (5), Thm 5, Lemma 9, Fig. 3 | opened; statements read in full |
| Chestnut–Hildebrand–Zenklusen, arXiv:1512.07126 (SIAM J. DM 32 (2018)) | $c(2,5)=7$ (prior credit) | opened; Lemma 5.2 and §5 read |
| Aliev–Bassett–De Loera–Louveaux, arXiv:1405.2480 | origin of the notion (credit) | abstract/authors via arXiv API |
| zbMATH | journal data for the two main papers | web query |

## 5. Prior work

Queries: arXiv API (abs "quantitative Helly", all "quantitative Doignon",
"Doignon-Bell-Scarf"), web search for exact $c(\mathbb Z^3,5)$ / $k=5$ values, zbMATH
lookups. Found: Averkov et al. (k≤4 all d; $d=2$, $k\le30$), Chestnut et al. ($c(2,5)=7$
by hand), the 2020 boxes paper (arXiv:2008.06013, different question). No determination
for $d\ge3$. Which values are prior: **2** (d=1, elementary/Averkov), **7** (d=2: Chestnut
et al. Lemma 5.2 + Averkov Fig. 3). **18** and $2^{d+1}+5$ are not found in the
literature. The entry's original credit line named only Averkov Fig. 3 for $d=2$; I added
Chestnut–Hildebrand–Zenklusen. Classification NEW-EXTENSION.

## 6. Reproducibility

Computation role: MIXED.
- `06h-Helly-five-dimension-three-replay.py`: **THEOREM-CRITICAL** (only proof that the
  18-point polytope has exactly those 5 nonvertex lattice points). Read: exact integers;
  all planes through three generators that support the set (complete facet list in 3D);
  full bounding box (48 points); vertex exposure by summed tight normals. Coverage
  complete; no floating point. Ran: PASS (<1 s).
- `06-Helly-five-replay.py`: exact certificate duplicating the hand proof for $d=4$;
  box $\{-1..2\}^5\cap\{\sum=1\}$ is complete (all generator coordinates lie in $[-1,2]$).
  SANITY-ONLY. PASS.
- `06-find-width-lift.py`: exploratory, for the failed cube route of 06b; not used. PASS
  (reproduces "best common old vertices: 2").
- Added `independent_lift_replay.py` (written from the statements, not the scripts):
  qhull proposes facets, each inequality re-derived and validated exactly, so a missed
  facet can only cause failure; nonvertex points certified as midpoints. Checks d=3, P,
  $Q_\pm$, lifts d=5 (69 vertices) and d=6 (133 vertices), each with exactly five
  nonvertex lattice points. PASS, ~17 s.
- Added `checks/REPLAY.md` with roles, commands and verbatim output; marked 06b as
  superseded (note at its top).

## 7. Changes made

- 7ea6bdc [Wave 2.6] Add precise statement, proof map and lift details
- e6a4c25 [Wave 2.6] Credit Chestnut-Hildebrand-Zenklusen for d=2 and add Prior work
- 1bf882f [Wave 2.6] Label script roles, add independent lift replay and REPLAY.md
- (this report) [Wave 2.6] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. Requested catalog.tsv `credit_and_scope_notes` for Wave 2.6:

> c(Z^2,5)=7 is due to Chestnut–Hildebrand–Zenklusen (SIAM J. DM 2018, Lemma 5.2) and Averkov et al. (2017, Fig. 3); d=1 is elementary; the recurrence and c(Z^d,4)=2^(d+1) are Averkov et al. Thms. 2 and 5. Retained scope: the exact k=5 values for d≥3 (18 for d=3, 2^(d+1)+5 for d≥4); other k unclaimed.

Optionally the catalog `source` column could read "Averkov, González Merino, Henze,
Paschke, Weltge (2016 preprint; Adv. Appl. Math. 2017)". The ⚙️ status stays (the d=3
lower bound is a theorem-critical exact certificate).
