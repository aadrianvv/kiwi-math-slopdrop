---
id: Wave 36.5
rank: 15
path: results/discrete-geometry-and-tilings/wave-36-5-permutohedron-optimal-euclidean-distortion/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — n=4 case formalized in Lean (open-math-agents batch PR #171999); ingredients Durbin–Stuart 1951, Caputo–Liggett–Richthammer 2010
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Caputo–Liggett–Richthammer theorem, or the self-contained path induction in the file)
summary: The weighted Poincaré certificate with rates i(n−i) gives c_2(S_n, adjacent transpositions)=sqrt(3n(n−1)/(2(n+1))) for all n with uniqueness up to similarity; the argument is correct and only exposition and credit were added.
---

## 1. Statement reviewed

For $n\ge2$ let $\Gamma_n$ be the Cayley graph of $S_n$ for the adjacent transpositions
(right action on positions), with shortest-path metric $d(g,h)=\mathrm{inv}(g^{-1}h)$.
For injective $f:S_n\to\mathcal H$ (any real Hilbert space),
$\mathrm{dist}(f)=\mathrm{Lip}(f)\,\mathrm{Lip}(f^{-1})$ and $c_2(\Gamma_n)=\min_f\mathrm{dist}(f)$.
Claim: (a) $c_2(\Gamma_n)=\sqrt{3n(n-1)/(2(n+1))}$; (b) the standard permutohedron map
$\iota(g)=(g^{-1}(1),\dots,g^{-1}(n))$ attains it; (c) every optimal $f$ equals
$t+\lambda\Phi(\iota-\tfrac{n+1}{2}\mathbf 1)$ with $\Phi$ a linear isometry of the
sum-zero hyperplane into $\mathcal H$, $\lambda>0$.
MO 467768 Q1 (read through the Stack Exchange API) asks exactly whether the permutohedron
is a minimal-distortion embedding of this Cayley graph's graph metric into Euclidean space,
"possibly" under a symmetry requirement. The theorem answers the unrestricted (stronger)
version; "graph metric" = path metric of $\Gamma_n$, "optimal" = least bi-Lipschitz
distortion, matching the question.

## 2. Proof read

1. *Orbit-map conventions, left invariance.* OK. Left multiplication permutes coordinates
   (an isometry) and preserves $d$; reduces to pairs $(e,h)$.
2. *$S/2=\sum_{\text{inv}}(j-i)$.* OK. Recomputed the swap identity: swapping inverted
   adjacent values $x>y$ lowers $S$ by $2(x-y)$; bubble sort removes each inversion once;
   $S(\pi)=S(\pi^{-1})$. Added the one-line computation to the file.
3. *$S/2=k+T_2+T_3$ and $\sum_v\binom{d(v)}2=T_2+3T_3$.* OK. Checked by hand: a triple whose
   extreme pair is inverted has 2 or 3 inversion edges; otherwise at most 1. Each pair of
   edges sharing a vertex lies in a unique triple.
4. *Bound $S/2\ge 2k/3+2k^2/(3n)\ge 2(n+1)k^2/(3n(n-1))$, equality only for $w_0$.* OK;
   recomputed algebra; second inequality uses $k\le N=n(n-1)/2$, strict unless $k=N$.
   Converting to Spearman/Kendall gives exactly $\rho\le1-(1-\tau)^2/2$.
5. *Path spectrum $\{j(j+1)\}$ for $w_x=x(n-x)$.* OK. Recomputed the $x^j$ coefficient:
   $2\binom j2+2j=j(j+1)$; $w_0=w_n=0$ removes boundary terms; eigenvalues distinct; the
   eigenvector for 2 is $x-(n+1)/2$ (antisymmetry argument added).
6. *Interchange gap $=2$.* OK via Caputo–Liggett–Richthammer (hypotheses: positive rates on
   a connected graph — met). The file's elementary induction is also correct, but the
   induction hypothesis must be the statement for **arbitrary** positive path weights,
   since deleting the last edge leaves weights $i(n-i)$, $i\le n-2$, which are not of the
   form $i(n-1-i)$. The original text said "for a weighted path" without making this
   explicit; I made it explicit (exposition, not a repair). Strictness step recomputed:
   variance after extension is $\sum\psi^2+\frac{n-1}n\psi(n-1)^2$. Endpoint non-vanishing
   uses $w_i>0$. Base case $n=2$ OK.
7. *Eigenspace of 2 inside $U$.* The file asserted it; I added the one-line argument
   (expand each $\phi_a$ in the path eigenbasis; distinct eigenvalues).
8. *Hilbert Poincaré and the $w_0$ pairing.* OK. Normalisation: $\mathcal E=\frac12\sum w_iE|\Delta_i|^2$,
   gap 2 gives $4\,\mathrm{Var}\le\sum_i w_iE|\Delta_i|^2\le\sum_i i(n-i)=n(n^2-1)/6$
   (recomputed the sum). $(N^2)/(n(n^2-1)/6)=3n(n-1)/(2(n+1))$ recomputed.
9. *Equality case.* OK. Equality forces all edges of length 1, every coordinate in the gap
   eigenspace, hence $f-\bar f=\sum_a h_a v_{g^{-1}(a)}$, $\|h_a-h_b\|=1$, centred Gram
   $(I-J/n)/2$ (recomputed: $\|h_a\|^2=(n-1)/(2n)$, $\langle h_a,h_b\rangle=-1/(2n)$), so the
   map is $2^{-1/2}\times$ an isometry of the sum-zero hyperplane. Converse direction trivial.

Recomputation: hand algebra for every displayed identity; scripts below.

## 3. Edge cases and hypotheses

- $n=2$: value 1 (single edge), uniqueness trivial; the file's base case. $n=3$: $3/2$,
  agreeing with the classical optimal Euclidean distortion of the 6-cycle
  $\Gamma_3=C_6$ (regular hexagon: $3\sin(\pi/6)=3/2$). $n=4$: $\sqrt{18/5}=\sqrt2\cdot3/\sqrt5$, matching
  the Left to Solve formal statement.
- Non-injective $f$ has infinite distortion; nonexpansive normalisation is WLOG.
- Infinite-dimensional $\mathcal H$: the image spans a finite-dimensional subspace; fine.
- The minimum defining $c_2$ is attained (compactness of normalised Gram matrices); not
  needed for the lower bound, needed only to speak of "optimal" maps, which $\iota$ is.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Caputo–Liggett–Richthammer, JAMS 23 (2010), arXiv:0906.1238 | interchange gap = random-walk gap on a weighted graph | abstract read; the file also gives a self-contained induction for paths, which I checked line by line |
| Durbin–Stuart, JRSS B 13 (1951) 303–309 | credit only (inequality proved in the file) | original not accessible; form $\rho\le1-(1-\tau)^2/2$ confirmed from Schreyer–Paulin–Trutschnig arXiv:1502.04620, eq. (4), opened |
| Jolissaint–Valette, arXiv:1110.0909 | method credit (Poincaré + displacement) | opened, abstract and §1 read |
| Handjani–Jungreis 1996 | credit (Aldous for trees) | not opened; mentioned only as prior, with that caveat in the file |
| MO 467768 | question wording | opened via Stack Exchange API (0 answers) |
| Left to Solve mo-467768; GitHub PRs #125142, #171999 (open-math-agents) | prior n=4 formalization | pages fetched (web), Lean file not inspected |

## 5. Prior work

Queries: web/arXiv searches "Euclidean distortion Cayley graph symmetric group adjacent
transpositions permutohedron", "Kendall tau metric Euclidean distortion Poincaré",
"least distortion permutahedron weak order Bruhat interchange spectral gap"; arXiv API
lookups; MO API; Left to Solve page; GitHub PR pages for the open-math-agents repository
(web fetch; the GitHub API was not enabled for this repository in this session).
Closest: Jolissaint–Valette's spectral-gap/displacement bound (not sharp for $\Gamma_n$);
arXiv:2512.09226 ($L_1$/$L_2$ embeddings of $S_n$ for the cycle+transposition generators,
different question); the n=4 Lean formalization (merged Dec 2, 2026). Nothing found states
the all-$n$ value or the uniqueness. Classification NO-EARLIER-MATCH (with the $n=4$
value independently formalized by others and all ingredients credited).

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave36_5Closure.lean` now packages the literal finite-pair product-of-maxima distortion, exact standard-orbit attainment, the universal injective-embedding lower bound, and both directions of optimal-map uniqueness up to similarity. `formalization/replays/check-wave36-5.sh` rebuilds all thirteen local modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 66 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE36-5-SCOPE.md`.

Computation role: SANITY-ONLY (the proof is purely mathematical).
- `checks/permutohedron_distortion.py` (bundled): exact inversion-inequality test $n\le9$,
  symbolic path coefficient. Coverage: all permutations for $n\le9$ — a test, not a proof.
  Ran: PASS, 2.4 s.
- Added `checks/weighted_gap_certificate.py` (independent implementation): weighted
  interchange Laplacian on all of $S_n$, gap 2 with multiplicity $n-1$, eigenspace = span of
  $v_{g^{-1}(a)}$, certificate $L_w-L_{w_0}\succeq0$ with kernel dimension $n$, exact
  brute-force permutohedron distortion. $n\le6$: PASS, 3 s. Also ran the same spectral
  checks for $n=7$ in a scratch copy: PASS (~4 min).
- Added `checks/REPLAY.md` with commands and verbatim output.

## 7. Changes made

- a50e2d8 [Wave 36.5] Add precise statement, notation and missing proof details
- f0775cc [Wave 36.5] Credit prior ingredients and correct the Lean PR reference
- 878099a [Wave 36.5] Add independent gap/certificate check and REPLAY.md
- (this report) [Wave 36.5] Add first-read review report

## 8. Open gaps and coordinator requests

No open gaps. Requested shared-file edit (catalog.tsv, `credit_and_scope_notes` for Wave 36.5):

> The n=4 value was formalized in Lean in the public open-math-agents repository (PR #125142 opened Nov 29, 2026, closed; merged in batch PR #171999 on Dec 2, 2026). Durbin–Stuart (1951) inequality and Caputo–Liggett–Richthammer (2010) interchange gap are prior ingredients. Retained scope: arbitrary n and uniqueness up to similarity.

(The current text "Prior Lean PR #125142 … proves n=4" is inaccurate: that PR was closed
unmerged.) No RANKING.md change needed.
