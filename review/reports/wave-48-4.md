---
id: Wave 48.4
rank: 229
path: partials/wave-48-4-dense-unlabelled-graphs-components/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: Wright's unlabelled (n,q) asymptotics (Acta Math. 1971) and connectedness papers (1972–75, full texts not opened)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: In the dense range the number of unlabelled (n,m) graphs with b components is binom(M,m)/N!·(1+O(e^{−cN})), N = n−b+1, uniformly in b, with an explicit largest-component hierarchy c(N,m)+c(N−1,m−1)+O(T_0e^{−2dN+O(log N)}); the estimates check out; Wright's classical work is now credited.
---

## 1. Statement reviewed

U(n,m,b) = unlabelled simple graphs, n vertices, m edges, b components; N = n−b+1, M = C(N,2),
p = m/M ∈ [η,1−η], d = −log(1−p), T_0 = C(M,m)/N!. Claims, as N → ∞ uniformly in b ≥ 1:
(i) U = T_0(1+O_η(e^{−c_ηN})); (ii) for b ≥ 2, U = c(N,m)+c(N−1,m−1)+E with 0 ≤ E ≤ T_0e^{−2dN+O(log N)};
(iii) for fixed J, U = Σ_{k<J} Σ_R c(N−k, m−e(R)) + O(T_0e^{−JdN+O(log N)}), R over isolate-free
unlabelled graphs of excess k with ≤ b−1 components. Plus the classical exact Burnside/multiset formula.
Source MO 452500 (tony, 10 Aug 2023; read via the Stack Exchange API with Stanley's answer and all
comments) asks for a general formula or bounds; the entry is correctly labelled a partial answer
(dense regime only; the exact formula is classical and said to be). No Lean badge.

## 2. Correctness

Read in full: the building-block estimate, the far range, the near range and the hierarchy.
- Building block: moved pairs ≥ C(t,2) − C(t−j,2) − j/2 = j(t − j/2 − 1) ≥ j(t−2)/2 ✓;
  q^s+(1−q)^s ≤ (q²+(1−q)²)^{s/2} (ℓ^s ≤ ℓ² norm) ✓; ≤ t^j permutations moving j points ✓;
  P(e(G) = u) = Ω(1/t) at the mean ✓; connected unlabelled: identity term = labelled connected count,
  nonidentity ≤ all-graph nonidentity ✓.
- Far range k ≥ H log N: Σ C(s_i,2) ≤ (max s_i)/2 · Σ(s_i−1) = (N−k)(N−1)/2 ✓; C(C,m)/C(M,m) ≤
  (1−p)^{M−C} (avoidance probability, product of factors (M−m−i)/(M−i)) ✓; ≤ 2^N profiles; relative
  factor 2^N N!(1−p)^{k(N−1)/2} ≤ exp(N log N(1 − dH/2) + O(N)), negligible for H > 2/d_min ✓.
- Near range: unique giant, residual ≤ 2k vertices, ≤ 2k² edges, e^{O(k²)} types ✓; decomposition
  unique so U is exactly Σ_R c(N−k, m−e(R)) ✓; giant density p(1+O(k/N)) stays in [η/2,1−η/2] ✓;
  falling-factorial identity ✓ (also asserted in the check); log estimate −dkN + O(k² + k log N) ✓
  (F ~ kN, F²/M = O(k²)). k = 1 residual is only K₂, k = 2 residuals P₃, K₃, 2K₂ ✓.
- c(N−1,m−1)/T_0 ≍ N p(1−p)^{N−2}, so the k = 1 term is genuinely of order e^{−dN+O(log N)} and the
  "almost every non-giant graph is giant + K₂" sentence follows ✓.
No issue found. The text is compressed (e.g. the far-range bound is stated per profile and the
uniformity in b rests on "fixed effective size N"), but each step is correct.

## 3. Edge cases and hypotheses

b = 1: (i) is Wright's theorem plus almost-sure connectivity; (ii) needs b ≥ 2 (K₂ residual), and
2K₂ needs b ≥ 3, as stated. Uniformity in b holds because all estimates depend on N only.
η < 1/2 fixed; constants depend on η.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Stanley, MO answer 452579 | labelled identity, credit | read |
| Wright, Acta Math. 126 (1971) 1–9 | context (wider range for all graphs); proof is self-contained | metadata (Crossref); not opened |
| Wright, Proc. AMS 35 (1972); Bull. AMS 79 (1973); JLMS (2) 11 (1975) 13–16 (added) | credit: connectedness of unlabelled (n,q) graphs | abstracts via OpenAlex (1972, 1973); AMS/Wiley full texts blocked (HTTP 403) |
| Wright, Proc. LMS (3) 20 (1970) 558–572; Aldi–Tan, Involve 12 (2019) 1081–1098 (added) | credit: vertex-only expansions | Aldi–Tan PDF opened (§§1, 4.1); Wright 1970 via Aldi–Tan's description |
| OEIS A201922 (added, from Gessel's comment) | context | opened |

## 5. Prior work

MO thread: question, Stanley's answer, all comments (Gessel → A201922). Zenodo: `"452500"` (2,
unrelated), `unlabelled AND graphs AND components AND edges AND asymptotic` (1, unrelated),
`unlabeled AND graphs AND "connected components" AND edges AND dense` (0), `"non-isomorphic graphs" AND
components AND edges` (1, unrelated), `unlabelled AND graphs AND components` (9; one, Z. He 25035421,
created 2026-12-10 06:24 UTC, is on entropy of sparse unlabelled graphs — not this result). arXiv:
`abs:unlabelled AND abs:connected AND abs:edges` (20, none relevant), `abs:unlabeled AND abs:components
AND abs:enumeration` (3, none), `all:"unlabelled graphs" AND all:components` (12; Aldi–Tan the only
relevant one). Crossref author search "E. M. Wright" + unlabelled graphs listed the Wright papers above;
web searches (3). OEIS: A201922 (nodes × components, no edges).
Classification NO-EARLIER-MATCH, with a caveat: Wright's 1972–1975 papers on the probability that an
unlabelled (n,q) graph is connected very likely contain the b = 1/b = 2 leading behaviour
(disconnected ≈ giant plus an isolated vertex) at least in part of the dense range; I could read only
their abstracts. The uniform-in-b edge-refined hierarchy was not found anywhere. The proof file's
novelty note did not credit Wright at all; credit added.

## 6. Reproducibility

`python3 checks/check-dense-components.py` from a scratch directory: exit 0, 0.1 s, output
`209 unlabelled graphs checked by canonical labelling and multiset counts; 43 correction strata; 765
exact ratio checks.` (matches the baseline). Code read: genuine canonical enumeration for n ≤ 6 and
exact integer identities; SANITY-ONLY (the asymptotic claims are not tested, nor need they be).
Reproducibility section added to the proof file.

## 7. Changes made

- 69247fa [Wave 48.4] Add prior-work credits (Wright, Aldi-Tan) and reproducibility note
- b934742 [Wave 48.4] Correct page ranges in added citations
- e396c18 [Wave 48.4] Make the Wright 1970 / Aldi-Tan credit precise
- (this commit) [Wave 48.4] Add review report (also rewords one credit sentence)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` credit column (currently empty): "Exact formula is classical Burnside plus multiset transform; unlabelled (n,q) asymptotics and connectedness: Wright (Acta Math. 1971; Proc. AMS 1972; J. London Math. Soc. 1975); vertex-only expansions: Wright (1970), Aldi–Tan (2019). Retained scope: dense, uniform-in-b largest-component hierarchy."
- If someone can open Wright, J. London Math. Soc. (2) 11 (1975) 13–16 and Bull. AMS 79 (1973), check whether the b = 2 case of (ii) is stated there; if so the b = 2 leading term is KNOWN-RESULT.
- Rank 229 is reasonable; if anything slightly high given that the structure is classical in spirit.
