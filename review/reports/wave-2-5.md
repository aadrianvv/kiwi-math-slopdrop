---
id: Wave 2.5
rank: 46
path: results/graphs-and-algorithms/wave-2-5-curvature-counterexample-hypercube-blowups/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NO-EARLIER-MATCH — Cushing–Kamtue–Koolen–Liu–Münch–Peyerimhoff Conjecture 1.9 (Adv. Math. 2020); no refutation among citing works
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean's conjecture_1_9_counterexample_family is exactly the negation of Conjecture 1.9 for every Q_k[K_m], k≥5, m≥2; the exact k=5,m=2 value replays; edits add a precise statement, the paper's real title/journal, a corrected replay command and a prior-work section.
---

## 1. Statement reviewed

For $k\ge5$, $m\ge2$, $G=Q_k[K_m]$ (cube vertices blown up to $K_m$, fibres joined completely
along cube edges) is connected, $D=(k+1)m-1$-regular, of diameter $L=k$, and
$\min_x K^n_{G,x}(\infty)>1/D+1/L$ (normalized Laplacian $\frac1D\sum_{y\sim x}$). Source:
arXiv:1807.02384, *Rigidity of the Bonnet–Myers inequality for graphs with respect to Ollivier
Ricci curvature* (Adv. Math. 369 (2020) 107188), Conjecture 1.9 (and (10.8)): $\inf_x
K^n_{G,x}(\infty)\le1/D+1/L$ for finite connected $D$-regular graphs of diameter $L$ —
read in the PDF; normalized Laplacian convention checked (their (1.4)). The entry disproves it.

**Lean.** `KiwiLean.Wave2_5Local.conjecture_1_9_counterexample_family (hk : 5 ≤ k) (hm : 2 ≤ m)`:
`(graph k m).Connected ∧ IsRegularOfDegree ((k+1)*m-1) ∧ diam = k ∧ 1/d + 1/diam < ⨅ p,
curvature d p`, where `graph` is the blow-up (same fibre & distinct, or Hamming distance 1),
`curvature d p = sSup {c | ∀ f, c·GammaNorm ≤ Gamma2Norm}` and `GammaNorm/Gamma2Norm` are the
carré du champ operators of `L/d` — exactly $K^n_{G,x}(\infty)$. The Lean statement is the
entry's theorem; the badge text (exact radical value not formalized) is accurate. The 64-vertex
`Wave2_5.lean` module is a separate instance check.

## 2. Correctness

Basis `Lean`; not re-read line by line. Coherence checks done by hand: normalized curvature
$=2\lambda_{\min}(M)/D$ (scaling $\Gamma$ by $1/D$, $\Gamma_2$ by $1/D^2$); $k=5,m=2$: $D=11$,
$1/11+1/5=16/55$; 2×2 block $[[17/2,-5],[-1/2,2]]$, trace 21/2, det 29/2, smaller eigenvalue
$(21-\sqrt{209})/4$, so curvature $(21-\sqrt{209})/22\approx0.29742>0.29091$. Replay
eigenvalues $4/11$ (×4 = $k-1$, $\lambda=m$), $14/11$ (×5 = $k(m-1)$, $\lambda=(k+2)m/2$) match
the block description. Side claim $c\ge4/3$: limit $LK\to4/3+2/(3m)$, $L/D\to1/m$ rechecked. OK.

## 3. Edge cases and hypotheses

$k\le4$ excluded by the determinant sign; $m=1$ is the cube (equality case of the source).
The source requires finite, connected, regular: all hold.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| CKKLMP arXiv:1807.02384 | Conjecture 1.9, (10.8), Thm 10.6, normalization | opened and read |
| Cushing–Liu–Peyerimhoff arXiv:1606.01496 | local $\Gamma_2$ matrix (added) | opened, §2.3–2.4 located |

## 5. Prior work

Queries: Semantic Scholar list of the ~45 works citing 1807.02384 (titles scanned; full text
of 2612.15186, 2005.06704, 2405.04703, 2409.15667, 2410.21055 grepped for "Conjecture 1.9",
"Bakry", "counterexample": no hit on this conjecture); web search "counterexample conjecture
normalized Bakry-Émery curvature 1/D + 1/L regular graph diameter". No refutation or proof
found. GitHub not reachable. `NO-EARLIER-MATCH`.

## 6. Reproducibility

Lean closure: `formalization/KiwiLean/Wave2_5Closure.lean` exposes `wave2_5_ranked_closure` with the complete infinite-family quantifiers and actual normalized-curvature infimum. `formalization/replays/check-wave2-5.sh` rebuilds all five local modules from empty local oleans with warnings as errors and `--error=hasSorry`; all 33 axiom reports use only `propext`, `Classical.choice`, and `Quot.sound`. See `formalization/WAVE2-5-SCOPE.md`.

`python3 checks/05c-curvature-counterexample-replay.py` (from the entry folder): exit 0, 0.35 s,
last line `Normalized minimum: 21/22 - sqrt(209)/22 = 0.29741671387268365 ; conjectured upper
bound: 16/55` (matches baseline). Code read: builds $\Gamma_2$ by polarization with exact
rationals, Schur-complements the second sphere, checks all 11 leading minors of $M-TI$ with
$T=1/2+D/(2k)$ exactly. Role: SANITY-ONLY (Lean covers the family; certificate for the
instance value). The file's command path was wrong (missing `checks/`); fixed.
Supporting files `supporting/05*.md` (positive companion results for diameter 2 and amply
regular diameter 3) are outside the ranked claim and were not reviewed.

## 7. Changes made

- dd9ac5b [Wave 2.5] Add precise statement, full source reference and replay line
- 177c93a [Wave 2.5] Cite the standard local Gamma-2 matrix reduction

## 8. Open gaps and coordinator requests

None. `catalog.tsv` source column could carry the real title: "Cushing–Kamtue–Koolen–Liu–
Münch–Peyerimhoff, Rigidity of the Bonnet–Myers inequality … (arXiv:1807.02384; Adv. Math.
2020), Conjecture 1.9". Rank 46 looks reasonable.
