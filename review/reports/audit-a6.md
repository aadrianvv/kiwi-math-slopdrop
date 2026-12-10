---
id: Audit A6
rank: 27
path: partials/audit-a6-triangle-free-eventual-unimodality/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED-AFTER-REPAIR
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: JPP 2023/25, OPT 2003 and Kwan–Pham 2026 (structure/large deviations, used as inputs); MO question open
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 2
open_gaps: 0
confidence: medium
depends_on: none (external: Kwan–Pham arXiv:2610.10233 Cor. 1.2(2), unrefereed preprint; OPT 2003 Cor. 32 and main theorem; JPP arXiv:2312.09202 Thm 1.11; triangle containers + removal lemma)
summary: Eight overlapping regimes, each proving the sign of a_m − (m+1) or of F_{m+1} − F_m along every sequence, correctly give strict unimodality with mode ⌊n²/8⌋ for all large n; two steps repaired (Lipschitz bound for the critical rate function; central-window error now derived from the container argument instead of unverifiable EKR lemma constants).
---

## 1. Statement reviewed

MO 435881 (quoted verbatim in the file; labelled graphs per the asker's comment): for each n,
f(n,e) is unimodal in e. **Theorem:** there is n₀ such that for all n ≥ n₀,
F_0 < … < F_{m*} > F_{m*+1} > … > F_M > 0 = F_{M+1} = …, with M = ⌊n²/4⌋ and
m* = ⌊M/2⌋ = ⌊n²/8⌋. n₀ is not effective; n < n₀ is not addressed. Small n do **not** have mode
⌊n²/8⌋ (n = 4, 5, 6, 7 have modes 3, 4, 5, 7 versus 2, 3, 4, 6), so the "mode ⌊n²/8⌋" part is
genuinely asymptotic; the small sequences are (weakly) unimodal.

## 2. Proof read (by regime; numbering as in the revised file)

- **Layer identity** (m+1)F_{m+1} = F_m a_m and two-step identity a_m a_{m+1} = E_m[Σ A(G+e)]:
  derived by double counting; brute-forced for n ≤ 7. OK.
- **R1 sparse** (§0.1, from sign-regimes §1): wedge injection, E W/N ≤ 9c₀² + o(1) < 1/3 for
  c₀ < 1/(3√3), induction with γ = 2/3. Recomputed constants. OK.
- **R2 critical** (§1): loss bound A(G+uv) ≥ A(G) − 1 − deg u − deg v (checked; brute-forced),
  Jensen, the "no sustained descent" argument with L = ⌊δ²n^{3/2}/(8C)⌋ (drop ≤ δn²/4 < δn²),
  p_{j+1}/p_j = a_j/(N−j) ≤ 5δ, versus Kwan–Pham Cor. 1.2(2) (opened: for G(n,m), 2mn^{−3/2} → c,
  rate Ψ_Unif(K₃,c,0) = min{∫W log W + (c²/3) t(W)}; with c = 2b this is Φ(b)/b, matching the
  entry). **Issue:** the Lipschitz step used approximate minimizers "with error ≤ 1", which only
  gives Φ(b′) ≤ Φ(b) + 1 + K|b−b′|. **Repair:** uniform bounds on entropy and triangle density hold
  for all ε-minimizers, ε ≤ 1; let ε → 0 (written out). Uniformity in m via continuity +
  subsequences: OK.
- **R3 defect band** (§0.2, from sign-regimes §2): OPT Cor. 32 (opened in the authors'
  preprint: deleting ≤ m e^{−8(1+o(1))m²/n³} edges makes almost all graphs bipartite for
  n^{3/2} ≪ m ≤ t₃). Unbalanced-cut union bound, conflict graph H (E ≤ nr, Δ ≤ 2n), extension
  inequality, P(U ⊆ I) ≤ (2k/V)^{|U|}, exponential-moment bound e^{o(n)}, tail e^{−3n+o(n)},
  2^n fiber multiplicity. All rechecked; kE/V² = O(δm²/n³) → 0 and (2k/V)(E/n) = o(n). OK.
- **R4 threshold** (§0.3): JPP Thm 1.11 (opened, v2 and LaTeX source for (1.5)–(1.6)). Computed
  q₀ = n^{−1/2−c²/2+o(1)}, λ³n²q₀ → 0, λ³μ → 0, so q₂ ≈ q₀ and defect max degree
  o(√(n/log n)); 2mΔ_D = o(n²) non-addable crossing pairs. Range (13/56, 1/2)·n^{3/2}√log n. OK.
- **R5** (§0.4): OPT 1-statement + union bound 2^n(1−ε′)^m; bipartite ⇒ crossing non-edges
  addable. OK.
- **R6 dense left** (§2): containers (exp(o(n²)), ≤ ηn³ triangles) + removal; Mantel-type cut
  e(H)+e(H[B]) ≤ Δ(n−Δ) ≤ M (verified); high-degree rectangle bound; low-degree matching/cover
  encoding vs (1−p²)^{Ω(tn)}; mode-conditioning cost P+1; connectivity overcount (xb+ya−2xy ≥ ns/12
  verified); 2^n/binom(n,n/2) = O(√n). Difference identity (2) re-derived; E_m d = O(1) via
  (0.6)^d domination. OK.
- **R7 central** (§0.5, from exact-mode §2): limits θ_even ≈ 0.7216, θ_odd ≈ 0.4713 (recomputed;
  in (0,1)); parity analysis of M − 2m − 1 re-derived for M even/odd (note M is even whenever n
  is odd). **Issue:** the needed error bound (exact-mode (1), O(2^{M+n}e^{−cn^{5/8}})) rests on
  lemma-level constants of Erdős–Kleitman–Rothschild 1976, which I could not open (renyi.hu
  returned 403). **Repair (new §2′):** §2's container argument extends verbatim to
  m ≤ M/2 + 2n log n with one extra factor binom(M,⌊M/2⌋)/binom(M,m) = e^{O(log²n)}, giving
  F_m = ½U_m(1+O(e^{−cn})) throughout the window; this is what §0.5 now uses.
- **R8 right tail** (§0.6): Lovász–Kruskal–Katona step re-derived. Added the observation that the
  hypothesis F_m ≤ binom(2m,m) propagates upward, so it suffices at one point m₀ in the window,
  where (2′) gives it; the EKR total-count bound (classical, qualitative) remains an alternative.
- **Stitching** (§3): written out as a compactness argument over the limits of m/n^{3/2},
  m/(n^{3/2}√log n), m/n², (m − M/2)/(n log n); every limit point is covered with overlaps
  c₀ vs c, 13/56 < √3/4 < 1/2, 0.1 < 1/8, σ ∈ (−2,2) vs σ < −1, σ > 1/2. OK.

## 3. Edge cases and hypotheses

Parity of n and of M handled (both parities of M occur only for n even). The m = M endpoint:
F_M > 0 = F_{M+1}. Strictness holds in every regime. "Sufficiently large n" is ineffective
(compactness, OPT/JPP/Kwan–Pham o(1) terms, removal lemma). Labelled graphs throughout.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Kwan–Pham, arXiv:2610.10233v2, Thm 1.1(2), Cor. 1.2(2) | R2 rate function | opened and read (statement); unrefereed 2026 preprint |
| Osthus–Prömel–Taraz, Combinatorica 23 (2003); preprint Cor. 32 and main theorem | R3, R5 | opened authors' preprint (PostScript text extraction); numbering is the preprint's |
| Jenssen–Perkins–Potukuchi, arXiv:2312.09202v2, Thm 1.11, (1.1)–(1.6) | R4 | opened (PDF and LaTeX source) |
| Balogh–Morris–Samotij, JAMS 28 (2015), Thm 2.2 (containers); Saxton–Thomason | R6, §2′ | BMS opened (statement list); standard |
| Triangle removal lemma | R6 | standard |
| Lovász form of Kruskal–Katona | R8 | standard (statement re-derived) |
| Erdős–Kleitman–Rothschild 1976, Lemmas 1–8 | exact-mode (1) | could not access (HTTP 403); no longer relied on |
| BMSW, arXiv:1307.5967 | dense-bridge.md alternative | not checked; not used |
| MO 435881 | question | opened via StackExchange API (body + comments) |

## 5. Prior work

Queries: arXiv API (`abs:"triangle-free" AND abs:unimodal`; `"triangle-free" AND "log-concave"`;
`"triangle-free graphs" AND "number of edges" AND enumerat`; `"triangle-free" AND unimodality`:
no hits), web search (number of triangle-free graphs with m edges unimodal), MO question (no
answers), Left to Solve record (open; reduction only), OEIS A213434/A006785. No eventual
unimodality result found. Classification NO-EARLIER-MATCH, with heavy, now precisely cited,
reliance on JPP, OPT, Kwan–Pham and containers. GitHub repository comparison not repeated (GitHub
MCP unavailable).

## 6. Reproducibility

No computation is used by the proof (computation_role SANITY-ONLY). Added
`checks/check_a6_identities.py`: brute force n ≤ 7 (totals match OEIS A213434) checking the layer
identity, the two-step identity and the loss bound; exact integer check of identity (2) and of
the U-mode ⌊n²/8⌋ for 6 ≤ n ≤ 30 (all m) and n = 40, 47, …, 131 (|m − m*| ≤ 2n), both parities.
Run: PASS, ≈ 40 s CPU / 1.5 min wall; output hash in `checks/REPLAY.md`. Status ⬜ → ⚙️.

## 7. Changes made

- 3a4223c [Audit A6] Make the proof self-contained: statement, regimes and stitching
- 1d6b4fb [Audit A6] Repair the Lipschitz step and the central-window error bound
- 9fd5a38 [Audit A6] Credit every external input with theorem numbers
- 70897f5 [Audit A6] Add sanity checks of the exact identities and the U-mode

## 8. Open gaps and coordinator requests

No open gaps in the eventual statement; the all-n conjecture remains open (as the entry says).
Both repairs (§1 Lipschitz step, new §2′) need the independent second read. The R2 regime
depends on an unrefereed 2026 preprint (Kwan–Pham); if its Cor. 1.2(2) changed, R2 would need
another input. Requested shared-file updates:

- `catalog.tsv` status column for Audit A6: `⬜` → `⚙️`.
- `catalog.tsv` credit column for Audit A6:

> Credits Jenssen–Perkins–Potukuchi (arXiv:2312.09202, Thm 1.11) for the threshold window, Osthus–Prömel–Taraz (2003; Cor. 32 and main theorem) for near-bipartiteness and bipartiteness, Kwan–Pham (arXiv:2610.10233, Cor. 1.2(2), preprint) for the critical-scale rate function, and triangle containers with the removal lemma for the dense range; bundles supporting/TRIANGLE-FREE-EXACT-MODE.md for the central comparison. Scoped to sufficiently large labelled n (ineffective n₀); arbitrary finite n remains open.
