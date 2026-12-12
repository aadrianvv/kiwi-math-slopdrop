---
id: Wave 49.7
rank: 252
path: partials/wave-49-7-distinguishing-index-extremal-core/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — Kalinowski–Pilśniak, Discrete Math. 345 (2022) 112905, Conjecture 5.1 (open); no follow-up found
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The finite-motif reduction of the eventual connected extremal problem is sound, and for d = δ = 2 the bundled search (reproduced by an independent labelled enumeration) gives τ = 5, σ = 10 with a unique bad motif, proving the connected form of Conjecture 5.1 for d = δ = 2, n ≥ 216000; the literal (possibly disconnected) conjecture fails at d = δ = 2 by the source's own Theorem 1.3.
---

## 1. Statement reviewed

Source (PDF read, §5): g(n,d,δ) = max size of an admissible graph of order n, minimum degree ≥ δ,
D' > d; Conjecture 5.1: g = binom(n − dδ − 1, 2) + δ(dδ + 1) for n ≥ dδ + δ + 1, and
K_δ + (K_{n−dδ−δ−1} ∪ \bar K_{dδ+1}) is the unique connected extremal graph. Entry: (i) for fixed
d, δ ≥ 2 and n ≥ 1000(c+1)^3, c = d^δ + 1, the connected extremal value is binom(n − τ, 2) + σ,
with all extremal graphs described, where τ, σ come from a finite catalogue of "bad motifs";
(ii) for d = δ = 2, τ = 5, σ = 10, so the connected extremal value is binom(n−5, 2) + 10 with the
conjectured unique extremizer, for n ≥ 216000; (iii) the literal g (admissible graphs need not be
connected) violates the formula at d = δ = 2, n ≥ 9, via K_{n−3} ⊔ K_3 (from the source's
Theorem 1.3; I checked binom(n−3,2) + 3 − binom(n−5,2) − 10 = 2n − 16 > 0 for n ≥ 9). The scope
line, catalog and ranking ("exact eventual connected extremal value … evaluated at d=delta=2. Not a
full solution") are accurate. No Lean entry.

## 2. Correctness

Read in full. Capping: for t_A ≥ δ + 1, d^{t_A} ≥ c ≥ |A|, so any equality pattern of words on A
is realizable and badness does not depend on t_A beyond δ + 1 ✓. Minimum bad motifs have
|A| > d^{t_A} for every class (moving a small class into the core: the remaining motif is valid —
degrees kept, components touch the enlarged core, at most one dimension-zero class — and smaller,
hence good; distinct words on A then extend) ✓, so t_A ≤ δ and σ is a finite maximum ✓. Lower
bound construction (clique core, distinct root sets) ✓. Upper bound: M ≤ τn ✓; |L| ≤ τ using
(τ+1)ε ≤ 1/4 ✓; |B| ≤ 8c/ε ✓; Hamilton-path closure (proved in place via a universal vertex and
the Bondy–Chvátal argument) makes H traceable ✓; threshold needs n ≥ 4|B|/ε = 512c(c+1)² ≤
1000(c+1)³ ✓; Pilśniak's theorem colours H with 2 ≤ d colours fixing it pointwise; H is
Aut(G)-invariant by the degree definition ✓; then D'(G) > d forces L to be a bad motif of order τ
with at most σ incident edges ✓, and equality forces a clique core and a maximizing motif ✓.
Computation for d = δ = 2 (the only computer-dependent step): I read the script — orbit
representatives of graphs on ≤ 5 vertices with their automorphism groups, all set partitions,
dimensions from the degree lower bound up to 3 = δ + 1, at most one dimension-zero class,
component condition; a motif is declared good only on an explicit distinguishing assignment
(random tries, then exhaustive), bad only after exhausting all assignments ✓. Independent check
(my own script, labelled enumeration without isomorphism reduction, own automorphism and search
code): 3,118,299 labelled cases, exactly one bad motif — 5 independent vertices, one class,
dimension 2, 10 incident edges (7 s). Hence τ = 5, σ = 10, unique maximizer, giving
K_2 + (K_{n−7} ∪ \bar K_5) ✓.

## 3. Edge cases and hypotheses

L = ∅ (G traceable) is covered by Pilśniak's theorem; n ≥ 216000 ≫ 7 for the traceable theorem;
the realization needs τδ ≤ n − τ, true. The result is eventual only; nothing is claimed for
7 ≤ n < 216000 except the unbundled n = 7, 8, 9 screen mentioned in the file.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Kalinowski–Pilśniak, Discrete Math. 345 (2022) 112905 (§5, Thm 1.3, Thm 2.2) | conjecture, disconnected extremizer, traceable bound | author PDF read (pp. 1–3, 9–10) |
| Pilśniak, Ars Math. Contemp. 13 (2017) 259–274 | D' ≤ 2 for traceable graphs, n ≥ 7 | as stated in the source (Thm 2.2); original not opened |
| Kwaśny–Stawiski, arXiv:2207.14728v3 | context only | abstract read; it concerns list-distinguishing of regular graphs, as the entry says |

## 5. Prior work

Zenodo: `"distinguishing index"` (0), `"112905"` (8, unrelated), `+Kalinowski +Pilśniak` (0),
`+"distinguishing index" +"minimum degree"` (0), title phrase of the source (0), `+distinguishing
+"edge colouring" +automorphism` (0), US spelling variant (0), `+distinguishing +index +Turán` (0).
Web: the source's records (AGH, MaRDI) and earlier distinguishing-index papers (minimum-degree
bounds, infinite graphs); nothing on Conjecture 5.1. The arXiv API was rate-limited during this
review; web search covered arXiv. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 checks/check-distinguishing-core.py` → one "obstruction 5 [] (0, 0, 0, 0, 0) (2,)" line
and "Independent exhaustive quotient: [1, 2, 4, 11, 34] Counter({'cases': 103085, 'bad': 1})",
exit 0, 0.3 s. THEOREM-CRITICAL for (ii) only; (i) is a pure proof (MIXED overall). The nauty
cross-check and the n = 7, 8, 9 screen are described but not bundled (not needed for the stated
theorem). Added a section saying exactly what rests on the computation.

## 7. Changes made

- a1a1792 [Wave 49.7] State what rests on computation; add prior-work and replay notes
- [Wave 49.7] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap in what is claimed. Requests:
- `review/ARCHIVE-REQUESTS.md` (optional): the nauty-based cross-check and the n = 7, 8, 9 exact screen are mentioned but not bundled.
- Coordinator may wish to note in the catalog credit column: "Literal (possibly disconnected) Conjecture 5.1 fails at d = delta = 2 by the source's Theorem 1.3 (K_{n-3} plus disjoint K_3)."
- Rank 252 fine.
