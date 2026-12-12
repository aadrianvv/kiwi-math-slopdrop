---
id: Wave 55.5
rank: 118
path: bijections-and-methods/wave-55-5-generating-totally-balanced-hypergraphs/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — generator is the standard least-pivot reverse elimination on nest points (Brouwer–Kolen 1980; Duris 2012; Brault-Baron 2014); edge bound is Anstee 1983; no published generator or count found
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The nest-point lifting generator for labeled totally balanced (beta-acyclic) hypergraphs is correct (exactly once each, polynomial space, amortized polynomial time) and the code matches the proof; uncredited classical ingredients (Fagin, Brouwer–Kolen, Duris, Anstee) are now credited and the script invocation is documented.
---

## 1. Statement reviewed

MO 494933 (Chess, 20 May 2025; opened via API, 0 answers, 0 comments as of 11 Dec 2026) asks for
"ready-to-use code … to generate all totally balanced hypergraphs on n vertices, having as output
the list of hyperedges, and ideally also some visual representation", where totally balanced means
no special cycle (k ≥ 3, v_i ∈ e_j iff j ∈ {i−1, i}). Claim: the bundled program outputs every
simple (distinct nonempty edges) totally balanced hypergraph on labels 1..n exactly once, in
polynomial space and amortized polynomial time per output; an optional unlabeled mode (no time
claim) and SVG incidence diagrams. This answers the request; conventions (empty edge, repeated
edges) are stated.

## 2. Correctness

Read in full. Special cycles are exactly Fagin's β-cycles, so totally balanced = β-acyclic. Class
closed under vertex deletion (a special cycle of the traces lifts: incidences of cycle vertices are
unchanged, distinct traces come from distinct edges). Lift bijection: H with v a nest point ↔
(F = H − v, chain C ⊆ E(F) ∪ {∅}, choice of keeping each nonempty E ∈ C) — both directions
checked, including the forced retention of E ∉ C. Lifted H has no special cycle (a cycle through v
needs two incident edges e_{i−1} ⊆ e_i, but v_{i−1} ∈ e_{i−1} ∖ e_i; a cycle avoiding v survives
in F). Completeness from the nest-point theorem; uniqueness by the least-nest-point filter.
Complexity: every (F, v) has ≥ 1 lift (C = ∅ makes v isolated), raw candidates at level k number
Σ_H #nest points ≤ k·|TB_k|, chain DFS is polynomial per chain, |TB_k| ≤ |TB_n| (isolated high
labels), the level-(k−1) stream is consumed once per level-k run; nested generators hold
polynomial state. Edge bound n(n+1)/2 by the lift count (Anstee's theorem). Code read: `chains`,
`nest` (isolated vertex counts as nest), `lifts` (order-preserving relabelling into [k] ∖ {v}),
`generate` (keeps H iff no label < v is a nest point), unlabeled canonical-minimum filter — all
match the proof. The replay's special-cycle tester (cycle in the pair-trace graph on some S) is
justified in the text and I checked the argument (minimal cycle, restrict to its vertex set).

## 3. Edge cases and hypotheses

n = 0 (one empty hypergraph), isolated vertices, the singleton edge {v} (∅ ∈ C), empty-edge and
multi-edge conventions (stated). Amortized, not worst-case delay (stated).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 494933 | source | opened (API) |
| Brault-Baron, arXiv:1403.7076 | nest-point characterization (Char. 16), Remark 13 edge bound | opened; Char. 16, Remark 13, references read |
| Brouwer–Kolen 1980, Math. Centrum ZW146 | (added) every totally balanced hypergraph has a nest point | via Brault-Baron (not opened) |
| Duris, IPL 112 (2012) 617–620 | (added) β-elimination characterization | via Brault-Baron (not opened) |
| Fagin, J. ACM 30 (1983) 514–550 | (added) β-cycles = special cycles | via Brault-Baron (not opened); definition standard |
| Anstee, Combinatorica 3 (1983) 141–146 | (added) max edges n(n+1)/2 | Crossref metadata; zbMATH review of Lehel 1985 confirms the statement |
| Lehel, Discrete Math. 57 (1985) (cited in the question) | context | zbMATH review read |

## 5. Prior work

Queries: arXiv `abs:"beta-acyclic" AND (enumerat* OR generat* OR count*)`, `abs:"totally balanced"
AND abs:hypergraph*`, `abs:"chordal bipartite" AND abs:enumerat*`, `abs:"totally balanced matri*"`,
`abs:"β-acyclic"` (by date); web search for generation/enumeration of β-acyclic / totally balanced
hypergraphs (closest new item: Chakraborty–Jo arXiv:2610.29184, labeling schemes for Γ-free
matrices, unrelated); OEIS for 1,2,8,112,8256,3086464 (labeled; n = 5 computed here), the variant
with the empty edge, 1,2,6,32,488 (unlabeled), and keywords "totally balanced", "beta-acyclic",
"special cycle", "nest point" (no relevant entry). The coordinator suggested checking
Kanté–Limouzy–Mary–Nourine 2014 (cf. Wave 45.8): I opened arXiv:1407.2053; it concerns
enumeration of minimal dominating sets / transversals and contains nothing on generating totally
balanced or β-acyclic hypergraphs, so Wave 45.8's prior-work finding does not transfer here.
Classification NO-EARLIER-MATCH for the dedicated generator; all structural ingredients are
classical and now credited (scope line updated).

## 6. Reproducibility

SANITY-ONLY. The generator requires `n`; with no argument it exits 2 (argparse) — this is the
baseline failure listed in ARCHIVE-REQUESTS §C, already documented in the proof's run section
(whose "From the Wave 55 directory" was corrected to "this result directory"). Runs:
`python3 checks/generate_totally_balanced.py n | wc -l` → 1, 2, 8, 112, 8256 (n = 0..4, < 1 s
each), 3,086,464 for n = 5 (≈ 92 s); `--unlabeled` → 1, 2, 6, 32, 488;
`python3 checks/totally-balanced-generator-replay.py` exit 0, 1.6 s, exhaustive equality with an
independent special-cycle filter over all 32,907 hypergraphs for n ≤ 4 and 10,000 n = 6 outputs.
Expected outputs added to the proof.

## 7. Changes made

- 296afdf [Wave 55.5] Credit the nest-point theorem and edge bound; document the invocation
- (this commit) [Wave 55.5] Add review report

## 8. Open gaps and coordinator requests

No gap. Requests:
- `review/ARCHIVE-REQUESTS.md` §C, Wave 55.5 row: resolved — invocation `python3 checks/generate_totally_balanced.py <n>` (documented in PROOF.md).
- `catalog.tsv` credit column: "Totally balanced = beta-acyclic (Fagin); nest-point theorem (Brouwer–Kolen 1980, Duris 2012, Brault-Baron 2014) and edge bound n(n+1)/2 (Anstee 1983) are prior; retained contribution is the requested amortized enumeration algorithm and code (MO 494933)."
- Rank 118 seems fine for a correct code answer built on classical theory; if anything slightly high.
