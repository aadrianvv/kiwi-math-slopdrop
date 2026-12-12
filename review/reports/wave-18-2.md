---
id: Wave 18.2
rank: 218
path: partials/wave-18-2-equitable-block-graph-four-thirds/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none (theorem unchanged; "existence of a universal constant remains open" withdrawn — He's Zenodo note of 7 Dec 2026 proves C ≤ 32; Lauri's prior bound is 9/7, limiting 5/4)
prior_work: NEW-EXTENSION — extends Lauri, arXiv 2608.14517 (C ≥ 9/7, limit 5/4) with the same two-anchor mechanism; He, Zenodo 24914222 (2026-12-07 04:01 UTC) has the upper bound 32 but not the 4/3 obstruction
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The block graphs G_b with L = 3b+3 and χ_= = 4b+2 are correct, so the best multiplicative constant is ≥ 4/3; the file's "open" remark is superseded by He's parallel upper bound χ_= ≤ 32 L (which does not contain the obstruction), and Lauri's bound is 9/7, not 5/4.
---

## 1. Statement reviewed

For every b ≥ 2: G_b = central K_k (k = 3b+3) with vertices v, w, c; 2b further K_k blocks at v
and 2b at w (disjoint private vertices); 2b pendant leaves at c. Claim: L(G_b) = 3b+3 and
χ_=(G_b) = 4b+2, so any C with χ_= ≤ C·L on connected block graphs satisfies C ≥ 4/3.
Source: Lauri, arXiv 2608.14517v1 (PDF read in full), last paragraph of §2: "Is there a constant
C > 0 such that every connected block graph G satisfies χ_=(G) ≤ C L(G)? The graph G_{2,7} shows
that any such constant must satisfy C ≥ 9/7. Moreover, setting k = 4d − 1 gives … → 5/4." The
entry is a lower-bound partial; it says so. Two inaccuracies: (i) it says it improves "the 5/4
obstruction"; Lauri's actual bound on C is 9/7 (every G_{d,k} has ratio 1 + d/k ≤ 9/7; 5/4 is
the limit along k = 4d − 1). The entry's ratios (4b+2)/(3b+3) equal 9/7 at b = 13 and exceed it
from b = 14, so 4/3 is still an improvement over both. (ii) "Whether any finite universal constant
exists remains open" — superseded (§5). Both corrected in a marked note in the file; a
self-contained Statement was added. No Lean badge.

## 2. Correctness

Read in full. Order n = (4b+1)k − 2b = (4b+3)(3b+1) ✓; ω = k ✓. α(v) = α(w) = 1 + 2b + 2b,
α(c) = 1 + 4b, all other vertices ≥ 6b+1, so α_min = 4b+1 ✓; ⌈(n+1)/(4b+2)⌉ ≤ k since
(4b+2)(3b+3) > n+1 ✓, so L = k. Lower bound: the classes of v and w are distinct, each contains
no own-side private vertex, at most one vertex per opposite private clique (2b) and some leaves;
the 2b leaves are shared, so one class has ≤ 3b+1 vertices, forcing ⌊n/q⌋ ≤ 3b+1, i.e.
q > n/(3b+2) ≥ 4b+1 (as (4b+1)(3b+2) ≤ n). This covers every q ≤ 4b+1, as needed since
equitable colourability is not monotone in q ✓ (Lauri's Lemma 6 in a scaled form). Upper bound:
b+1 classes of size 3b+1 and 3b+1 of size 3b+2 ✓; anchors' colours get b leaves and 2b
opposite-side privates (one per clique) ✓; other colours' private demands r ≤ 3b+2 ≤ 4b = 2a
(needs b ≥ 2) split into v-side amounts in [max(0, r−a), min(a, r)], whose sum range contains
a(k−1) because each interval contains r/2 and Σr = 2a(k−1) ✓; cyclic distribution of runs of
length ≤ a over a cliques gives each clique k−1 distinct colours avoiding the anchor's ✓.
Independent check (scratch, not bundled): built G_b for b = 2, 3, 4, recomputed ω, α_min (via
simplicial elimination, exact on chordal graphs) and L directly, and asked z3 for an equitable
(4b+2)-colouring: SAT for b = 2 (n = 77, 0.3 s, classes 7/8) and b = 3 (n = 150, 6.6 s, classes
10/11), colouring re-verified proper; for b = 4 (n = 247) ω = 15, α_min = 17, L = 15 were confirmed
but the SAT search was not run to completion. A z3 attempt to certify infeasibility at
q = 4b+1 = 9 for b = 2 returned "unknown" after 300 s; the lower bound rests on the two-line
proof above, which I checked.

## 3. Edge cases and hypotheses

b ≥ 2 is needed for r ≤ 2a (b = 1 gives ratio 1 anyway). Leaves are K₂ blocks, so G_b is a
block graph; ω is attained by both central and private cliques. The ratio sequence increases
to 4/3 without attaining it, so the conclusion is about the supremum, as stated.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Lauri, arXiv 2608.14517v1 (2026) | L(G), the question, Lemma 6 mechanism, 9/7 and 5/4 | PDF opened and read in full |
| Dybizbański–Furmańczyk–Mkrtchyan, DAM 354 (2024) 15–28 | context (gap-one conjecture) | as cited by Lauri; not opened |
| He, Zenodo 10.5281/zenodo.24914222 (added) | — (upper bound 32, supersedes the "open" remark) | PDF downloaded and read in full; targeted read of the proof |

## 5. Prior work

Named record: Zenodo 24914222, concept 24914221, one version only (v1.0, `created`
2026-12-07T04:01:11 UTC, checked with `/api/records/24914222/versions`), Z. He, "An absolute
factor for equitable colouring of block graphs", 5 pp. Theorem 1: every finite connected block
graph has χ_eq ≤ 32 L(G). Method: block-tree charge c(v) with Σc = n − 1 and deg ≤ c + w − 1
bounds the high-degree set H (|H| ≤ 2n/q, at most one exceptional vertex with c > n/2); H is
covered by ≤ w+7 completed classes of prescribed sizes s or s+1 (exceptional one filled from an
α_min-independent set), and the remainder (Δ ≤ q − r − 1) is coloured by Hajnal–Szemerédi. I
read every estimate (c ≥ q/2 on H; pairing argument for ≤ w+2 groups; ≤ 4 extra pieces;
a − |H| ≥ 30n/q − 1 ≥ b; eligible count ≥ n/2 − 12wn/q ≥ n/8 and n/(8w) ≥ 2n/q ≥ b; residual
sizes (3)) and found no gap. Its only lower bound is Lauri's 9/7; **it does not contain the
entry's obstruction** (no construction, no 4/3). So it is not a same-theorem match and does not
trigger PARALLEL-WORK, but it was public before this collection's release and makes the entry's
"open" sentence (and the catalog line "A universal upper multiplier remains open") false as of
release. Corrected in the file.
Other searches. arXiv: `abs:"equitable" AND abs:"block graphs"` (5: Lauri; Furmańczyk–Mkrtchyan
2402.05289, 2009.12784; DFM 2002.10151; Gomes et al. 1810.13036), `abs:"equitable chromatic" AND
abs:"block"` (2), `all:Lauri AND abs:equitable` (1). Semantic Scholar citations of 2608.14517: none.
Zenodo: `"2608.14517"` (0), `title:equitable AND description:"block graph"` (1: He),
`description:Lauri AND description:equitable` (1: He), `description:"equitable colouring"` (2: He;
25109658, 12 Dec, Birkenmeier-type skewed colourings, unrelated), `description:"equitable
coloring" AND description:block`, `title:"equitable chromatic"`, `description:"equitable
chromatic" AND description:"alpha_min"` (0). No other obstruction above 9/7 found.
Classification NEW-EXTENSION of Lauri (same mechanism, scaled; improved constant).

## 6. Reproducibility

`python3 checks/replay_equitable_block.py` from a clean worktree → exit 0, 2.1 s,
"149 explicit equitable colorings; symbolic lower-bound thresholds matched" (matches
`replay-baseline.tsv`). Code read: it reconstructs class sizes, the balanced split and the cyclic
distribution for b = 2..150 using colour counts only (never builds the graph or checks adjacency
to Q); the lower bound part checks two floor identities. SANITY-ONLY; the proof does not use it.
Reproducibility paragraph added to the file.

## 7. Changes made

- 2210dfc [Wave 18.2] Correct the prior-bound and open-question remarks; add statement and credits
- [Wave 18.2] Add review report (this file)

## 8. Open gaps and coordinator requests

No open gap. Requests:
- Do **not** add an "Independent overlapping work" notice (He's note does not contain the
  entry's theorem). Update `review/ZENODO-OVERLAPS.md` row for Wave 18.2: "Not an overlap: He
  proves the upper bound χ_eq ≤ 32 L; the entry's 4/3 obstruction is not in the note. The note
  supersedes the entry's 'open' remark (corrected)."
- `catalog.tsv` scope column / `RANKING.md` blurb: "Lauri (2026): multiplicative equitable
  chromatic bound for connected block graphs. — Constructed block graphs with χ_= = 4b+2 and
  L = 3b+3, so the best multiplicative constant is at least 4/3 (Lauri: 9/7, limiting 5/4). A
  finite constant (32) was proved in He's Zenodo note of 7 Dec 2026; the optimal constant remains
  open."
- `catalog.tsv` credit column: "Two-anchor obstruction and the question: Lauri, arXiv 2608.14517
  (C ≥ 9/7). Upper bound χ_eq ≤ 32 L(G): Z. He, Zenodo 10.5281/zenodo.24914222 (7 Dec 2026)."
- Title "A 4/3 obstruction to multiplicative equitable coloring" remains accurate.
- Rank 218: fine (a constant improvement for a lower bound, with the main question now answered
  elsewhere); if anything slightly lower.
