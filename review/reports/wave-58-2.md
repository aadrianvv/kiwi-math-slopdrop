---
id: Wave 58.2
rank: 179
path: self-posed/wave-58-2-oppositely-nested-vertex-palettes/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — two-sided version of D. Tague, Zenodo 23018085 (28 Sep 2026) Thm 1.1 + Cor 4.4; same compression/fiber method, and the statement follows from Tague's theorem by a pendant-vertex reduction
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The two-sided compression proof that oppositely nested palettes minimise bipartite list-edge-colouring counts is correct, but it is Tague's September 2026 uncrossing argument applied on both sides, and the statement is a short corollary of Tague's theorem.
---

## 1. Statement reviewed

$G=(X,Y;E)$ finite bipartite multigraph (parallel edges distinguished), palette $[K]$, sizes $s_v\in[0,K]$.
For palettes $L_v\subseteq[K]$, $|L_v|=s_v$, let $N(L)$ count proper edge colourings with $c(xy)\in L_x\cap L_y$.
Claim: $N(L)\ge N(L^\ast)$ with $L^\ast_x=[s_x]$, $L^\ast_y=\{K-s_y+1,\dots,K\}$. No relation between sizes
and degrees assumed.

Source: self-posed, attached to MO 516673 (D. Tague, 4 Nov 2026, fetched via the StackExchange API; no
answers or comments), which asks whether the one-sided exact-degree inequality is known. Self-posed
classification is accurate. No Lean badge.

## 2. Correctness

Read in full. Fibers over colourings of the edges not coloured $a,b$ are common to both systems (palettes
outside $\{a,b\}$ unchanged). Components of the uncoloured subgraph with degrees ≤ 2: interior vertices need
both colours (unchanged by compression, which maps singletons to singletons); cycles 2 or 0; paths:
empty endpoint 0; free–free 2; free–forced 1; forced–forced 0 or 1 before, 0 after (same side: even length,
end colours differ, both forced to $a$ on $X$ or $b$ on $Y$; opposite sides: odd length, end colours equal,
forced to $a$ vs $b$). Single-edge paths checked separately. Potential strictly decreases; terminal state has
no $b\in L_x\not\ni a$ ($a<b$) on $X$ and no $a\in L_y\not\ni b$ on $Y$, i.e. initial/final segments, unique by
sizes. The equality criterion (strict iff some valid colouring has an $a/b$ path with both endpoints
singleton-forced) follows from $\alpha_i\ge\beta_i$ componentwise with $\beta_i<\alpha_i$ only on such paths.
Correct.

Scratch sanity check (not bundled): exhaustive minimisation over all palette assignments for 150 random
multigraphs with ≤ 3+3 vertices, ≤ 5 edges, $K\le4$, random sizes: the minimum always equals $N(L^\ast)$.

## 3. Edge cases and hypotheses

$s_x<\deg x$ or empty palettes: all counts 0, statement trivially true (the file says the minimum need not
be positive). Parallel edges: digons are cycles. $s_v\in\{0,K\}$: compression is trivial at that vertex.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 516673 (Tague) | context, one-sided statement | opened (API) |
| D. Tague, Zenodo 23018085 (v1.0.0, created 2026-09-28 14:40 UTC) (added) | the one-sided theorem, uncrossing lemma | PDF opened; §§1, 3–5 read (Thm 1.1, Lemma 4.1, Thm 4.3, Cor 4.4, Lemma 5.1) |
| Tague, Zenodo 23017269 (Lean materials, 2026-09-28) (added in place of the GitHub link) | — | metadata only |
| github.com/DMDTague/ExactListEdgeLabelings (original link) | — | could not open (GitHub access not available in this session); original wording: "his companion Lean repository … formalizes one-sided uncrossing and nested minimizers" |

## 5. Prior work

Zenodo: `creators.name:Tague` (finds 23018085 and 23017269), `"list-edge" nested minimizer`, `"516673"` (0),
`"oppositely nested"` (0), `"nested lists" bipartite multigraph`, `"list edge-colorings" bipartite nested`,
`Tague uncrossing exact list` — nothing else relevant. arXiv: `abs:"list edge" AND abs:bipartite AND abs:nested`
(0), `abs:uncrossing AND abs:"Latin squares"` (0).

Tague (28 Sep 2026, before 2 Dec): Theorem 1.1 (nested minimiser, exact left lists), Corollary 4.4 (slack
lists), Lemma 4.1 (the same path/cycle fibre table). His uncrossing of supports $A,B\mapsto A\cup B,A\cap B$ is
literally the entry's $X$-side compression. Moreover the two-sided theorem **follows from Tague's** by a gadget
I wrote out in the proof file: for each $y$ add a left vertex $z_y$ with $K-s_y$ parallel edges to $y$ and
exact list $[K]\setminus L_y$; then $N_{\rm Tague}=N(L)\prod_y(K-s_y)!$, and Tague's nested minimiser for list
sizes $s_x$, $K-s_y$ decodes (after reversing colours) to the oppositely nested assignment. So: NEW-EXTENSION,
with the added content being the explicit two-sided formulation and a direct proof; it is not in Tague's paper
as stated, but is a short consequence of it. The entry itself already said Tague's one-sided result is prior.

## 6. Reproducibility

Pure proof; no bundled computation, none needed. My brute-force check is described in §2 and not bundled.

## 7. Changes made

- 930ba51 [Wave 58.2] Credit Tague's preprint precisely and record the reduction of the two-sided statement to it

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` credit column: "Two-sided extension of D. Tague, Zenodo 10.5281/zenodo.23018085 (28 Sep 2026), Thm 1.1 and Cor 4.4 (MO 516673). Same uncrossing method; the statement also follows from Tague's theorem by a pendant-vertex reduction."
- `catalog.tsv` scope / `RANKING.md` blurb: "Oppositely nested vertex palettes minimise bipartite list-edge-colouring counts for arbitrary sizes and a fixed common palette; a two-sided extension, and short consequence, of Tague's 2026 one-sided nested-minimiser theorem."
- Rank 179 looks too high: the content is a few-line corollary of a credited September 2026 preprint by the same method; suggest moving it down.
