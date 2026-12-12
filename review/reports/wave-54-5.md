---
id: Wave 54.5
rank: 162
path: results/graphs-and-algorithms/wave-54-5-domatic-union-invariants/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NEW-EXTENSION — the union parity lemmas are English–Swan, arXiv 2603.13522 (13 Mar 2026), Lemmas 4.4 and 4.7; with Hartnell–Rall's formulas they give the four palette-k outcomes; the non-determination statement itself is not there
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The negative answer to Hartnell–Rall Problem 6.4 (union game domatic numbers are not functions of the four input numbers, for both starters, with connected inputs) is correct and Lean-checked at k = 2; the parity mechanism was already in English–Swan's union lemmas, now credited, and an untraceable citation is flagged.
---

## 1. Statement reviewed

$`d_A=\mathrm{dom}_g`$, $`d_B=\mathrm{dom}'_g`$ (largest palette with which Alice wins the A-/B-game).
For $`k\ge2`$, $`C=K_{2k-2}`$, $`U=K_{2k-1}`$, $`V=K_{2k-1,2k-1}`$: $`(d_A,d_B)(U)=(d_A,d_B)(V)=(k,k)`$,
$`(d_A,d_B)(C)=(k-1,k)`$, but $`(d_A,d_B)(C\sqcup U)=(k,k-1)`$ and $`(d_A,d_B)(C\sqcup V)=(k-1,k)`$.
Hence neither union invariant is a function of the four input numbers, even for connected
inputs. Companion: winning palettes for any disjoint union of cliques.

Source: Hartnell–Rall, Ars Combin. 165 (2025) 31–43 (PDF opened), arXiv 2508.10754.
Problem 6.4 verbatim: "Find an expression for $`\mathrm{dom}_g(G_1\cup G_2)`$ and
$`\mathrm{dom}'_g(G_1\cup G_2)`$ in terms of $`\mathrm{dom}_g(G_i)`$ and $`\mathrm{dom}'_g(G_i)`$ for
$`i\in[2]`$ when $`G_1`$ and $`G_2`$ are arbitrary vertex disjoint graphs." The entry answers
exactly this, negatively. Game rules in the paper (any uncoloured vertex, any colour; Alice
wins iff every closed neighbourhood sees every colour) match the entry and the Lean model.
Input values recomputed from HR Prop. 4.5 and Thm 5.5.

**Lean.** `formalization/KiwiLean/Wave54_5.lean`, `union_not_determined (starter : Bool)`:
`¬ ∃ f, ∀ G H, eligible G → eligible H → number (union G H) starter = f (number G true)
(number G false) (number H true) (number H false)`, with `eligible` = nonempty simple connected,
`number` = largest winning palette (bounded by $`|N[0]|`$ via `palette_bound`), games solved by
certified exhaustive play on $`K_2,K_3,K_{3,3}`$. This is the entry's headline theorem (both
starters, connected inputs). Not covered: the family $`k\ge3`$ and the clique-union
classification. SCOPES row and badge 🟡 describe this accurately.

## 2. Correctness

Lean covers the headline theorem; I read the general-$`k`$ argument and the clique
classification in full:
- Pile strategy: Alice answers in Bob's pile, plays missing colours; a pile of size $`s`$
  gets ≥ $`\lfloor s/2\rfloor`$ Alice moves, ≥ $`\lceil s/2\rceil`$ if she opens; critical piles
  ($`2k-2`$) are only opened by Bob and play there comes in Bob–Alice pairs; with the
  favourable parity a free safe vertex always exists when needed. ✓
- Bob's strategy: if Alice opens $`C`$, Bob repeats her colour there; $`C`$ gets ≤ $`k-1`$
  colours; Bob waits outside $`C`$ and the unfavourable parity forces Alice to open it. ✓
- Larger palettes ($`k+1`$ and beyond) lose because $`C`$ gets ≤ $`k`$ colours; palette $`k-1`$ wins
  because all piles are then safe. These are needed because palette monotonicity is open
  (HR Question 6.3), and the entry handles both directions. ✓
- $`V`$: closed neighbourhoods contain the opposite part, so all colours in both parts
  suffice. ✓
- Clique classification: a clique of size ≤ $`2k-3`$ is capped at $`k-1`$ colours by Bob
  either way; otherwise the parity criterion as above. ✓ (also checked by the bundled
  exhaustive pile comparison).

## 3. Edge cases and hypotheses

$`k=2`$: $`C=K_2`$ (connected), Lean case. Inputs connected for all $`k`$. The clique
classification's abstraction (only "new colour" vs "repeat" matters) is valid by colour
symmetry within a clique.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Hartnell–Rall, Ars Combin. 165 (2025), arXiv 2508.10754 | Problem 6.4, Prop. 4.5, Thm 5.5, rules | journal PDF opened and read |
| English–Swan, arXiv 2603.13522 (13 Mar 2026) | Prop. 3.5 (credited); Lemmas 4.4, 4.7 (now credited) | PDF opened; Prop. 3.5 and §4.1 read |
| "Smirnov, *Deletion and palette size in the domatic number game*, §6" | only cited as listing the union question as open | **could not be located** (arXiv author/title, web, Zenodo); original wording kept in the file and here |

## 5. Prior work

Queries: arXiv `abs:"domatic number game"` (1: source), `all:domatic AND all:game` (2: source,
English–Swan), `abs:"game domatic"` (same 2), `ti:domatic` (29, none other on the game).
Zenodo: `"domatic number game"`, `"domatic game"`, `domatic AND game`, `Smirnov AND domatic`,
`Hartnell AND Rall AND domatic`, `"2508.10754"`, `Hartnell AND Rall` (all 0), `domatic` (11:
packing/edge/total domatic notes, none on the game). Web: exact Smirnov title (not found),
domatic game unions.

Finding: English–Swan §4.1 (before 2 Dec 2026) proves the union parity lemmas that underlie
the entry: Lemma 4.4 (B1)/(B2) and Lemma 4.7 (A1)/(A2), with $`L=\varnothing`$ and the HR values,
give all four palette-$`k`$ outcomes of the witnesses. They do not state the non-determination
or Problem 6.4, nor the larger/smaller-palette bounds, nor the clique classification. The
entry credited only their Proposition 3.5 and claimed the parity forcing as beyond them;
corrected. Classification NEW-EXTENSION: new are the witnesses and exact values answering
Problem 6.4 and the clique classification; the mechanism is English–Swan's. The result is a
short consequence once their lemmas are known.

## 6. Reproducibility

`python3 results/graphs-and-algorithms/wave-54-5-domatic-union-invariants/checks/domatic_union.py`
→ exit 0, 0.09 s, `1592 exact pile comparisons and all four smallest literal union outcomes
passed` (matches baseline). Code read: exhaustive abstract pile game vs the predicate; literal
palette-2 minimax on the two $`k=2`$ unions. SANITY-ONLY. Lean not built (per brief).
Reproducibility section added.

## 7. Changes made

- 20827a1 [Wave 54.5] Credit English-Swan union parity lemmas; flag unresolved citation
- 036487f [Wave 54.5] State the English-Swan consequences as palette-k outcomes

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` credit column: "Hartnell–Rall 2025 Problem 6.4 answered negatively for both starters with connected inputs (four-input witnesses K_{2k-2} with K_{2k-1} or K_{2k-1,2k-1}). The union parity lemmas are English–Swan (arXiv 2603.13522, Lemmas 4.4 and 4.7); new are the witnesses with exact values and the clique-union classification."
- `RANKING.md` blurb: "Hartnell–Rall Problem 6.4 fully negative for both starters: same four inputs, both outputs different; built on English–Swan's union parity lemmas; exact winning palettes for clique unions."
- `review/ARCHIVE-REQUESTS.md` candidate: the "Smirnov, Deletion and palette size in the domatic number game, §6" citation could not be traced; ask the proof agent for a link.
- Rank 162: consider lowering modestly, since the result is a short consequence of English–Swan's lemmas and HR's formulas.
