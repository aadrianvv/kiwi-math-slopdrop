> **ID:** `Wave 54.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2025
> **Target / Source:** Hartnell–Rall (2025), Problem 6.4
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Both disjoint-union non-determination clauses are checked; the general clique-union formula is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Scope & Prior-Work Credit:** Four-input construction and exact conclusion for both starters (Hartnell–Rall 2025 Problem 6.4).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-54-5.md)

---

# 54.05 | Neither domatic-game union invariant is determined by the four inputs

**Theorem.** There is no expression for either starter version of the
domatic game on $`G_1\sqcup G_2`$ in terms of just the two game
domatic numbers of each input graph. This gives a negative solution
to the exact [Hartnell–Rall Problem 6.4 (2025)](https://combinatorialpress.com/ars-articles/volume-165/the-domatic-number-game-played-on-graphs/).
For every $`k\ge2`$ one can witness the failure simultaneously in
both starter versions using connected input graphs.

Write $`(d_A(G),d_B(G))`$ for the two values. Use

```math
C=K_{2k-2},\qquad U=K_{2k-1},\qquad
V=K_{2k-1,2k-1}.
```

Hartnell–Rall's single-clique and complete bipartite formulas give
$`(d_A(U),d_B(U))=(d_A(V),d_B(V))=(k,k)`$.
We show

```math
(d_A(C\sqcup U),d_B(C\sqcup U))=(k,k-1),\qquad
(d_A(C\sqcup V),d_B(C\sqcup V))=(k-1,k).
```

The shared input $`C`$ has $`(k-1,k)`$, so the four prescribed
input numbers agree even though both output coordinates differ.

## A partition strategy

Consider a board partitioned into piles of vertices, with no
restrictions on the colors Alice or Bob may play on uncolored vertices.
For this auxiliary game Alice wants every pile to contain all
$`k`$ colors. A pile is **critical** if its size is $`2k-2`$,
and **safe** if its size is at least $`2k-1`$.
If all piles are safe, Alice wins for either starter. When there
are critical piles as well and the first player on the safe board
would be forced by parity to leave its last move to Alice,
Alice still wins. Equivalently, the total safe size must be odd
in the A-game and even in the B-game; the latter includes zero.

Indeed, immediately after Bob plays in a nonexhausted pile,
respond in that same pile. If his pile is exhausted, or it is
Alice's very first turn, play on an uncolored vertex in a safe
pile. On every Alice turn, use a missing color in her pile if any.
Each critical pile is opened by Bob, and remains even in available
size between local response pairs. Bob never finishes one on his
move, because Alice finishes each when answering him. Hence all
local plays on critical piles come in Bob–Alice pairs, and the
projection to the safe board alternates consistently. On a
prescribed favorable parity the last safe move is Alice's, so the
only time she might have needed an uncolored safe vertex to make
a free move, there is one. If there are no critical piles, the
same strategy simply picks any nonexhausted pile on a free move.

A pile of size $`s`$ receives at least $`\lfloor s/2\rfloor`$ Alice
moves since at most the last Bob move there can be unanswered.
If it is opened by Alice, her initial move is extra, giving at
least $`\lceil s/2\rceil`$ Alice moves. If it is opened by Bob,
his first unique color is extra. Thus every safe pile sees all
$`k`$ colors; each critical pile sees them because it is opened
by Bob, whose color supplements $`k-1`$ Alice moves.

## Why the unfavorable parity causes a loss

In both graph families the critical pile is a clique component
$`C`$. If Alice ever opens $`C`$, Bob can thereafter focus there,
always repeating the color of her opening. At most $`k-1`$ Alice
moves can be made in its $`2k-2`$ slots, and Bob does not add
another color. This kills the global winning condition. Bob can
therefore choose to remain on every vertex outside $`C`$ until
either Alice opens it voluntarily or the outside is exhausted.
In the unfavorable parity the last outside player is Bob, so
Alice is then forced to open $`C`$, also losing.

For $`C\sqcup U`$ the safe board has odd size. The pile criterion
ensures the A-win with $`k`$ and Bob's parity strategy ensures the
B-loss. For $`C\sqcup V`$ use the two parts of $`V`$ as safe piles;
they both have size $`2k-1`$, and their combined size is even.
Every closed neighborhood in $`V`$ contains the entire opposite
part, so seeing all colors in both parts is sufficient. This gives
the B-win with $`k`$ and Bob's parity strategy gives the A-loss.
The successful game cannot use $`k+1`$ colors: Bob can focus on
$`C`$ from his first available turn, repeating one color there
after its opening, and $`C`$ gets at most $`k`$ colors whether
opened by Bob or Alice. Both games always work with $`k-1`$
colors by regarding all the displayed piles as safe. This proves
all four output values.

The same pile strategy gives the exact answer for an arbitrary
union of cliques. Given palette $`k`$, if any clique has size
at most $`2k-3`$ Bob can focus on the smallest one and limit it
to $`k-1`$ colors, whichever person opened it. Otherwise there
is a win exactly when there are no critical cliques, or the
total size of noncritical cliques has the favorable parity above:
Bob may wait outside all the critical cliques and then focus
on the first one Alice opens. This adds a classification, not
another counted question.

## Prior work and what is new

*Source.* B. L. Hartnell and D. F. Rall, *The domatic number game played on graphs*, Ars
Combin. 165 (2025) 31–43 ([arXiv:2508.10754](https://arxiv.org/abs/2508.10754), 14 Aug
2025). Problem 6.4 asks for an expression for $`\mathrm{dom}_g(G_1\cup G_2)`$ and
$`\mathrm{dom}'_g(G_1\cup G_2)`$ "in terms of $`\mathrm{dom}_g(G_i)`$ and $`\mathrm{dom}'_g(G_i)`$ for
$`i\in[2]`$" for arbitrary vertex-disjoint $`G_1,G_2`$; here $`d_A=\mathrm{dom}_g`$,
$`d_B=\mathrm{dom}'_g`$. The input values used above are their Proposition 4.5 ($`K_n`$) and
Theorem 5.5 ($`K_{m,n}`$).

*Prior union tools.* S. English and L. Swan, *On the Domatic Game*
([arXiv:2603.13522](https://arxiv.org/abs/2603.13522), 13 Mar 2026), Proposition 3.5, use the
follow-in-the-same-clique strategy for a union of equal odd cliques. More to the point, their
§4.1 ("Unions of Graphs") proves parity lemmas for unions: Lemma 4.4 (B1)/(B2) (Bob wins
on $`H`$, and $`|V(K)|`$ has the stated parity, so the union loses) and Lemma 4.7 (A1)–(A3)
(Alice wins on both parts with compatible parities, so the union wins). With $`L=\varnothing`$
these lemmas and the Hartnell–Rall values already give the four palette-$`k`$ outcomes:
Alice wins the A-game on $`C\sqcup U`$ (A2) and the B-game on $`C\sqcup V`$ (A1), and Bob wins
the B-game on $`C\sqcup U`$ (B2) and the A-game on $`C\sqcup V`$ (B1). The
"favorable parity" mechanism above is therefore theirs.

*What this writeup adds.* The two same-input witnesses and the exact four output values
(including the bounds with larger and smaller palettes, needed because monotonicity in the
palette is open, Hartnell–Rall Question 6.3), hence the negative answer to Problem 6.4 for
both starters with connected inputs, and the classification of winning palettes for
arbitrary unions of cliques. English–Swan do not state that the union values are
undetermined by the four inputs. The original file also cited "Smirnov, *Deletion and palette
size in the domatic number game*, §6" as listing the union behaviour as open; the
verification campaign could not locate this work, and nothing here depends on it. Searches
of arXiv, Zenodo and the web (exact problem, title, source identifier) found no earlier
resolution of Problem 6.4.

*Lean.* `formalization/KiwiLean/Wave54_5.lean`, theorem `union_not_determined`: for each
starter, no function of the four input numbers gives the union's number on connected
simple graphs, witnessed by $`K_2`$, $`K_3`$, $`K_{3,3}`$ (the case $`k=2`$ above), with the
game solved exactly by exhaustive play. The family for $`k\ge3`$ and the clique-union
classification are not formalized.

## Reproducibility

Computation role: SANITY-ONLY (the proof is the written strategy argument; the Lean module
independently certifies the $`k=2`$ witness).

```
python3 checks/domatic_union.py
```

Standard library only; runtime under 1 s. Expected output:
`1592 exact pile comparisons and all four smallest literal union outcomes passed`. The
script compares the clique-union classification with exhaustive play on the abstract pile
game (up to 4 cliques of size ≤ 7, total ≤ 15, palettes 1–4, both starters), and solves the
literal colouring game with palette 2 on $`K_2\sqcup K_3`$ and $`K_2\sqcup K_{3,3}`$ for both
starters.
