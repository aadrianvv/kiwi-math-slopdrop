> **ID:** `Wave 49.8` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2026
> **Target / Source:** [TheoremDB P3844](https://theoremdb.org/statements/P3844/)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/check-circulant-269-upper.py`](checks/check-circulant-269-upper.py), [`checks/check-circulant-269.cpp`](checks/check-circulant-269.cpp)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (computation replayed and independently re-implemented) — [report](../../../review/reports/wave-49-8.md)

---

# The domination number of C(269;1,12) is 56

**49.08, whole published statement.** [TheoremDB P3844](https://www.theoremdb.org/statements/circulant-269-12-domination-number/) asks for the domination number of $`C(269;1,12)`$. It is **56**. More generally, writing $`G_n=C(n;1,12)`$, we prove

```math
\gamma(G_n)=\frac{n+11}{5}\qquad(n\ge164,\ n\equiv4\pmod5).
```

The lower bound uses a finite exhaustive certificate that covers the entire indicated family, not a separate search at each order. The upper bound is explicit already for $`n\ge39`$, $`n\equiv4\pmod5`$.

## The 24-bit graph and its coverage guarantee

Write $`x_i\in\{0,1\}`$ for the presence of a centre at vertex i, with cyclic subscripts. There are five distinct points in each closed neighbourhood in the claimed range. The excess at i is

```math
e_i=x_{i-12}+x_{i-1}+x_i+x_{i+1}+x_{i+12}-1.
```

A set of centres dominates if and only if every $`e_i\ge0`$, in which case $`\sum_i e_i=5\sum_i x_i-n`$.

Use a directed graph on all $`2^{24}`$ bit states, with bit positions numbered from 0. A state before transition i is the ordered block $`x_{i-12},\ldots,x_{i+11}`$, from least to most significant bit. Put $`t=s_0+s_{11}+s_{12}+s_{13}`$. For each new bit b, shift right and append b as bit 23. Include the transition if $`t+b-1\ge0`$, weighting it by $`t+b-1`$. Every cyclic binary string giving a dominating set yields a closed walk of length n and total cost $`5|S|-n`$. Conversely, a closed walk fixes every preceding state as the corresponding cyclic block of its appended bits (by the shift operation), so it produces a dominating set, of exactly the cardinality given by its cost. These statements also hold for closed walks based at arbitrary cyclic shifts of the same word.

The zero-cost subgraph has at most one outgoing transition per state: b must be $`1-t`$. It has at most one incoming transition: the dropped bit must equal one minus the sum of incoming state bits at positions 10, 11, 12, 23. Thus its connected components are directed paths and directed cycles. The exact replay enumerates every indegree-zero state, walks along its full zero-cost path, and marks the visited states. It then verifies that its five explicit periodic states form one cycle and that every state has been marked exactly once. In particular there are no other zero-cost cycles.

## Lower bound on the whole residue class

If $`|S|<(n+11)/5`$ and $`n\equiv4\pmod5`$, the nonnegative integer cost would be at most 6 (and congruent to 1 mod 5). At most six transitions can have positive cost, so some cyclic run of zero-cost transitions has length at least $`\lceil(n-6)/6\rceil\ge27`$ when $`n\ge164`$. This follows by placing the at most six gaps between positive steps; the cost cannot be zero in this residue.

The replay enumerates all masks s from which 27 consecutive zero-cost transitions exist, including the five on the cycle. This yields exactly 583 starting masks. For each mask s, start after the forced length-27 prefix at its endpoint, with length residue $`27\bmod5`$, and test whether the original mask s with length residue 4 is reachable at total cost at most six. Append the length residue to the state and compute least cost in this finite product graph using integer Dijkstra, discarding entries whose cost exceeds six. All edge weights are nonnegative, so greater costs at the same state and residue can be discarded. The prefix has cost zero. Across the 583 tests the replay finds 1,627,714 reachable product states counted with multiplicity over starting masks, and no return to the required mask/residue. This rules out every shorter-than-claimed dominating set, irrespective of how long its walk is.

## Explicit upper bound for the whole residue class

The following two appended words both return the state with mask 541200 to itself:

```math
w=\texttt{100011000110001000010000100001000010000},\qquad
z=\texttt{10000}.
```

The length-39 word $`w`$ has cost 11; $`z`$ has length five and cost zero. Both facts are directly checked by the five-bit sums above. For $`n=39+5k`$, concatenate $`w`$ and k copies of $`z`$, and take the indices of its ones as the centres (numbering the first position zero). Thus for n=269 take $`\{0,4,5,9,10,14\}\cup\{19,24,\ldots,264\}`$, 56 centres. The check independently forms each of the 113 explicit cyclic covers for $`39\le n\le599`$, $`n\equiv4\bmod5`$. The walk concatenation proves it for every k, not just those checks.

## Replay and novelty boundary

Compile and run checks/check-circulant-269.cpp with a C++17 compiler; the entire graph test uses exact integers. Run checks/check-circulant-269-upper.py separately for the direct closed-neighbourhood checks. The integer optimizer scout under Screens generated an alternate 56-centre witness; its lower bound is not used. The similar circulant $`C(271;1,13)`$ is a distinct question with a quadratic-ring obstruction. No certificate machinery from that result is needed here. Prior literature on fixed jumps (including Fisher–Spalding's small-step range and the recent exact jump-10 result, [ProofXiv f25c9712](https://proofxiv.org/papers/f25c9712-d25c-4be9-b900-5006c876dc4c)) addresses other neighbourhoods. Exact ID, numerical parameters, jump-12 general formula, and publicly indexed proof-registry searches found no match. The extension to the infinite residue class is not a second slot.

## Independent check at n=269

As a separate check, encode the excess as a nonnegative integer polynomial $`D(z)`$, the centre indicator as $`X(z)`$, and let $`F(z)=1+z^{11}+z^{12}+z^{13}+z^{24}`$. Then $`F(z)X(z)=z^{12}(1+z+\cdots+z^{268}+D(z))`$ modulo $`z^{269}-1`$. The secondary replay simultaneously evaluates at $`776,2609`$ modulo 3229 and $`529,6021`$ modulo 21521. It directly checks that each evaluation point is a 269th root of unity, that its 269-term geometric sum is zero, and that $`F`$ vanishes there. Thus all four evaluations of $`D`$ must vanish. With one excess term this is impossible because the evaluation points are units. With six terms, rotate the exponents to include 0 and split off a triple containing 0. The ordered-nondecreasing enumeration of 36,315 first triples and 3,280,455 unrestricted second triples finds no jointly cancelling pair across the four residues. This uses a direct joint-residue lookup, not a quadratic-norm certificate from the $`C(271;1,13)`$ setting. It is an independent replay of the finite original statement's lower bound, not an extra scored result or an argument for the whole residue class.

## Prior work and what is new (verification campaign)

The question is TheoremDB [P3844](https://theoremdb.org/statements/P3844/) ("Determine the domination number $`\gamma(G)`$" for $`G=C(269;1,12)`$; open, no records, checked December 2026). Computing domination numbers of circulants by a transfer matrix over windows of centre indicators is the min-plus method of D. C. Fisher and A. Spalding, *Domination of circulant graphs: an example of min-plus algebra* (1997); exact values are known for small jumps (e.g. $`C(n;1,2)`$, $`C(n;1,3)`$, $`C(n;1,4)`$) and the jumps-1-and-10 family is treated in the ProofXiv note cited above (submitted 1 Dec 2026). What this writeup adds: the value $`\gamma(C(269;1,12))=56`$ and the formula $`\gamma(C(n;1,12))=(n+11)/5`$ for all $`n\ge164`$, $`n\equiv4\pmod5`$, by a finite certificate (zero-cost structure of the 24-bit automaton plus a bounded-cost search). A search in December 2026 (arXiv, zbMATH, OpenAlex, Zenodo) found no earlier value for jump 12.

## Reproducibility (verification campaign)

The computation is the proof (THEOREM-CRITICAL).

- Lower bound: `g++ -std=c++17 -O2 -o circ checks/check-circulant-269.cpp && ./circ` (keep assertions enabled; do not define `NDEBUG`). Expected output `starts 583, reachable total 1627714, closed residue-4 0`, exit code 0; about 0.6 s and under 100 MB. It establishes: every state of the zero-cost graph lies on a path or on the single 5-cycle through state 541200; exactly 583 states admit 27 consecutive zero-cost steps; from none of them can a walk of cost at most 6 return to the start with total length $`\equiv4\pmod5`$. With the run argument above this gives $`\gamma\ge(n+11)/5`$ for every $`n\ge164`$, $`n\equiv4\pmod5`$.
- Upper bound: `python3 checks/check-circulant-269-upper.py` checks that $`w`$ (length 39, cost 11) and $`z`$ (length 5, cost 0) are closed walks at state 541200 and checks the 113 explicit dominating sets for $`39\le n\le599`$ directly; expected output `113 explicit domination witnesses at orders 39,44,...,599`, well under 1 s. The concatenation argument gives $`\gamma\le(n+11)/5`$ for all $`n\ge39`$, $`n\equiv4\pmod5`$.
- The verification campaign re-implemented the lower-bound certificate independently (Python/numpy, reversed bit order): zero-cost in-degree at most 1, 583 states with a zero-cost run of length 27, the only zero-cost cycle has length 5, and the bounded-cost search reaches 1,627,714 product states in total with no closing walk — identical figures.
- The secondary root-of-unity replay for $`n=269`$ described in the last section is not bundled; its arithmetic inputs (3229 and 21521 prime, the four points of order 269, $`F`$ vanishing there) were checked, its triple enumeration was not. The main certificate covers $`n=269`$ without it.
