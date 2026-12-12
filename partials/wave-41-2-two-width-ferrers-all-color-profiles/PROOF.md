> **ID:** `Wave 41.2` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2015
> **Target / Source:** [MathOverflow 203962](https://mathoverflow.net/q/203962)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/ferrers_two_width_construct.py`](checks/ferrers_two_width_construct.py), [`checks/ferrers_two_width_profiles.py`](checks/ferrers_two_width_profiles.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Proves the Latin Tableau Conjecture (Chow–Fan–Goemans–Vondrák 2003; Chow–Tiefenbruck, EJC 2025) for every Ferrers shape with at most two distinct row lengths. Credits Chow et al. (2003, Thm. 3) for wide two-width shapes with the conjugate type, and their Lemma 5 / Folkman–Fulkerson, which already give the dominant coloring whenever the chromatic difference sequence has at most two distinct values; Chow–Tiefenbruck (2025) for the first four prefix sums on all shapes, the downward closure in dominance order (their Prop. 5, so the all-profile statement is equivalent to the dominant one), and the corner-cut formula for F(k) (their Thm. 14). New: the two-width case in general, by a two-resource flow plus detachment. *(Credit made precise by the verification campaign, 2026-12.)*
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-41-2.md)

---

# Two-width Ferrers boards have dominant colorings, and all their color profiles are characterized

**Theorem.** For any Ferrers diagram with at most two distinct positive row lengths, let (F(k)) be the largest number of boxes covered by (k) colors in a proper coloring of the boxes (equivalently, by a subgraph of maximum degree at most (k) in its bipartite row–column graph). A nonincreasing sequence of nonnegative integers (q_i) with sum equal to the area of the board is realizable as the color multiplicities if and only if

```math
\sum_{i\le k} q_i \le F(k)\qquad \text{for every } k.
```

In particular, one proper coloring attains all the maxima (F(k)) simultaneously. This answers [Chow's dominant coloring question](https://mathoverflow.net/questions/203962/coloring-a-ferrers-diagram) on the entire two-width class; the unrestricted question remains open. Unlike the older theorem for *wide* two-width partitions, this covers every two-width shape and characterizes every type, not just the conjugate shape on a wide partition.

## Three rectangular blocks and detachment

Use positive integers (B,D,C,E) for the heights of the top and bottom rows and widths of the left and right columns. Let (A=BC), (R=BE), (S=DC) be the areas of the top-left, top-right and bottom-left rectangles (bottom-right absent); let (T=A+R+S). For a rectangle, the same detachment proof below applies with only one cluster pair: all q_i are at most the smaller side length, and the total equals its area. Put (U=min(B,E)) and (V=min(C,D)). For color (i), suppose the three rectangle counts are (a_i,r_i,s_i). The natural requirements are the three area sums, (a_i+r_i+s_i=q_i), and the capacity bounds (a_i+r_i≤B, a_i+s_i≤C, r_i≤E, s_i≤D).

These numerical requirements suffice. Here is a self-contained construction for any graph supported on complete bipartite cluster pairs. Amalgamate each row-type group and each column-type group to one vertex; put its desired colored edges between the corresponding groups. This loopless colored multigraph has, for each joined pair of clusters, edge multiplicity exactly the product of those two cluster sizes, and the degree of any single color at a cluster is at most that cluster's size. Split the clusters one by one. While splitting a cluster of size (h), form an auxiliary bipartite multigraph with its incident colors on one side and its current neighbors on the other; each incidence becomes a corresponding edge. Each neighbor has a number of incidences divisible by (h), by the multiplicity invariant (an already split neighbor has exactly (h) incidences). Divide its incidences arbitrarily among degree-(h) vertices. Every color vertex has degree at most (h). A proper (h)-edge-coloring of this auxiliary bipartite multigraph, by Kőnig's theorem, supplies the (h) replica labels. At each original color at most one incidence gets any label, and each block of (h) edges to a neighbor uses every label once. Thus all original color constraints survive, all multiplicities are the intended products, and after the last split the simple colored graph is exactly the required board.

## The two-resource flow

The per-color requirements are equivalent to setting (a_i=q_i-r_i-s_i) and imposing

```math
\begin{aligned} l_i = \max(0,q_i-C) &\le r_i \le U,\\ h_i = \max(0,q_i-B) &\le s_i \le V,\\ r_i+s_i &\le q_i. \end{aligned}
```

The bound (q_i≤F(1)≤min(B+C,C+E,B+D)=min(C+U,B+V)) guarantees each displayed lower bound fits its upper and (l_i+h_i≤q_i). We must choose totals (sum r_i=R), (sum s_i=S).

Subtract the per-color lower bounds. Send the remaining two demands from two resource vertices to every color (i), with arc capacities (U-l_i,V-h_i), and give color (i) total sink capacity (q_i-l_i-h_i). Integer max-flow gives feasibility exactly when each demand is nonnegative, the two single-resource cuts work, and the joint cut works. Written before subtracting lower bounds these are exactly:

```math
\begin{aligned} \sum_i l_i &\le R, & \sum_i h_i &\le S,\\ R &\le \sum_i \min(U,q_i), & S &\le \sum_i \min(V,q_i),\\ R+S &\le \sum_i \min(U+V,q_i). \end{aligned}
```

For example, the maximum feasible r_i alone when (s_i=h_i) is (min(U,q_i-h_i)=min(U,q_i)), because (U≤B); the joint maximum is (min(U+V,q_i)). These observations give the indicated capacities from the cuts.

## All five cut conditions follow from the prefix hypothesis

For any integer (t≥0), the nonincreasing ordering gives the stop-loss identity

```math
\sum_i \max(q_i-t,0) = max_{k \ge 0} (\sum_{i \le k} q_i-kt) \le max_{k \ge 0}(F(k)-kt).
```

The five simple bounds below imply all required inequalities.

1. (F(k)≤Ck+R): count edges incident to left columns by their (k) slots, and all remaining top-right edges by their total. This proves (sum l_i≤R).
2. (F(k)≤Bk+S): use top rows in the same way, proving (sum h_i≤S).
3. (F(k)≤Uk+(T-R)): cover all top-right edges by the smaller of its two endpoint groups (size (U)); the uncovered edges are at most the other (T-R) edges. Use (summin(U,q_i)=T-sum(q_i-U)_+). The analogous bottom-left cover proves the fourth inequality with (V,S).
4. Combining those two covers, of sizes (U,V), covers both disjoint arms, leaving at most (A) top-left edges. Thus (F(k)≤(U+V)k+A) and (summin(U+V,q_i)≥R+S).

The integral flow supplies valid rectangle counts; detachment realizes them. Necessity of the prefix bounds was immediate. For dominance, the integer maximum (F(k)) is a nondecreasing concave function of integer (k): the bipartite flow formula makes it the minimum of affine cut capacities as a function of (k). It eventually equals the total area by Kőnig's theorem. Its consecutive differences are thus a nonincreasing nonnegative integer sequence with sum (T), and the theorem applies to that sequence.

## Scope and known work

The 2003 [wide-partition paper](https://math.mit.edu/~goemans/PAPERS/wide.pdf) Theorem 3 covers wide two-width shapes for the conjugate type; Proposition 12 instead restricts the *number of distinct target color sizes* in arbitrary bipartite graphs. Neither is the asserted all-profile theorem on this shape class. The general [Latin Tableau Conjecture](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v32i2p48) and original MO question go beyond the two widths. Fair detachment is classical ([Bahmanian thesis](https://auetd.auburn.edu/handle/10415/3198)); the elementary cluster splitting above connects it with the two-resource feasibility and the majorization bounds. Targeted searches did not locate the same all-profile result; priority remains provisional.

## Prior work and what is new

*(Added by the verification campaign, 2026-12.)*

- **Source.** T. Y. Chow, [MathOverflow 203962](https://mathoverflow.net/q/203962) (26 Apr 2015, no answers): does every Ferrers diagram have a *dominant* proper coloring? Chow notes that a yes answer implies the wide partition conjecture for free matroids. This is the Latin Tableau Conjecture of T. Y. Chow, C. K. Fan, M. X. Goemans, J. Vondrák, *Wide partitions, Latin tableaux, and Rota's basis conjecture*, Adv. Appl. Math. 31 (2003) 334–358 (§6, "Latin Tableau Question"), as restated by T. Y. Chow and M. G. Tiefenbruck, *The Latin Tableau Conjecture*, Electron. J. Combin. 32(2) (2025) #P2.48 (arXiv:2408.04086). Chow and Tiefenbruck checked it for all shapes inside a $`12\times12`$ box and proved it for the first four prefix sums.
- **Ingredients that are known.** (i) Necessity of the prefix bounds and the reduction "dominant coloring ⇒ every dominated profile" are Chow–Tiefenbruck's Proposition 5 (two-color transfer); hence the all-profile statement here is equivalent to the existence of a dominant coloring. (ii) Concavity of $`F`$ (the chromatic difference sequence is a partition) is de Werra's lemma (Chow–Tiefenbruck Prop. 3). (iii) The closed form for $`F(k)`$ below is Chow–Tiefenbruck's Theorem 14 (corner constraints, from the bipartite $`k`$-matching min–max formula, Schrijver Cor. 21.4b), specialized to two row and two column types. (iv) Chow et al. (2003), Lemma 5: a uniform stable-set cover exists iff maximum stable sets at the breakpoints of the CDS can be chosen nested; when the CDS has at most two distinct values the chain condition is automatic (this is how they prove their Theorem 3 for wide shapes with two part sizes; the Folkman–Fulkerson theorem, their Prop. 12, for any 0–1 matrix and any type with at most two distinct part sizes, is an alternative route). So whenever the CDS of a two-width shape has at most two distinct values (18850 of the $`12^4`$ shapes with all four block sizes $`\le12`$, about 91%), the dominant coloring already follows from these results. (v) Splitting amalgamated clusters is the amalgamation–detachment technique (Hilton, Nash-Williams; Bahmanian's thesis cited above).
- **What is new.** A proof for every two-width shape, including those whose CDS has three to five distinct values (e.g. $`(B,C,D,E)=(3,7,6,3)`$ with CDS $`(9^4,8,7^3,4,3)`$), and the direct characterization of all color profiles by the two-resource flow, with an explicit construction.

## Closed form for the dominant profile

Writing the correction for k explicitly, one has

```math
F(k) = \min\Bigl(B\min(k,C+E)+D\min(k,C),\; C\min(k,B+D)+E\min(k,B),\; k(B+C)\Bigr).
```

For fixed counts of rows and columns selected in the cut, compress both selected sets to first rows and first columns. Nested neighborhoods ensure this can only reduce the residual edge count. The cut cost is separately affine between successive row-type and column-type boundaries, so an optimum exists with each selection either none, the first type, or both types. The cuts with only rows or only columns selected produce the first two displayed terms after minimization; the mixed cut selecting exactly top rows and left columns covers all edges and produces the third. Other mixed cuts include all vertices of one side and are already bounded below by the corresponding one-side cut. Thus each largest-color count is obtained without solving a succession of optimization problems: take the consecutive differences of the displayed formula.

## Constructive replay

The accompanying script `checks/ferrers_two_width_construct.py` (on Windows, run with `python -X utf8 checks/ferrers_two_width_construct.py`) implements both stages of the proof: integral augmenting paths for the two-resource network, followed by repeated regular-bipartite matchings for the cluster detachment. It emits and verifies example colorings, including a nonwide shape ((9^4,2^5)) with five colors of size six and four of size four, and shape ((3,2,2)) with profile ((3,2,2)), where the column constraint is genuinely active. Separate exhaustive tiny-board checks compare the characterized set of profiles with direct colorings; neither the theorem nor the examples depend on a large census.

**Replay commands (verification campaign).** Python 3, standard library only; **SANITY-ONLY** (the theorem is proved by hand). From this directory:

- `python3 checks/ferrers_two_width_construct.py` (< 0.1 s) prints five shapes with their dominant profiles, e.g. `shape groups (4, 2, 5, 7) dominant profile [6, 6, 6, 6, 6, 4, 4, 4, 4]`, ending with `shape groups (2, 6, 5, 5) dominant profile [7, 7, 7, 7, 7, 7, 2, 2, 2, 2, 2]`; each coloring is asserted proper and of the stated type.
- `python3 checks/ferrers_two_width_profiles.py` (~0.2 s) prints `direct enumeration confirms 411 color profiles on all tested boards with area≤12`: for all $`1\le B,C,D,E\le3`$ with area $`\le12`$ it compares the set of profiles allowed by the theorem (with $`F`$ computed from all vertex cuts) against all proper colorings.
