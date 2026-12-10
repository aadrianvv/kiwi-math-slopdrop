> **ID:** `Wave 41.2` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2015
> **Target / Source:** [MathOverflow 203962](https://mathoverflow.net/q/203962)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/ferrers_two_width_construct.py`](checks/ferrers_two_width_construct.py), [`checks/ferrers_two_width_profiles.py`](checks/ferrers_two_width_profiles.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Chow et al. (2003 Thm. 3) for wide <=2-width shapes and Chow–Tiefenbruck (2025) for first four objectives; retained scope is nonwide two-width coverage (dominant-profile closure is classic two-color transfer).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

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

## Closed form for the dominant profile

Writing the correction for k explicitly, one has

```math
F(k) = \min\Bigl(B\min(k,C+E)+D\min(k,C),\; C\min(k,B+D)+E\min(k,B),\; k(B+C)\Bigr).
```

For fixed counts of rows and columns selected in the cut, compress both selected sets to first rows and first columns. Nested neighborhoods ensure this can only reduce the residual edge count. The cut cost is separately affine between successive row-type and column-type boundaries, so an optimum exists with each selection either none, the first type, or both types. The cuts with only rows or only columns selected produce the first two displayed terms after minimization; the mixed cut selecting exactly top rows and left columns covers all edges and produces the third. Other mixed cuts include all vertices of one side and are already bounded below by the corresponding one-side cut. Thus each largest-color count is obtained without solving a succession of optimization problems: take the consecutive differences of the displayed formula.

## Constructive replay

The accompanying script `checks/ferrers_two_width_construct.py` (on Windows, run with `python -X utf8 checks/ferrers_two_width_construct.py`) implements both stages of the proof: integral augmenting paths for the two-resource network, followed by repeated regular-bipartite matchings for the cluster detachment. It emits and verifies example colorings, including a nonwide shape ((9^4,2^5)) with five colors of size six and four of size four, and shape ((3,2,2)) with profile ((3,2,2)), where the column constraint is genuinely active. Separate exhaustive tiny-board checks compare the characterized set of profiles with direct colorings; neither the theorem nor the examples depend on a large census.
