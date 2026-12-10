> **ID:** `Wave 41.6` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2014
> **Target / Source:** [MathOverflow 181224](https://mathoverflow.net/q/181224)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/bigram-trail-determinant.py`](checks/bigram-trail-determinant.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Left to Solve PR #42187 (exponential 2^Theta(n^2) inclusion–exclusion, marked mis-stated); retained scope is the n^O(n) determinant and asymptotic.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# A degree-vector determinant formula for words without repeated bigrams

This answers [Huggins's 2014 question, MathOverflow 181224](https://mathoverflow.net/questions/181224), by its exact-formula alternative. For the number A(n) of words over n letters with no repeated nontrivial substring, the formula uses (n^{O(n)}) arithmetic operations rather than enumerating words or all (2^{n^2}) subdigraphs. Separately, we show that the words using almost every bigram already give (A(n)=Ω(n(n!)^n)). We do not claim a first-order asymptotic for A(n).

## Rooted determinant

A repeated substring of length at least two contains a repeated bigram, so eligible nonempty words are precisely directed trails in the complete digraph on the alphabet with one loop per vertex. A word with at least one edge has an active alphabet, the set of letters appearing along its trail. Fix that alphabet of size q, name the terminal vertex t, and fix starting vertex s. Specify outdegrees (d=(d_i)), with (1 ≤ d_i ≤ q) for (i ≠ t) and (0 ≤ d_t ≤ q); for (s=t) require (d_t>0). The required indegrees are (e=d) if (s=t), and (e=d-𝟙_s+𝟙_t) otherwise. Require (0 ≤ e_i ≤ q).

Write (E_j(X)) for the elementary symmetric polynomial in the indicated alphabet of variables, zero if (j<0) or if (j) exceeds the number of variables. Put
```text
B_{ij}=x_j E_{d_i-1}(X ∖ {x_j})  (j ≠ i),q  X=(x_1, …,x_q).
```
Build the matrix (D) with rows and columns indexed by vertices other than (t), with off-diagonal entries (-B_{ij}), and diagonal entries (D_{ii}=Σ_{j ≠ i} B_{ij}) (including (j=t)). Define
```text
K_q(d,e;t)=[X^e] E_{d_t}(X)det D.
```
The determinant of size zero is 1.

This counts in-arborescences toward t summed over all candidate digraphs with those prescribed degrees. In fact, for each vertex i choose a subset (T_i) of exactly (d_i) outgoing destinations, and assign that choice weight (Π_{j ∈ T_i} x_j). The directed matrix-tree theorem gives the graph tree count as the determinant of the out-Laplacian minor using the chosen rows. By multilinearity its sum over weighted row choices replaces each (𝟙_{{j ∈ T_i}}) by (B_{ij}); the root's independent row choice contributes (E_{d_t}(X)) outside the determinant. Extracting (X^e) restricts indegrees as required. Loops enter the row-choice weight, but not the Laplacian.

## Last exits and the exact answer

For any such digraph, the number of trails using all its edges, beginning at s and ending at t, is its in-arborescence count at t times
```text
F(d;t)=d_t!Π_{i ≠ t}(d_i-1)!.
```
For completeness, the last outgoing edge of every (i ≠ t) in a full trail forms such an arborescence: a cycle of last exits is impossible since the last-exit times would increase around it. Conversely put the tree edge last in each row other than the root, and order other outgoing edges freely. Follow the first unused exit in the prescribed order, starting at s. The degree balances show the walk cannot get stuck anywhere but at t. At that point the unused subgraph would have equal in- and out-degrees; if any nonroot vertex has an unused exit, its last-exit tree edge is unused, and following them to t forces an unused exit at t, a contradiction. This proves the factor for (s=t) as well, and gives zero automatically for inactive disconnected configurations.

Thus, for each q take representative (t=q) and (for q≥2) representative (s=1 ≠ t), and let (C_q) sum (F(d;t)K_q(d,d;t)) over the closed degree vectors, (O_q) sum (F(d;t)K_q(d,d-𝟙_s+𝟙_t;t)) over the open degree vectors. Put (O_1=0). Symmetry gives the formula
```text
A(n) = 1 + n + Σ_{q=1}^n binom(n,q) [q C_q + q(q−1) O_q].
```
The first terms are the empty word and singleton words. Each summand otherwise has exactly the named active support, and every trail yields one word with multiplicity one.

For the stated complexity, use a coefficient ring truncated at degree q in each variable: every discarded exponent is too large to contribute. It has ((q+1)^q) entries; multiply naively in ((q+1)^{2q}) arithmetic operations. Even expanding the determinant by all ((q-1)!) permutation terms, with at most ((q+1)^q) choices of degree vectors, takes (q^{O(q)}) operations. One can instead use a row-subset determinant DP. The [replay](checks/bigram-trail-determinant.py) uses the permutation expansion and small capped polynomials, checks against direct listing through n=3, and reproduces the published values through n=5.

## Almost-full words grow beyond the full-length lower bound

Let (W_r(n)) count words using exactly (n^2-r) distinct edges. (W_0(n)=(n!)^n) by the last-exit formula for the full looped digraph and Cayley's formula. For every fixed (r ≥ 0),
```text
W_r(n)/(n!)^n → r+1.
```
To see this, the omitted edges either form a balanced digraph or have one vertex of net outdegree 1 and one of net indegree 1. In the closed case the largest possible number of active omitted vertices is r, attained only by a union of vertex-disjoint directed cycles (allowing loops). The number of these is ((n)_r) (choose the vertices and permute them). In the open case the largest possible count is r+1, attained exactly by a nonempty simple directed path plus vertex-disjoint directed cycles. For each of the r path lengths this gives ((n)_{r+1}) choices. Other configurations have one fewer vertex and thus lower order for fixed r. With r fixed, the proportion of complete-graph rooted trees avoiding the forbidden arcs is (1+O(r/n)), uniformly in t and the arcs: each arc belongs to at most the proportion (2/n) of uniformly oriented Cayley trees toward t. The last-exit factorials give a factor (n^{-r}(1+O_r(n^{-1}))) for closed omissions (including the n possible roots), and (n^{-r-1}(1+O_r(n^{-1}))) for open omissions (terminal fixed by the missing path). These facts give the stated limit.

For the vertex-disjoint omissions alone, the factorial ratio is bounded below by (n^{-r}) in the closed case and (n^{-r-1}) in the open case: each missing outdegree is at most one, so one divides by at most n for every such vertex, and loses the factor n for choice of root in the open case. Tree survival is at least (1-2r/n). For (r ≤ ⌊√n⌋) the falling factorial ratios ((n)_r/n^r) and ((n)_{r+1}/n^{r+1}) are bounded below by an absolute positive constant for all sufficiently large n, by bounding (Σ_{i ≤ r} i/n) in their logarithms. Thus in that range (W_r(n)/(n!)^n ≥ c(r+1)); summation yields the claimed (Ω(n(n!)^n)). In particular no constant multiple of the number of full-length words is asymptotically correct for the full count.

## Prior-art boundary

The pair-simple-trail observation, directed matrix-tree theorem and BEST/last-exit count are classical. The new exact part here is replacing the enumeration of all allowed subdigraphs with one column-degree coefficient of a row-summed determinant for each outdegree vector, giving the (n^{O(n)}) formula. [OEIS A246536](https://oeis.org/A246536/internal) supplies the initial values and only a de Bruijn lower bound; the source explicitly asks for a tractable summation *or* a first-order asymptotic. Searches by title, question number, OEIS number, digraph trails and BEST did not locate the same coefficient formula or the near-full result. Priority is provisional.

[Left to Solve's partial/formal record](https://lefttosolve.com/p/mo-181224) displays a distinct powerset-of-powerset walk-inclusion–exclusion formula over all pairs. It is not the degree-vector determinant compression above; a direct evaluation of the displayed triple sum uses (3^{n^2}) pairs of subsets before the matrix walk operations. Accordingly, the original question has a prior formal replacement formula on record, not a clean claim that no exact identity of any sort existed.
