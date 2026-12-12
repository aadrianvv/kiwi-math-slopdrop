> **ID:** `Wave 41.6` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2014
> **Target / Source:** [MathOverflow 181224](https://mathoverflow.net/q/181224)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/bigram-trail-determinant.py`](checks/bigram-trail-determinant.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Independent overlapping work: the same kind of exact formula (row-summed weighted matrix-tree minor with a degree-balance coefficient, exp(O(n log n)) cost) is Theorem 1 of Z. He, Zenodo 10.5281/zenodo.25030142 (10 Dec 2026), which also proves the full asymptotic A(n) ~ 2n(n!)^n (Theorem 3), stronger than the lower bound here. Trail model and maximum-length determinant: Ventullo and McKay, comments on MO 181224 (2014). Left to Solve PR #42187 (2026-11-28) is an inclusion–exclusion over nested edge subsets (3^(n^2) terms), flagged there as a mis-stated version.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.25030142](https://doi.org/10.5281/zenodo.25030142)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED (proof correct; the formula and a stronger asymptotic are in a December 2026 preprint, see Prior work) — [report](../../../review/reports/wave-41-6.md)

---

# A degree-vector determinant formula for words without repeated bigrams

This answers [Huggins's 2014 question, MathOverflow 181224](https://mathoverflow.net/questions/181224), by its exact-formula alternative. For the number A(n) of words over n letters with no repeated nontrivial substring, the formula uses (n^{O(n)}) arithmetic operations rather than enumerating words or all (2^{n^2}) subdigraphs. Separately, we show that the words using almost every bigram already give (A(n)=Ω(n(n!)^n)). We do not claim a first-order asymptotic for A(n).

## Statement

*Source question* (MO 181224, P. M. Huggins, 18 Sep 2014): for an alphabet of size n let A(n) be the number of strings, including the empty string, in which no substring of length greater than 1 occurs more than once (occurrences may overlap; so `000` and `1010` are excluded); the asker gives A(1..5) = 3, 25, 1885, 3636297, 327094648711 (OEIS A246536) and asks for "a combinatorial formula (either closed form or in terms of somewhat tractable summation etc.), or similarly … an asymptotic formula G(n) such that lim A(n)/G(n)=1".

*Theorem.* (a) For every n ≥ 1, A(n) equals the right-hand side of the support-sum formula below, built from the coefficients K_q(d,e;t) of the row-summed determinant; it can be evaluated in n^{O(n)} arithmetic operations. (b) For each fixed r ≥ 0, the number W_r(n) of words using exactly n^2 − r distinct bigrams satisfies W_r(n)/(n!)^n → r+1 as n → ∞. (c) A(n)/(n(n!)^n) is bounded below by a positive constant for all large n.

Part (a) answers the exact-formula alternative; the relative-asymptotic alternative is not answered here (see Prior work: it is answered by He's preprint, A(n) ~ 2n(n!)^n).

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

For the stated complexity, use a coefficient ring truncated at degree q in each variable: every discarded exponent is too large to contribute. It has ((q+1)^q) entries; multiply naively in ((q+1)^{2q}) arithmetic operations. Even expanding the determinant by all ((q-1)!) permutation terms, with at most ((q+1)^q) choices of degree vectors, takes (q^{O(q)}) operations. One can instead use a row-subset determinant DP. The [replay](checks/bigram-trail-determinant.py) uses the permutation expansion and small capped polynomials, checks against direct listing through n=3, and reproduces the published values through n=5 when run with argument `5` (see Reproducibility).

## Almost-full words grow beyond the full-length lower bound

Let (W_r(n)) count words using exactly (n^2-r) distinct edges. (W_0(n)=(n!)^n) by the last-exit formula for the full looped digraph and Cayley's formula. For every fixed (r ≥ 0),
```text
W_r(n)/(n!)^n → r+1.
```
To see this, the omitted edges either form a balanced digraph or have one vertex of net outdegree 1 and one of net indegree 1. In the closed case the largest possible number of active omitted vertices is r, attained only by a union of vertex-disjoint directed cycles (allowing loops). The number of these is ((n)_r) (choose the vertices and permute them). In the open case the largest possible count is r+1, attained exactly by a nonempty simple directed path plus vertex-disjoint directed cycles. For each of the r path lengths this gives ((n)_{r+1}) choices. Other configurations have one fewer vertex and thus lower order for fixed r. With r fixed, the proportion of complete-graph rooted trees avoiding the forbidden arcs is (1+O(r/n)), uniformly in t and the arcs: each arc belongs to at most the proportion (2/n) of uniformly oriented Cayley trees toward t. The last-exit factorials give a factor (n^{-r}(1+O_r(n^{-1}))) for closed omissions (including the n possible roots), and (n^{-r-1}(1+O_r(n^{-1}))) for open omissions (terminal fixed by the missing path). These facts give the stated limit.

For the vertex-disjoint omissions alone, the factorial ratio is bounded below by (n^{-r}) in the closed case and (n^{-r-1}) in the open case: each missing outdegree is at most one, so one divides by at most n for every such vertex, and loses the factor n for choice of root in the open case. Tree survival is at least (1-2r/n). For (r ≤ ⌊√n⌋) the falling factorial ratios ((n)_r/n^r) and ((n)_{r+1}/n^{r+1}) are bounded below by an absolute positive constant for all sufficiently large n, by bounding (Σ_{i ≤ r} i/n) in their logarithms. Thus in that range (W_r(n)/(n!)^n ≥ c(r+1)); summation yields the claimed (Ω(n(n!)^n)). In particular no constant multiple of the number of full-length words is asymptotically correct for the full count.

## Prior work and what is new

- **Model and classical tools.** The reduction to directed trails in the complete digraph with one loop per vertex was pointed out in the comments to the question (K. Ventullo, and B. McKay, who also noted that the number of maximum-length trails is a determinant), 19 Sep 2014. The last-exit count is the BEST theorem (van Aardenne-Ehrenfest–de Bruijn 1951; Smith–Tutte 1941) in its open-trail form; the directed matrix-tree theorem is Tutte's (1948). W_0(n) = (n!)^n is the classical maximum-length count.
- **The exact formula and the asymptotic are in a December 2026 preprint.** Z. He, *Counting words without repeated bigrams: an exact determinant and a Rayleigh deficit law*, Zenodo 10.5281/zenodo.25030142 (10 December 2026). Its Section 2 proves the same last-exit count (1) for open and closed trails; its Theorem 1 is an exact formula A(n) = 1 + 2n + Σ_k binom(n,k)[k C_k + k(k−1) O_k] obtained, as here, by summing the outgoing edge choices row by row inside the weighted out-Laplacian minor at a fixed root and enforcing degree balance by coefficient extraction (He absorbs the last-exit factorials into the row sums and uses Laurent weights z_i/z_j, where this file sums over outdegree vectors outside the determinant and extracts the indegree monomial), with an exp(O(n log n)) bit-complexity bound. Its Theorems 2–3 prove A(n) ~ 2n(n!)^n and, for r/√n → x, O_n(r)/(r(n!)^n) → e^{−x²/4} for the unequal-endpoint words of deficit r; the case x = 0 contains the open-trail part of the fixed-r limit (b) above, and Theorem 3 supersedes the lower bound (c). The same theorem as (a) is therefore in He's preprint; the repository records no drafting date for this file, and He's record is dated one day after the repository's initial release (9 Dec 2026).
- **Left to Solve.** [Left to Solve PR #42187](https://lefttosolve.com/p/mo-181224) (2026-11-28, Lean-checked) proves an inclusion–exclusion identity over pairs of edge subsets with adjacency-matrix powers; the site's own statement check marks it as a mis-stated (too weak) version of the question, since its displayed evaluation is a double sum over nested edge subsets D ⊆ T of the n^2 bigrams (3^{n^2} pairs).
- **What this file adds.** An exposition of the determinant-coefficient formula in outdegree-vector form with a small replay, and the fixed-r limit (b) including the closed-trail term (n)_r/n^r → 1, which He's preprint bounds but does not state. Neither is a new answer to the question beyond He's preprint.

The OEIS entry A246536 (revision of 21 Jan 2026) gives only the five initial values and the de Bruijn lower bound.

## Reproducibility

Computation role: **SANITY-ONLY** — no step of the proof depends on a computation; the script evaluates the formula of part (a) and compares it with the asker's values.

- `python3 checks/bigram-trail-determinant.py` (default argument 3): formula for n = 1, 2, 3, each compared with a direct depth-first enumeration of trails and with A246536; prints `1 3`, `2 25`, `3 1885`; about 0.1 s.
- `python3 checks/bigram-trail-determinant.py 5`: formula for n = 1..5, compared with A246536 (direct enumeration only for n ≤ 3); last line `5 327094648711`; about 22 s on one core (verification campaign, Python 3.13). Larger arguments are not supported: the script has no reference value beyond n = 5 (it would end with an `IndexError` after computing every term first).

Standard library only.
