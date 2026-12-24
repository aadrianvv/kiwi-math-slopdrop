# A degree-sequence hole in dimension ten

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r513.md). This is not peer review or formal verification.

*Research draft; proposed proof pending external review.*

Let $C_d=\{0,1\}^d\setminus\{0\}$. The degree sequences of simple hypergraphs on $[d]$, without a uniformity constraint, are the sums of subsets of $C_d$. Their convex hull is
$$
 \mathscr Z^d=\sum_{v\in C_d}[0,v].
$$
[Bach, Eisenbrand and Pinchasi, Theorem 6 and end of §3](https://arxiv.org/pdf/2305.06732#page=11) give an integer point that is not a degree sequence for $d\ge98$ and ask whether their dimension is minimal. They also report computational experiments for $d\le9$. A dimension-17 nonuniform hole already follows by combining [Liu's 16-vertex 3-uniform hole, Proposition 2.2 and Theorem 2.3](https://arxiv.org/pdf/1201.5989#page=2) with the one-vertex lift in [Bach–Eisenbrand–Pinchasi, Lemma 3](https://arxiv.org/pdf/2305.06732#page=11): expose with weights $(-3,1,\ldots,1)$, force the positive generators, and lift each 3-edge with the new vertex. The construction below improves this bound further, to ten, by a smaller instance of the exposed-face method with a parity obstruction. We do **not** prove minimality.

**Theorem.** For every $d\ge10$, $\mathscr Z^d$ has a lattice point that is not a degree sequence.

**Proof.** In dimension ten take
$$
 w=(-4,-1,-16,-24,18,-36,13,30,-15,8).
$$
Let $P$ be the sum of the $v\in C_{10}$ with $w\cdot v>0$, and let $Z$ be the set of $v\in C_{10}$ with $w\cdot v=0$. The lattice point will be
$$
 P+b,\qquad b=\tfrac12\sum_{v\in Z}v=(2,2,2,2,3,2,3,3,3,3).
$$
This choice is in $\mathscr Z^{10}$ and maximizes the linear functional $w$. Consequently every subset representation must use **all** vectors of positive weight, none of negative weight and a subset of $Z$ summing to $b$.

Here is the full zero-weight computation. Use $A$ for coordinate 10, and a string of indices for a support. The three columns of supports give the intersections with $\{5,7,8,A\}$, $\{1,2,3\}$, and $\{4,6,9\}$, respectively.

| Positive sum | Positive support | First negative block | Second negative block |
|---:|:---:|:---:|:---:|
| 21 | 7A | 123 | $\varnothing$ |
| 31 | 57 | 3 | 9 |
| 39 | 57A | $\varnothing$ | 49 |
| 43 | 78 | 1 | 49 |
| 51 | 78A | $\varnothing$ | 69 |
| 56 | 58A | 12 | 69 |
| 56 | 58A | 23 | 49 |
| 56 | 58A | 13 | 6 |
| 61 | 578 | 2 | 46 |

For exhaustiveness, the positive-block subset sums in increasing order are
$$
 0,8,13,18,21,26,30,31,38,39,43,48,51,56,61,69.
$$
The two blocks of negative magnitudes have subset sums, respectively,
$$
 (0,1,4,5,16,17,20,21),\qquad (0,15,24,36,39,51,60,75).
$$
All three lists are repetition-free. Matching a nonzero entry of the first list to a sum from the last two gives precisely the table.

Summing the incidence vectors in the table gives $2b$. Each row meets
$\{3,6,8,9,10\}$ in an even number of indices, whereas the corresponding coordinate sum in $b$ is $13$. This rules out the required subset. For $d>10$ append zero coordinates: every realizing edge would have to avoid all new vertices. $\square$

## Formalization

The Lean 4 development in `formalization/KiwiLean/R513/` is a **full closure of the ranked ten-vertex statement**. [`KiwiLean.R513.r513_ranked_closure`](../../../formalization/KiwiLean/R513/Closure.lean) exhibits the integer vector `(162,171,126,102,228,58,211,266,129,196)` in the actual `convexHull` of all nonempty-edge simple-hypergraph degree sequences and proves that no such hypergraph realizes it.

[`Basic.lean`](../../../formalization/KiwiLean/R513/Basic.lean) kernel-checks the finite coefficient, weight, zero-edge, and parity certificates. The common weight `7089` forces every positive-weight edge and excludes every negative-weight edge; the nine explicit zero-weight edges and five-coordinate parity then give the contradiction. [`Closure.lean`](../../../formalization/KiwiLean/R513/Closure.lean) converts the integer coefficient certificate into genuine convex-hull membership using mathlib's product convex-hull theorem and the linear edge-incidence image.

Exact scope and the strict two-module, 12-report replay are recorded in [`formalization/R513-SCOPE.md`](../../../formalization/R513-SCOPE.md) and [`formalization/replays/check-r513.sh`](../../../formalization/replays/check-r513.sh). The badge covers the ranked dimension-ten statement; the appendix extension to higher dimensions and minimality of ten are not claimed as formalized here.
