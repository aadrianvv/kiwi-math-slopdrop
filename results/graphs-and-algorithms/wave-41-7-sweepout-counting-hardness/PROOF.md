> **ID:** `Wave 41.7` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2022
> **Target / Source:** [MathOverflow 419579](https://mathoverflow.net/q/419579)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/sweepout-hardness-replay.py`](checks/sweepout-hardness-replay.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** [Arenas–Schild–Subercaseaux, v1 §7](https://arxiv.org/html/2606.29157v1#S7) already prove split-graph #P-completeness with the same clique modification and rooted-to-unrooted leaf gadget. The draft and replay are retained for verification and exposition only.
> **Epistemic Status:** AI-assisted verification companion to a known result. Not a new solution or a new hardness method.

---

# Counting connected vertex orderings on split graphs: verification companion

**Theorem.** Counting deletion orders of vertices of a connected graph that never disconnect the remaining nonempty graph is #P-complete under polynomial-time Turing reductions, already on connected split graphs. This addresses the efficiency question in [Thurston, MO419579](https://mathoverflow.net/questions/419579): unless FP=#P there is no polynomial-time exact algorithm on arbitrary graphs or even split graphs. A public Lean proof already has the direct subset recursion; that recursion is not new here.

Reverse the deletion order: equivalently, count orderings whose nonempty prefixes induce connected graphs. Verification is polynomial-time, proving membership in #P. We reduce counting exact covers by 3-sets (#X3C), a standard #P-complete problem, e.g. [Hunt–Marathe–Radhakrishnan–Stearns](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Lichtenstein/Lichtenstein2.pdf#page=15).

## Obtain the rooted count from unrooted split-graph instances

Let H have N vertices, with desired initial vertex r in the clique of a split representation. Add L independent leaves at r. A connected-prefix order either has no leaf before r, or starts with one leaf then immediately r. Deleting the new leaves gives a valid connected order of H. For a fixed underlying order with r at position p, the number of placements of L labelled leaves after r is (L! binom(N−p+L, N−p)). If p=1 the alternative with a leaf before r contributes (L! binom(N+L−2, N−1)): choose the first leaf, place the remaining ones freely after r, and retain the ordering of the base vertices. This term at L=0 is zero for N≥2. The augmented unrooted count divided by L! is therefore a polynomial of degree at most N−1 whose leading coefficient is (2/(N-1)!) times the number of orders with r first. Evaluating it at L=0,…,N−1 and interpolating recovers the rooted count. The new leaves belong to the independent part, so every queried graph is still a connected split graph.

## Recover the exact-cover count from a rational function

The instance consists of M=3h elements and N distinct indexed candidate 3-sets. If any element is uncovered or N<h, return zero directly. Build a clique on the N candidate vertices and r. For each of the M elements add m independent copies, joined precisely to its candidate neighbors, not to r. Taking r first, an order is valid if and only if every copy is after at least one of its adjacent candidate vertices. Let (P(m)) be the rooted count divided by ((N+mM)!), the conditional probability of this event in a uniform ordering of all the nonroot vertices.

Assign independent uniform times in [0,1] to the nonroot vertices. For a fixed candidate order (π), write (c_j) for the number of elements whose first covering candidate is the jth in that order. Given their ordered times (x_1 < ⋯ < x_N), integrating the copy times gives (Π_j (1-x_j)^{m c_j}). Integration over the ordered simplex, substituting (y_j=1-x_j) and integrating (y_N,y_{N-1}, …, y_1) in order, gives
```text
 P(m)=Σ_{π ∈ S_N} Π_{j=1}^N [1/(N−j+1 + m C_j(π))],
 C_j(π) = Σ_{i=j}^N c_i.
```
Thus (C_j) is the number of still-uncovered elements just before the jth candidate. This identity was integrated with the uniform joint density one on each permutation simplex, so there is no additional factor of (N!).

For any candidate ordering, reaching full cover takes at least h candidates. Every term in the sum is (O(m^{-h})), and terms taking more than h candidates vanish after multiplication by (m^h) and passage to the limit. A successful first h candidates are exactly an exact cover, so (C_j=3(h-j+1)) for (j ≤ h); thereafter (C_j=0). For each exact cover there are (h!(N-h)!) orders of the candidates with those candidates first. Hence
```text
 lim_{m→∞} m^h P(m)=
 (#X3C · h!(N−h)!)/(3^h h!(N−h)!)
 =(#X3C)/3^h.
```

This limit is recoverable *exactly*, not by numerical evaluation at large m. Take
```text
 Q(m)=Π_{a=1}^N Π_{b=1}^M (a+bm).
```
Each nonconstant factor of a summand denominator divides Q with sufficient multiplicity since each (a=N-j+1) is used at most once in that term. The remaining factors with (b=0) are integer constants. Thus (Q(m)P(m)) is a polynomial over the rationals of degree at most NM. Evaluate it at m=0,…,NM using the rooted-count oracle and recover it by rational interpolation. If q is the leading coefficient of Q, the coefficient of degree (NM-h) in QP is exactly (q · (#X3C)/3^h); this remains valid if that coefficient is zero. All queried graphs have polynomial order, and all factorials, products and interpolation denominators have polynomial bit lengths. The reduction is therefore polynomial-time in the usual bit model. It uses only connected split graphs; every copy has at least one neighbor by the initial uncovered-element test.

## Scope and known work

The original question asks for a reasonable way to compute this count. This note gives a complexity proof and an exact replay, not an efficient general counting algorithm. The split-graph construction, exact-cover amplification and leaf-based interpolation are already in [Arenas–Schild–Subercaseaux, v1 §7](https://arxiv.org/html/2606.29157v1#S7); see also [v2 §8](https://arxiv.org/html/2606.29157v2#S8). The [public formal subset recursion](https://lefttosolve.com/p/mo-419579) is another known approach.

The [replay](checks/sweepout-hardness-replay.py) compares the rational formula to independent subset counts at m=0,1,2, checks the exact-cover leading coefficient on both positive and zero-cover cases, and checks extraction of a rooted count by finite differences in the number of added leaves.
