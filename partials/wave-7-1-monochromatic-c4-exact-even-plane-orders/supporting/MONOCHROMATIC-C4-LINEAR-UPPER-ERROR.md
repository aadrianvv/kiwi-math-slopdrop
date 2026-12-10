> **Historical supporting lemma:** Restored as a proof input for [`MONOCHROMATIC-C4-PARITY-REDUCTION.md`](MONOCHROMATIC-C4-PARITY-REDUCTION.md) and [`../PROOF.md`](../PROOF.md). Any older open/weaker status lines in this file are superseded by [`../PROOF.md`](../PROOF.md).

# A linear upper error in the sharp four-cycle asymptotic

**Draft, Wave 7 #1.** With M(n) as in MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md,

```math
M(n) \le n^{3/2}/2 + O(n).
```

Equivalently the minimum packing count is at least n²/8−n^(3/2)/8−O(n). This is an upper bound on the worst leave, not a two-sided O(n) error around the leading term: the lower bound ex(n,C4) need not be within O(n) of n^(3/2)/2 for arbitrary n for anything shown here. The earlier finite comparison with ex(n,C4) remains separately useful.

## Refined exchange inequality near the extremal leave degree

For a host G of density p and its maximum packing leave H, put s_H=2e(H)/n^(3/2). We claim, with absolute C,K>0,

```math
s_H \le 1 - p/C + K n^{-1/2}.
```

Peel H at current degree 10, putting removed vertices back as isolates to get J. This discards at most 10n edges. Let s=2e(J)/n^(3/2), epsilon=max(0,1−s), and let d and A be its degrees and adjacency matrix. The C4-free codegree bound gives sum d²≤n(n−1)+sum d and sum d=O(n^(3/2)), so

```math
\sum_v (d(v)-\sqrt{n})^2 \le 2 \epsilon n^2 + O(n^{3/2}).
```

Hence the number of vertices of degree below sqrt(n)/2 is O(epsilon n+sqrt(n)). Call these vertices low.

In the weighted walk bound (3) of MONOCHROMATIC-C4-MULTICYCLE-EXCHANGE.md, a good pair contributes at most one. A non-good, nonadjacent, distinct ordered pair contributes at most 9/d(u) if its row is nonzero. Its total contribution in rows with d(u)≥sqrt(n)/2 is O(n^(3/2)), and in low nonzero rows it is O(epsilon n²+n^(3/2)) by d(u)≥10. Diagonal terms total O(n). For adjacent terms the summand is (d(u)+d(v)−1)/d(u); the 1 part sums to O(n^(3/2)). The remaining part, summed in high rows, is at most (2/sqrt(n)) sum d²=O(n^(3/2)). In any low nonzero row u, (Ad)_u≤n+d(u) since off-diagonal entries of A² are at most one; dividing by d(u) gives O(n). Hence adjacent terms in low rows are also O(epsilon n²+n^(3/2)). As the left side in that weighted estimate is at least sum d²≥s²n², there are at least

```math
s^2 n^2 - O(\epsilon n^2+n^{3/2})
```

ordered good pairs of J. All are good for H, and at most O(n^(3/2)) ordered good pairs lie in the host G by the multicycle exchange. Therefore p≤1−s²+O(epsilon+n^(-1/2)) ≤ C epsilon+O(n^(-1/2)) (increase C to at least 1). Since s_H−s=O(n^(-1/2)) and s≤1+O(n^(-1/2)), this gives the claimed inequality with possibly larger K, including the case s>1.

## Combine with the sparse-color repair

By MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md, in every coloring one of the maximum-packing leaves is O(n^(6/5)(log n)^(3/5)), uniformly. Consider sequences whose total leave is at least n^(3/2)/2; others already satisfy the claimed upper bound. In such a sequence the other leave is (1/2+o(1))n^(3/2), so its host density p=o(1) by the preceding inequality. In the complementary host, MONOCHROMATIC-C4-SPARSE-COLOR.md gives a leave of at most ex(h,C4)+O(n), where h is the number of vertices of degree greater than n/4 in the sparse host (specifically, use only its blue-side construction). It applies for large n because h≤4pn=o(n). This is at most O(p^(3/2)n^(3/2))+O(n). Thus the total leave is bounded by

```math
(1/2 - p/(2C) + O(p^{3/2})) n^{3/2} + O(n) \\
\le n^{3/2}/2 + O(n).
```

The constants in all steps are absolute; the sparse-density conclusion is uniform over the colorings with total leave at least n^(3/2)/2 (otherwise choose a sequence with sparse density bounded away from zero). This proves the claimed universal estimate.

## Sharp linear correction at even projective-plane orders

For n=q²+q+1 with q an even prime power tending to infinity,

```math
M(n)=\mathrm{ex}(n,C4)+n/2+o(n) = n^{3/2}/2 + 3n/4+o(n).
```

The lower bound is the parity argument in MONOCHROMATIC-C4-SHARP-SECOND-ORDER.md: every complement vertex corresponding to one of the q² nonabsolute projective points has odd complement degree, so at least q²/2 complement edges are left.

For the upper bound choose an extremal coloring for M(n). Because [Füredi's exact value](https://doi.org/10.1006/jctb.1996.0052) is q(q+1)²/2, M(n)≥ex(n,C4)≥n^(3/2)/2 for large q. The previous proof gives one sparse color of density p=o(1), and more precisely

```math
M(n) \le n^{3/2}/2 - (p/(2C))n^{3/2} + O(p^{3/2}n^{3/2}+n).
```

Absorb the p^(3/2) term into half the linear p term when p is small. The lower bound forces p=O(n^(-1/2)). The sparse host therefore has O(n^(3/2)) edges. Set X to the vertices with sparse-color degree above n^(9/10). Then |X|=O(n^(3/5)), and the complementary color on Y=V minus X has minimum degree |Y|−o(n). Repeat the exceptional-vertex construction from MONOCHROMATIC-C4-SPARSE-COLOR.md: maximize packing inside X, then pair each x's complement edges to Y and close them along length-two complement paths in Y, with intermediate load at most 8|X|. Each vertex of Y is an endpoint at most |X| times, so the residual on Y still has minimum degree |Y|−o(n). The leave within X and one unpaired edge per x cost O(|X|^(3/2)+|X|)=o(n).

To fix parity on the core Y, take a maximal matching in the induced graph on its odd-degree vertices and delete its edges. The unmatched odd vertices are independent in that induced graph and hence form a set of size o(n), since every vertex misses only o(n) other vertices. Pair them and delete length-two paths of bounded intermediate load. This deletes at most |Y|/2+o(n) edges in all and fixes every parity. Delete up to three triangles to fix the mod-four count as before; [Taylor](https://arxiv.org/abs/1607.06315) decomposes the core. Thus the complement leave is at most n/2+o(n), while the sparse leave is always at most ex(n,C4), proving the claim. If q is an odd prime power the same upper bound holds, but the polarity parity lower bound does not give a matching linear term.
