# Piecewise-affine suffix signs sharpen the universal B8 lower bound

**General partial result, not exact order.** The strip framework in [density-race-superlinear-lower.md](density-race-superlinear-lower.md) in fact gives

```math
\nu(H)\gg H^{3/2}/\sqrt{\log H}.
```

The old proof encoded all values of the late size sequence. Here only the signs of pairwise comparisons are counted. The upper bound remains O(H²).

Use the same notation and hypotheses H large, R≤H/8, B≤H/32, and suffix h=h₀,...,H, where h₀=ceil(H/2). Specifically, normalized dense sets |A|≥K have D≤N, and their hA fills the central interval [RD,(h−R)D], with R=ceil(4N/K). In a lower or reflected upper strip [0,RD−1], B=ceil(8RN/H) bounds the small generators, g is their gcd when at least one is positive, m is their scaled maximum, and W=m². Work in a fixed residue modulo g and use the scaled integer line. One initial core group comprises an interval

```math
I_i(h)=[L_i,mh+U_i]
```

along with a fixed left fringe contained in [L_i−W,L_i−1] and a fixed right fringe translated by mh, contained in [mh+U_i+1,mh+U_i+W]. This is exactly the group decomposition already proved; its fringe points, not necessarily every point in these bands, are independent of h in the designated coordinate. The group count J across all residues of that strip is O(B/m). If there are no positive small generators the defect is constant and needs no group analysis.

## Each dense size sequence has O(B) affine pieces

Order the initial groups in one residue from left to right. At h₀ distinct cores are separated by an integer gap, and each core has length at least mH/4. Therefore consecutive L_i and consecutive U_i are both spaced by at least mH/4≥8W (we use m≤B≤H/32). Write R_i(h)=mh+U_i. The cap for the strip in this residue is the fixed integer C=floor((RD−1−r)/g); the lower boundary is zero, and no fringe falls below zero because all anchors have scaled coordinate v≥0.

Declare h bad for this residue if either

```math
|R_i(h)-L_{i+1}|\le 2W+1
\quad\text{for two consecutive initial groups,}
\qquad\text{or}\qquad
|R_i(h)-C|\le W+1
\quad\text{for a group.}
```

Each window contains O(W/m+1)=O(m) integers, uniformly. No comparison changes sign between consecutive good h: its value moves by m, smaller than the width of its bad interval.

At any good h, adjacent groups satisfy one of two alternatives:
- R_i(h)<L_{i+1}−2W−1: the full fringe supports of these two groups are disjoint. Since starts and ends are in increasing order, no other initial group crosses this separation.
- R_i(h)>L_{i+1}+2W+1: the cores overlap. In any maximal run of such overlaps, its cores fill one interval from the first group's L to the last group's R(h). The spacing >W guarantees only the first group can have points below this interval and only the last group can have points above it. Hence the run is itself one interval with a fixed left fringe and a moving right fringe.

The separation pattern is constant through any interval of consecutive good h. For each run, if the cap lies before its fixed L then the clipped count is fixed (possibly a piece of the fixed left fringe). Otherwise the whole left fringe survives; the core is either clipped at C, making a fixed count and killing the right fringe, or lies wholly below C, in which case the whole right fringe survives and the core count is affine in h. No partial moving-fringe clipping occurs at good h because the cap comparison for the last group excludes it. The status of this comparison is constant through an interval of consecutive good h. Thus the strip count is affine on every such interval. This also covers a cap lying before all groups, or in a gap.

The union of bad h over all groups and residues has cardinality O(Jm)=O(B) in each strip. Across both strips, dense |hA| equals the central affine total hD+1 minus the two defects, and is affine on maximal intervals of good h. Assign each individual bad h its own singleton piece (any value on a singleton is affine). Hence the complete size sequence on the suffix is piecewise affine on at most s=O(B+1) consecutive pieces, with an absolute constant, regardless of the actual coefficients.

## Count patterns rather than count values

Let M=H−h₀+1 be the suffix length, and let P_s be the maximum, over fixed real sequences (b_h) on it, of the number of strict signs of f(h)−b_h attainable by real-valued sequences f affine on at most s consecutive pieces. For a fixed piece of length t and unspecified affine function f(h)=u h+v, the t lines u h+v=b_h partition the plane of parameters into at most 1+t(t+1)/2≤(t+1)² open regions, each carrying one strict sign pattern. Only strict signs are relevant.

For a fixed partition into q pieces of lengths t_i, the number of signs is therefore at most

```math
\prod_{i=1}^q(t_i+1)^2 \le (1+M/q)^{2q}
```

by AM–GM. There are binom(M−1,q−1) such partitions. For 1≤s≤M the sum over q≤s is bounded by

```math
P_s\le \exp\big(O(s\log(1+M/s))\big).
```

For example binom(M−1,q−1)≤binom(M,q)≤(eM/q)^q, the function q log(1+M/q) is increasing, and the extra factor s from summing is absorbed. All constants are absolute.

Now set

```math
K=\left\lfloor H/(100\log H)\right\rfloor,\qquad
N=\left\lfloor c\,H^{3/2}/\sqrt{\log H}\right\rfloor.
```

For large H and small absolute c>0, R=O(N log H/H)=o(H) and B=O(N²log H/H²+N/H+1)=O(c²H)+o(H), so the strip assumptions hold. Put S=(N+2)^(K+1)≤exp(H/40) as an upper bound on the number of sparse sets (cardinality <K). Let s be an absolute integer upper bound C₀(B+1) for the dense piece count. Choose c small enough that

```math
\log P_{2s} \le O(s\log(1+H/s)) \le H/10
```

for large H; this is possible because x log(1+1/x) tends to zero as x→0. In particular 2s≤M.

- Sparse–sparse comparisons yield at most S² suffix sign patterns.
- Mixed sparse–dense comparisons yield at most 2SP_s: fix the sparse sequence as b_h, use the affine-pattern bound uniformly in that sequence, and count both orders.
- Dense–dense comparisons yield at most P_{2s}, now with b_h=0, since the difference is piecewise affine on the common refinement of the two interval partitions, with at most 2s pieces.

For c as chosen the sum of these quantities is <2^M for large H. Thus at least one strict suffix pattern cannot be realized; any full pattern extending it also fails. This proves the claimed lower bound, still short of matching the existing quadratic upper bound.

**Scope and priority.** This does not assume equal set cardinalities or diameters, and does not rely on empirical oscillation patterns. It uses the same primary source and scoped priority screen as the initial proof; no known superlinear lower with this scope surfaced there. This is a tightening of that partial bound, not a separate result count.
