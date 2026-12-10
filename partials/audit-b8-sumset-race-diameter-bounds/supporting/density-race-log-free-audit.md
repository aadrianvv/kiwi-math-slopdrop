# Log-free B8 lower bound by a small-doubling split

**Independently checked tightening:** the established strip-and-affine mechanism yields the unconditional universal lower bound

```math
\nu(H)\gg H^{3/2}.
```

This is still a partial result against the existing O(H²) upper bound, not a separate problem solved. The earlier entropy, definitions and scope are in [density-race-affine-entropy-addendum.md](density-race-affine-entropy-addendum.md).

Fix small absolute constants η,c>0 to be chosen in that order. Write N=floor(c H^(3/2)), n=N+1, and m=floor(ηH). Call A⊂[0,N] small-sumset if |2A|≤m. This includes empty and singleton sets for large H.

## Count all small-sumset sequences without any cardinality restrictions

Use [Campos, *On the number of sets with a given doubling constant*, Theorem 4.2](https://arxiv.org/pdf/1811.05793#page=7), Israel J. Math. 236 (2020). For |Y|=n, m≥(log n)^2 and fixed 0<ε<1/4, that theorem gives a family of at most exp(O_ε(√m (log n)^(3/2))) pairs (C,V), with C⊂Y+Y and V⊂Y, such that every A⊂Y with |2A|≤m lies in at least one V. (Apply its coverage property with I=2A.) Moreover |C|≤m and each pair satisfies either |V|≤m/log n or at most ε²|V|² ordered pairs of V sum outside C.

Choose ε=1/10. In the latter case at least (1−ε²)|V|² pairs sum into C, and every fixed sum has at most |V| representations because the first summand determines the second. Hence |V|≤m/(1−ε²); the same bound holds in the former case for n large. Counting **all** subsets of V, the number of possible small-sumset sets A is therefore no more than

```math
\exp\!\left(O(\sqrt m(\log n)^{3/2})+\frac{m\log2}{1-\epsilon^2}\right)
=\exp(O(\eta H)+o(H)).
```

The equality holds for fixed η,c as H→∞. This application avoids using a small-doubling ratio result whose error might depend on varying |A|. Choose η small enough that the displayed bound is at most exp(H/40) for H large.

## Central interval for every remaining set via 2U

If |2A|>m, translate and gcd-normalize A, preserving all |hA| including |2A|; it now has endpoints 0,D with D≤N and gcd 1. Put U=A mod D. The residues of 2A are exactly 2U. The interval [0,2D] has at most three representatives per residue, with three possible only at residue zero, so |2U|≥|2A|/3>m/3. The set 2U generates the residue group since it contains U.

Set J=ceil(6N/m) and R=2J. By Kneser, J(2U) is the entire group. If it were proper with stabilizer T, the generating set 2U would meet at least two T-cosets, giving

```math
|J(2U)|\ge |T|+J(|2U+T|-|T|)
\ge |T|+J|2U|/2>D.
```

This is impossible. Thus every residue has an R-term representative y∈[0,RD]. As usual, adding copies of D and padding by 0 proves that hA contains [RD,(h−R)D] for h≥2R.

With B=ceil(8RN/H), one has uniformly R=O(N/m+1)=o(H) and

```math
B=O\left(\frac{N^2}{mH}+\frac NH+1\right)
=O(c^2 H/\eta)+o(H).
```

Choose c small after fixing η to ensure B≤H/32 and make B/H arbitrarily small. For suffix h from ceil(H/2) to H, the earlier strip proof now applies verbatim: both fringes use at most H/8 large terms, the small-generator powers are structured, and the infinity of possible coefficient values is immaterial because |hA| is affine on at most O(B+1) consecutive pieces.

## Mix all pairs correctly

Let M=H−ceil(H/2)+1 and let s=O(B+1) bound the number of affine pieces. The affine comparison result bounds the number of strict signs of a piecewise-affine sequence with at most s pieces compared against any fixed real sequence by P_s≤exp(O(s log(1+M/s))). Two piecewise-affine sequences have a difference with at most 2s pieces. Let S_count≤exp(H/40) denote the previous small-sumset bound. Thus the number of all strict suffix patterns is at most

```math
S_\mathrm{count}^2+2S_\mathrm{count}P_s+P_{2s}.
```

Choose c small enough that P_{2s}≤exp(H/10) for large H, possible since x log(1+1/x)→0 as x→0 and s/H=O(c²/η)+o(1). The total is <2^M. A missing strict suffix pattern cannot extend to any realizable full pattern, which proves the claimed lower bound.

## Priority/parameter audit and beyond

Campos's theorem has n as the ambient number of integers here, not the size of A; its condition m≥(log n)^2 and its exponent hold with n=N+1, m≈ηH, ε fixed. The same derivation for all sizes ensures uniformity, deals with empty and degenerate cases and removes any ambiguity about the exact ratio theorem. The source [Fox–Kravitz–Zhang, EJC 33(1) (2026), §1.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i1p56/pdf/#page=3) states the general diameter lower bound H+1. No exact or superlinear solution was located in the earlier scoped searches; the new bound uses Campos as an ingredient, not a result of that paper.

This argument balances the entropy exp(O(m)) on one side and B≈N²/(m H) on the other. The container counting itself cannot extend to m≫H: already every subset of an arithmetic progression of length floor(m/2) has sumset at most m, yielding exp(Ω(m)) actual sets. (These examples may have few late size sequences, so this is not a barrier against a sharper structural argument.) Simply switching to 3A, 4A, or larger fixed multiples also does not improve the order unless one proves a new entropy statement exploiting the timetable itself or a genuinely accelerated residue covering theorem after excluding low-complexity sets.
