# Three exact cutoff values for square fibres in a symmetric group

This is a supplementary bound for the signed Specht-square certificate. It does **not** close a degree by itself. The argument is elementary; no claim of novelty is made. For the classical cycle formula for square roots see [Adin, Postnikov and Roichman, *Combinatorial Gelfand Models*, §3](https://math.mit.edu/~apost/papers/GelfandModels.pdf#page=6).

Let $r(g)=|\{x\in S_n:x^2=g\}|$ and let $I_n=r(1)$ be the number of involutions, including the identity. Write $(3),(2,2),(5)$ for the classes of a single 3-cycle, two disjoint transpositions, and a single 5-cycle respectively, with all remaining points fixed. Then

| omitted classes | exact maximum on the other classes | attained at | sufficient range proved here |
|---|---:|---|---|
| identity | $I_{n-3}$ | $(3)$ | $n\ge5$ |
| identity and $(3)$ | $2I_{n-4}$ | $(2,2)$ | $n\ge9$ |
| identity, $(3)$ and $(2,2)$ | $I_{n-5}$ | $(5)$ | $n\ge20$ |

These are exact maxima, not uniqueness assertions. For the research degrees $26$–$64$ every row applies. There is no class-table enumeration in the proof.

## Counting facts

The recurrence $I_s=I_{s-1}+(s-1)I_{s-2}$ gives monotonicity and $I_s\ge2I_{s-1}$ for $s\ge2$: indeed $I_{s-1}\le(s-1)I_{s-2}$. Also $I_s\ge4I_{s-1}$ for $s\ge13$. For $D_s=I_s-4I_{s-1}$ one has $D_{13}=7896$, $D_{14}=116464$, and $D_s=D_{s-1}+(s-1)D_{s-2}+4I_{s-3}$.

Fix a cycle of length $j$ in $g$, and write $a$ for the number of $j$-cycles. A square root preserves that cycle alone (exactly one choice, possible only at odd $j$), or pairs it with another $j$-cycle ($j(a-1)$ choices for the partner and interlacing). The remainder is again the same root-counting problem, on $n-j$ or $n-2j$ letters. In particular $r(g)\le I_n$ for every $g$: by induction the two terms are at most $I_{n-1}$ and $(n-1)I_{n-2}$. Below, terms for impossible partners are simply absent.

## First maximum

Use strong induction, taking $j\ge2$ maximal among moved cycle lengths. If $j\ge4$ with no partner the bound is immediate. Otherwise the two terms are at most $I_{n-4}$ and $(n-4)I_{n-5}$, whose sum is $I_{n-3}$.

If $j=3,a=1$, the single term is at most $I_{n-3}$, with equality for one 3-cycle. If $a\ge2$ and $n\ge8$, the single branch leaves another 3-cycle, so costs at most $I_{n-6}$ by the nonidentity induction hypothesis. The other branch costs at most $3(a-1)I_{n-6}$. Their sum is at most $(n-2)I_{n-6}\le I_{n-3}$, by $I_{n-4}\ge2I_{n-6}$ and the involution recurrence. For $n=6,7$ with two 3-cycles, the answer is $4$.

If $j=2$, an odd number of transpositions gives no roots. Two transpositions give $2I_{n-4}\le I_{n-3}$. For four or more and $n\ge9$, pairing a designated transposition leaves a nonidentity permutation, hence gives at most $(n-2)I_{n-7}\le I_{n-3}$ by the same recurrence bound. The only remaining small case is $2^4$ at $n=8$, with $12\le I_5$ roots.

## Second maximum

Take $n\ge9$. A cycle $j\ge5$ contributes at most $I_{n-5}+(n-5)I_{n-6}=I_{n-4}$. At $j=4$ the single case vanishes and the double case costs at most $(n-4)I_{n-8}\le I_{n-4}$.

A single 3-cycle with any other moved points has at most $I_{n-6}$ roots by the first maximum. Two or more have at most $(n-2)I_{n-6}\le2I_{n-4}$, as in the preceding proof. If all moved cycles have length two, exactly two transpositions attain $2I_{n-4}$; at least four cost at most $(n-2)I_{n-7}\le2I_{n-4}$.

## Third maximum

Take $n\ge20$. A cycle $j\ge6$ costs at most $I_{n-6}+(n-6)I_{n-7}=I_{n-5}$. A single 5-cycle costs at most $I_{n-5}$, attained when the rest is fixed. With two or more, the single branch leaves a nonidentity permutation, giving $I_{n-8}+(n-5)I_{n-10}\le I_{n-5}$. At $j=4$ the cost is at most $(n-4)I_{n-8}\le I_{n-5}$: expand $I_{n-5}$ and use $I_{n-6}\ge2I_{n-8}$.

If $j=3,a=1$, the remaining permutation is nonidentity, so costs at most $I_{n-6}$. For $a=2$, the two 3-cycles have exactly four roots on their joint support, and at most $4I_{n-6}\le I_{n-5}$ on all letters (fourfold growth). For $a\ge3$, either removal leaves a nonidentity permutation, giving at most $I_{n-6}+(n-3)I_{n-9}\le I_{n-5}$, using $I_{n-7}\ge2I_{n-9}$.

Finally an all-transposition type has zero roots if its transposition count is odd. Four transpositions cost $12I_{n-8}\le I_{n-5}$. For $a\ge6$ even, the double-removal branch still has at least four transpositions, so the **second** maximum gives $2(n-2)I_{n-8}$. This is at most $(n-6)I_{n-7}\le I_{n-5}$ by fourfold growth.

## Use and numerical cross-check

In the root-fibre energy bound of [the checked square-fibre energy inequality](../../KiwiLean/S0047/SquareRootFibreBudget.lean), pin just the identity and the two classes $(3),(2,2)$. The entire remaining twist price is at most the unused source Parseval energy times $I_{n-5}$. Only the source dimension and two nonidentity character values are required. The exact full twist energy ratios for the prescribed source at $n=27,37$ are respectively $1.013322$ and $1.121241$ (rounded). The finer high-fibre diagnostic remains sharper, but is no longer needed to certify this three-class cap. Independent max-product calculations check the asserted maxima at every supported degree; see the attached machine-readable comparison.
