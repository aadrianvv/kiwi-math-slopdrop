> **ID:** `Wave 47.4` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2022
> **Target / Source:** [MathOverflow 428283](https://mathoverflow.net/q/428283)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Exact computability via Kac–Ward is prior; retained scope is the four-sector order-n asymptotic.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-47-4.md)

---

# Sparse exact-size homology sectors on the square torus

**Answer at the mod-two geometric-cycle scope of [Sanchayan Dutta, MathOverflow 428283 (2022)](https://mathoverflow.net/questions/428283/counting-homologically-non-trivial-and-trivial-cycles-in-n-times-n-square-lat).** A cycle means a mod-two 1-cycle, i.e. an edge set of even degree at every vertex; it can have multiple components. This matches the explicit mod-two clarification in the thread. It is not a claim about uniform single simple polygons.

Write $`A_h(n,\ell)`$ for the number of such edge sets with $`\ell`$ edges and homology $`h=(h_x,h_y)\in\{0,1\}^2`$; $`m=h_x+h_y`$. An exact counting recurrence is below. For fixed $`C`$, uniformly when $`n\le\ell\le Cn`$, $`\ell\ge mn`$, and $`\ell\equiv mn\bmod2`$, as $`n\to\infty`$,

```math
\log A_h(n,\ell)=\log\frac{(n^2)^p}{p!}+2n\log2\,{\bf1}_{m=2}+o(n),
\qquad p=\left\lfloor\frac{\ell-mn}{4}\right\rfloor.
```

If either constraint fails, the count is zero. In particular for even $`n,\ell`$ in the displayed band, the ratio of nonzero to zero homology obeys
$`\log(A_{\ne0}/A_0)=-\frac14n\log n+O_C(n)`$.
For odd $`n`$, odd $`\ell`$ has no trivial cycles; even $`\ell`$ has only $`h=00,11`$, so the ratio is zero for $`\ell<2n`$ and its logarithm is $`-\frac12 n\log n+O_C(n)`$ above that cutoff. All statements here are for unrooted, unoriented, fixed-size edge sets.

## An exact count at every size

At a row, let $`p,q`$ be the incoming and outgoing vertical edge masks, and $`g`$ the horizontal edge mask. With cyclic shift $`R`$ sending bit $`j`$ to $`j+1\bmod n`$, even degree requires $`q=p\oplus g\oplus Rg`$. Give this transition weight $`z^{|g|+|q|} x^{g_{n-1}}`$ in $`\mathbb Z[z,x]/(x^2-1)`$. Sum over the $`n`$-step closed paths $`p_0\to\cdots\to p_n=p_0`$, multiplying the contribution by $`y^{|p_0|\bmod2}`$ in the additional quotient $`y^2=1`$. The coefficient of $`z^\ell x^{h_x}y^{h_y}`$, after reducing both exponents to 0 or 1, is exactly $`A_h(n,\ell)`$: the two parities count crossings of the corresponding seams, and every edge is recorded once. This recurrence and a face-boundary enumeration agree at $`n=3,4`$. Exact counting through Ising determinants is known: [Cimasoni and Duminil-Copin, §2, Proposition 2.1](https://arxiv.org/abs/1209.0951) (Electron. J. Probab. 18 (2013), paper 44, from Cimasoni's generalized Kac–Ward formula, J. Stat. Mech. 2010) already express the four homology-sector generating functions of even subgraphs through Kac–Ward determinants, with $`z`$ as edge weight. The new part here is the fixed-size asymptotic, not the existence of exact coefficient formulas.

## Upper bound

Every even subgraph decomposes into edge-disjoint simple cycles. Lift and orient each cycle arbitrarily and record its displacement $`n(a,b)`$; in particular its length is at least $`n(|a|+|b|)`$. The sum of the scaled lifted displacements (each divided by $`n`$) modulo two is $`h`$ (the same holds if any orientation is reversed). Consequently $`\ell\ge mn`$. Taking the parity of steps in each coordinate gives $`\ell\equiv mn\bmod2`$. Call a cycle winding if the lifted displacement is nonzero, even if its own mod-two class vanishes. There are $`w\le C`$ of them. The other cycles are called contractible; their lengths are even and at least four, and for $`n>4`$ each of length four is a unit square.

Let $`c`$ be the total number of contractible cycles, $`t`$ the number of these longer than four, and $`\Delta=\ell-mn-4c`$. Writing $`W`$ for the total winding length, we have $`W-mn\le\Delta`$, $`t\le\Delta/2`$, and the sum of the lengths of the $`t`$ long contractible cycles is at most $`4t+\Delta\le3\Delta`$. In particular $`c\le p`$.

For specified $`c,t,w`$, there are at most $`(n^2)^{c-t}/(c-t)!`$ choices of the squares. The long contractible cycles are bounded by $`(n^2)^t/t!`$ times $`\exp(O(\Delta))`$: encode each by a root and a direction word, the ordered lists of positive lengths with sum at most $`3\Delta`$ have size at most $`2^{3\Delta+1}`$, direction letters give at most $`4^{3\Delta}`$, and a list of the $`t`$ distinct cycles can be permuted in $`t!`$ ways, with all such orders included. Enforcing disjointness could only lower the bound. Together these choices have bound

```math
\frac{(n^2)^c}{c!}\binom ct\exp(O(\Delta+1)).
```

The winding cycles in general cost at most $`n^{2w}\exp(O_C(n))`$, by the same root and word encoding, without the need to divide by a factorial. Thus each term is no more than $`(n^2)^c/c!\exp(O_C(n))`$. There are only polynomially many $`c,t,w`$.

If $`\Delta>n/\sqrt{\log n}`$, then $`p-c\ge(\Delta-3)/4`$; the ratio of the factorial factors at $`c`$ and $`p`$ is at most $`(p/n^2)^{p-c}\le(C/n)^{p-c}`$. It absorbs all the exponential overhead and makes these terms negligible relative to $`(n^2)^p/p!`$. If $`\Delta\le n/\sqrt{\log n}`$, then $`\binom ct=\exp(o_C(n))`$ uniformly, by $`\binom ct\le(ec/t)^t`$, and all other non-winding overhead is $`\exp(o_C(n))`$.

In the latter range the sum of the winding $`|a|+|b|`$'s must be exactly $`m`$, since it cannot exceed $`m+\Delta/n<m+1`$. For $`m=0`$ there is no winding cycle. For $`m=1`$ there is one axial winding, and for $`m=2`$ either there are two axial windings or one diagonal winding with $`(|a|,|b|)=(1,1)`$. In an axial word all but $`o(n)`$ letters must equal the unique shortest direction; in a diagonal word all but $`o(n)`$ must be among its two shortest directions. Indeed each letter in a direction not reducing the remaining distance in the signed coordinate axes requires at least one compensating letter, and the total excess length is at most $`\Delta`$. Choosing the positions and types of these letters has cost $`\exp(o_C(n))`$ uniformly (again use the binomial bound as $`\Delta/n\to0`$). The shortest-direction choices contribute at most $`2^{2n+o_C(n)}`$ in the diagonal case only. The polynomial root and term counts complete the upper bound.

## Lower bound, including the diagonal entropy

For $`00`$ start with no winding edges; for $`10,01`$ use a single straight cycle of length $`n`$. For $`11`$, monotone walks of $`n`$ east and $`n`$ north steps from a fixed root yield simple cycles unless the word has a contiguous run of $`n`$ of either letter in its cyclic reading. Indeed a repeat in the torus in the monotone lift must differ by $`(n,0),(0,n)`$, or $`(n,n)`$; the last displacement is just closure. The number of excluded words is at most polynomial, and at most $`4n`$ admissible words produce the same unoriented edge set at the fixed root. Thus there are $`\exp(2n\log2-o(n))`$ distinct choices of shortest winding supports for the diagonal class.

For reference this gives exact shortest populations: $`A_{10}(n,n)=A_{01}(n,n)=n`$, and, for $`n\ge3`$,

```math
A_{11}(n,2n)=n\binom{2n}{n}-n^2.
```

There are $`n^2`$ unions of a straight horizontal and straight vertical cycle. A single shortest winding cycle has one of two diagonal slope signs modulo reversing its orientation. For either sign, choose one of $`n^2`$ roots and $`\binom{2n}{n}-2n`$ words (the two full blocks have $`2n`$ distinct starting rotations), then divide by the $`2n`$ choices of root on each simple cycle. These possibilities exhaust the minimum length by the winding-displacement argument and are disjoint.

To reach the required size, attach vertex-disjoint square boundaries outside the winding support. If $`\ell-mn\equiv2\bmod4`$ and $`\ell-mn\ge6`$, use one fixed $`1\times2`$ rectangle and one fewer square. The rectangle can be chosen deterministically for each winding support, since $`O_C(n)`$ excluded vertices cannot obstruct all $`n^2`$ positions. If $`\ell-mn=2`$, replace one edge of the winding cycle by the other three edges of an adjacent square. For an axial winding use any square off its row or column. For a diagonal winding in the preceding construction take words beginning $`EE`$ and ending $`E`$; this still leaves exponentially many with rate $`2\log2`$. Replace the initial $`E`$ by $`S,E,N`$. The two new projected vertices are $`(0,n-1),(1,n-1)`$, neither formerly visited: after the first two steps and before the last, the lifted horizontal coordinate lies in $`[2,n-1]`$. The resulting cycles are simple and distinguishable up to at most polynomial multiplicity by undoing one detour.

At every step choosing squares, a fixed winding support and the rectangle if needed exclude $`O_C(n)`$ squares by vertex-disjointness, even after choosing $`O_C(n)`$ other squares. There are at least $`(n^2-O_C(n))^q/q!`$ sets of $`q`$ squares. Here $`q=p`$ or $`q=p-1`$; losing one square changes the logarithm by $`O(\log n)`$. Distinct initial winding supports and final sets of components are distinguishable (the unique winding component, when present, is vertex-disjoint from every other component). This proves the matching lower bound; the ratio statements follow by comparing the factorial factors with Stirling's formula.

## Novelty and replay scope

The source asks for the numbers and the ratio, and explicitly specifies geometric cycles over $`\mathbb Z/2`$ in the comments. The exact enumerator is included for usability, while homology-sector Kac–Ward formulas are prior. Searches under the exact question, terms “sparse homology sectors”, and public formal repositories did not locate the displayed fixed-size asymptotics. Internal dedup returned no hits. The full regime $`\ell/n\to\infty`$ is handled by the recurrence but no asymptotic is claimed there. The asymptotic is new only as far as these searches go; the four-sector exact generating functions are the Kac–Ward results cited above.

**Checks (review, not bundled).** An independent row-transfer count agrees with a brute-force enumeration of the whole cycle space (all $`2^{n^2+1}`$ even edge sets) for every size and sector at $`n=3,4`$. The same transfer, truncated at size $`2n`$, confirms $`A_{10}(n,n)=A_{01}(n,n)=n`$, $`A_{11}(n,2n)=n\binom{2n}{n}-n^2`$ (51, 264, 1235, 5508) and the vanishing conditions for $`n=3,\dots,6`$. The asymptotic itself is not checked numerically. The statistical estimate is not a count for connected simple cycles.
