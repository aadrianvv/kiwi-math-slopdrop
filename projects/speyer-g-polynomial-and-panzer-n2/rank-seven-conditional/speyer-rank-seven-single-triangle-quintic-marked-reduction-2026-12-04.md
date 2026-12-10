# Two possible losses at a marked point of the unique triangle

4 December 2026. Working proof in binary rank seven, with no upper bound on the number of points in the argument. This is a criterion for the quintic, not a proof of rank-seven positivity in general.

**Theorem.** Let $`P`$ be 3-connected, binary and rank seven, with exactly one triangle $`T`$. Choose $`p\in T`$, and set

```math
\Delta_5(P,p)=g_5(P)-g_5(P-p)-g_5(P/p).
```

For $`n\ge13`$, in the lowest-score flag expansion in the dual, every negative summand comes from one of the following two spanning restrictions, on twelve points including $`p`$:
1. an affine cube $`\mathrm{AG}(3,2)`$ containing $`p`$, direct sum a 4-circuit;
2. the parallel connection along $`p`$ of the triangle $`T`$, a 4-circuit through $`p`$, and a Fano-dual block through $`p`$.

In either case the loss is one per occurrence, and the unchanged terminal flat is independent. Consequently, if neither restriction occurs at some $`p\in T`$, then $`\Delta_5(P,p)\ge0`$. In particular this holds if some $`p\in T`$ lies on no 4-circuit. Combining with the triangle-free binary rank-seven quintic and the rank-six quintic proof drafts gives $`g_5(P)\ge0`$ under this criterion.

For $`n\le11`$ all three degree-five coefficients in the correction vanish by rank/corank. When $`n=12`$, the dual has rank five, so the contraction by $`p`$ has degree at most four, and the difference of the two remaining top coefficients is nonnegative by connected spanning-extension monotonicity.

### Rank/size filter for a live terminal

For a binary primal $`Q`$ of rank $`R`$, orient the flag formula on $`Q^*`$, let $`S`$ be the exterior of the terminal flat, and write $`q=r_Q(S)`$, $`s=|S|`$. For degree $`i`$, nonzero ordinary factors require 

```math
2q+i-R \le s \le q+i.
```

Indeed the total lower nullity is $`R-q`$; the excess of lower rank over the $`r(Q^*)-i`$ flag intervals is $`q+i-s`$. Every interval of rank $`a`$ and nullity $`b`$ has free-extension rank-top zero unless $`a\le b+1`$, by the degree bound $`\deg g\le\min(r,r^*)`$. Summing gives $`q+i-s\le R-q`$, and nonnegative rank excess gives the other inequality. Also, every component of $`Q|S`$ with nonzero terminal top on the dual side has size at most twice its own rank. The exterior $`Q|S`$ is coloop-free because its dual is the loopless contraction by a flat.

### Losses from a new negative terminal

Use the [lowest-score deletion–contraction expansion](speyer-low-score-deletion-contraction-flag-expansion-2026-12-04.md) on $`M=P^*`$, with deletion $`N=M-p`$ and $`N^*=P/p`$. It applies by 3-connectivity. A lower ordinary factor cannot decrease: if the old factor is positive, monotonicity of the top under spanning connected extension applies after the free extension (a singleton interval is immediate). If $`p`$ is inserted into a lower interval, the lifted terminal flat contains a circuit and its exterior does not contain $`p`$. This exterior is therefore triangle-free. The [triangle-free terminal classification](speyer-rank-seven-triangle-free-quartic-quintic-reduction-2026-12-04.md) uses only triangle-freeness of the exterior and shows that a live new negative quintic has independent terminal flat. So a lower-interval change causes no loss.

Now let $`p`$ enter the upper terminal. If its new exterior $`S`$ contains no triangle, the same classification gives just an affine cube plus 4-circuit, with independent terminal flat. In the 4-circuit shore, deleting $`p`$ on the dual parallel rank-one side leaves the coefficient unchanged. In the cube shore, the old cube deletion on the dual side has size seven and rank four, hence top zero. The new signed top is $`-1`$, giving model 1.

If $`S`$ contains $`T`$, a live negative terminal splits into exactly two components of $`P|S`$, each of rank at least two; four components cannot fit in rank seven. Any rank-$`a`$ component containing $`T`$ has at most $`2^{a-2}+2`$ points, since at most one point of each nonzero coset modulo the span of $`T`$ can be used without creating another triangle. Rank three would make its only outside point a coloop; rank four gives at most six points and the other shore has to be a 4-circuit. Their combined ten points violate $`s\ge12`$ at $`q=7,i=5`$. Higher ranks cannot coexist with another triangle-free cyclic component, which has rank at least three. Thus the triangle-bearing component must be $`T`$ itself. Its dual is $`U_{1,3}`$, whose deletion at $`p`$ is $`U_{1,2}`$; both have top 1, so there is no loss.

### Losses from an old positive terminal

If the old terminal is connected with positive top and the new terminal is nonnegative, the new one is a spanning connected extension and its top cannot decrease. Hence the only unchecked loss has an old *disconnected* positive terminal, with an odd number of components. Write $`S_0=S-p`$. Then $`Q_0=(P/p)|S_0`$ has rank $`q\le6`$, is coloop-free, and has at most one parallel pair, namely $`T-p`$. It must have exactly three connected components (five would require rank at least nine). The old size bound is $`|S_0|\ge 2q-1`$.

If there is no rank-one component, the ranks must be $`(2,2,2)`$, and a single parallel pair gives at most ten points, below eleven. If there is a rank-one component, it is the parallel pair, and all other components are simple. Ranks $`(1,2,2)`$ yield eight points, below nine. Ranks $`(1,2,3)`$ then require at least eleven points, and the upper top bounds give at most $`2+3+6=11`$. Equality forces the parallel pair, a triangle, and the rank-three six-point binary matroid $`M(K_4)`$. The old signed top is exactly 1 (each dual component has top 1), and the terminal flat is independent: $`S_0`$ spans $`P/p`$, hence $`S`$ spans $`P`$.

The unique triangle condition lifts the latter two components canonically. The projected triangle's three lifts sum to $`p`$, so with $`p`$ they form a 4-circuit. Use coordinates for the projected $`K_4`$ given by $`u,v,w,u+v,u+w,v+w`$; choose lifts of the first three to have $`p`$-coordinate 1 by the choice of a linear section. Every triangle must lift to sum $`p`$, so the remaining three lifts all have $`p`$-coordinate 1 as well. With $`p`$ these six points are an affine cube with one vertex missing, i.e. Fano-dual. The three quotient component spans are independent. Their lifts with $`p`$ have exactly the circuits of the three-block parallel connection: a circuit not contained in one block is the union, with $`p`$ removed, of circuits through $`p`$ in two different blocks. (An even number of nonzero block sums is required; any larger such selection contains a two-block circuit.)

The [parallel-connection product rule](https://arxiv.org/html/1004.2403) now gives the polynomial of the new exterior as $`g_T g_{U_{3,4}}g_{F_7^*}/y^2=g_{F_7^*}`$, of degree three by rank/corank. By duality the new degree-five top is zero. This proves model 2 and exhausts all losses.

### Larger explicit fixture

For an example beyond the finite 16-point check, use $`p=1`$ and the affine points

```math
64+2x+x_0x_1\quad(0\le x<32),
```

where $`x_0,x_1`$ are the two low bits of $`x`$, together with 65. These 34 binary columns have rank seven. The triangle is $`\{1,64,65\}`$, and $`p`$ lies on no 4-circuit because a sum of three affine points cannot have its last coordinate zero. The 3-connectivity check is elementary: a hyperplane through $`p`$ contains at most eighteen chosen points; a hyperplane not through $`p`$ contains at most twenty-five, by the distance of $`x_0x_1`$ from affine linear functions (at least eight of 32 values differ). Thus removal of any rank-two or smaller subset cannot reduce rank. A 2-separation with both sides of rank at least three and rank sum at most eight would have at most $`5+17=22`$ points, using the bound $`2^{j-1}+1`$ for the number of points in any rank-$`j`$ subspace (one point at infinity). This is impossible. The mathematical criterion is not restricted to this affine construction.
