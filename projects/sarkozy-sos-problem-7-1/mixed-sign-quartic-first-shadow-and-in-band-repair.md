# The first side target requires a new projected binary source

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p3g.md) (as part of entry P3g; scope, credit and replay are in the [universal-lift note](mixed-sign-quartic-universal-clean-lift.md#statement-and-scope-added-in-the-verification-campaign)).

This note concerns the six-element clean filler for $`(2,2,-3,-3)`$ in [Role-separated clean fillers](mixed-sign-quartic-role-separated-fillers-8-12.md). It distinguishes a limitation of copies of existing elements from an actual obstruction to extension.

Fix a positive target $`n`$, a positive integer $`U`$ with $`B=6U>n`$, and constants $`H=16`$, $`T`$ sufficiently large. Write

```math
P_i=3(T+H+i)U+n,\quad Y_j=2(T+j)U,\quad Z=2(T+2H)U+n.
```

Let $`E`$ consist of $`P_0,P_1,Y_0,Y_1,Y_2,Z`$. Near the origin the represented targets from $`E`$ are the quartets $`(P_i,P_{i'};Y_j,Z)`$ with output $`n+B(i+i'-j)`$, counted with both orders of the negative slots. Indeed for any full tuple on $`E`$, departures from the designated sign roles give a strictly negative leading $`T`$-coefficient; retaining the roles but using two $`Y`$'s gives positive displacement at least $`(2H-4)B`$, and using two $`Z`$'s gives a negative displacement. Thus $`R_E(n)=8`$ and $`R_E(n+B)=6`$, and $`n+B`$ is the first represented positive site after $`n`$. The positive fiber $`2P_1-3Y_0`$ at $`n+B`$ has one witness and needs repair.

## No finite projection-preserving copy scheme can repair it

Use any finite vector tag menus at the old bases, including zero and with all nonzero copy shifts positive. Assume the parameters are separated/generic so that a fixed-target tuple projects to an old tuple and binary source identities at an old constant are exactly tag identities at that constant. This is the shared-axis/Cartesian projection model. Write $`A,D,Q`$ for the weighted tag menus of $`Y_0,Z,P_1`$ respectively, multiplying negative-coordinate tags by 3 and positive-coordinate tags by 2. Thus all three sets contain zero. Fix $`P_0`$ at its old copy.

At $`n+B`$, consider the finite bipartite graph on $`A,D`$: an edge $`(u,v)`$ occurs for the choice of tag $`q=u+v`$ in $`Q`$. The latter tag is unique when it exists. Consequently the degrees on the $`A`$ side are counts of the $`P_1,Z`$ source at gradient $`u`$; those on the $`D`$ side are counts of the $`P_1,Y_0`$ source at gradient $`v`$. The actual values of both zero-gradient sources are different, but each has exactly one old origin pair: $`(P_1,Z)`$ and $`(P_1,Y_0)`$, respectively. To see the uniqueness, compare leading $`T`$-coefficients in $`2x-3y`$ and then compare the $`H`$-offsets and $`i-j`$ in the two intended roles. Each indicated graph source with nonzero degree is involved at $`n+B`$, by the complement using $`P_0`$ and the negative vertex.

Protection of $`n`$ forces $`Q\cap D=\{0\}`$. A new zero-gradient witness at the $`P_1,Z`$ source would pair with the old $`(P_0,Y_1)`$ witness to add a tuple at $`n`$. Thus the degree of $`0`$ on the $`A`$ side stays one. All other degrees on the $`A`$ side are even if the new target is clean, since their gradients are positive and copies are taken sufficiently far out. On the $`D`$ side even the degree at zero must be even, because $`2P_1-3Y_0`$ is already positive. The two sides of a finite bipartite graph have the same total degree. One sum odd and the other even is impossible. This excludes every finite tag repair of this model, not just small scalar masks.

## A two-element extension within the block does repair it

Instead add $`P_3`$ and $`Y_5`$, with the original $`U`$. In the normalized form the positive index set changes from $`\{0,1\}`$ to $`\{0,1,3\}`$, and the negative $`Y`$-index set from $`\{0,1,2\}`$ to $`\{0,1,2,5\}`$. At target $`n+\delta B`$, write $`d_\delta(i')=\#\{i:i+i'-\delta\text{ is an available }Y\text{-index}\}`$. These are exactly the positive fiber multiplicities paired with $`P_{i'},Z`$. This use of negative complements has no ambiguity in the low window by the role classification above. At $`\delta=0`$ the degrees are $`(2,2,0)`$, so $`R(n)=8`$ is unchanged. At $`\delta=1`$ they are $`(2,2,2)`$, so the current target is clean and its new count is 12. All targets strictly between $`n`$ and $`n+B`$ remain empty for this isolated block.

In particular the new pair $`(P_3,Z)`$ has the new old-scale source $`2P_3-3Z`$ and its complement at $`n+B`$ is $`(P_0,Y_2)`$. It provides a way around the finite graph obstruction, which held only as long as every fixed source had an old base witness. The new $`Y_5`$ lies *inside* the existing block band, below its old largest element. This is not a monotone-above-the-maximum extension theorem, nor does it establish compatibility with arbitrary intervening blocks.

## A block can preclean any prescribed finite number of its first low shadows

Keep the positive indices $`\{0,1\}`$, put the $`Y`$-indices at all integers in $`[-M,2]`$, and take $`H>M+6`$, $`T`$ sufficiently large and $`B>n`$. Then at each $`0\le\delta\le M`$ the two positive degrees are $`(2,2)`$, since all $`i+i'-\delta`$ belong to the $`Y`$-interval. The count is exactly eight at each $`n+\delta B`$, and each is clean. No other pure positive sites occur up to $`n+MB`$, by the same separation of roles and of the two-$`Y`$ and two-$`Z`$ profiles. But the packet grows with $`M`$, and the next step $`n+(M+1)B`$ encounters the edge of the interval and is dirty. This precleaning only defers the problem; a viable iterative mechanism would have to manage the deferred boundary and the mixed shadows from other blocks.
