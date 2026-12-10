# Summing flag orders restores receiver geometry at an independent terminal flat

4 December 2026. Working proof in arbitrary flag length, for the case where the terminal flat is independent. This is a geometric transport lemma, not by itself a positivity proof: ordinary local factors and repeated receiver cells still need to be accounted for.

**Theorem.** Let $`H`$ be an independent flat of rank $`h`$ in $`M`$, and suppose $`M/H`$ has exactly two connected components on $`C,D`$. For any generic score displacement, sum the geometric weight of the top elementary Chern intersection over all orderings of the $`h`$ elements of $`H`$, using full singleton-prefix flags terminating at $`H`$. Write $`W_H`$ for the total. For $`H+C`$ and $`H+D`$, sum over the same $`h-1`$ singleton-prefix flats and use the indicated larger terminal flat; call the resulting totals $`W_{H+C},W_{H+D}`$. Then

```math
W_H\in\{0,1\},\qquad W_H\le W_{H+C}+W_{H+D}.
```

An individual flag's comparison is false even with strictly uncrowded lower intervals and a superincreasing displacement, as shown below. The sum over all orders is what removes the obstruction.

## 1. The effective tropical curve and the three sections

Use coordinates $`x_i`$ for the additive score boost of each $`i\in H`$, a common boost $`t`$ on $`C`$, and no boost on $`D`$. Start from fixed generic scores $`z`$. The affine image of these $`h+1`$ coordinates meets the codimension-$`h`$ effective cycle $`\mathrm{Crem}^*\mathrm{Berg}^{r-h}(M^*)`$ in an effective balanced tropical curve. Here the geometric Chern interpretation is [Fink–Shaw–Speyer, Theorem 3.6](https://arxiv.org/html/2411.19521v2#S3.SS2). To justify taking an ordinary affine slice, generic translation avoids any cell whose equality directions have deficient rank on the parameter plane, and all remaining intersections have their expected dimensions and stable multiplicities. Equivalently use stable intersection with the translated affine linear space. Coordinates are used modulo the common score shift, and the parameter map is injective there since $`D`$ is nonempty.

Consider the region $`K=\{x_i\ge\max(0,t)\text{ for all }i\}`$. Intersecting the curve at $`t=0`$ with all $`x_i>0`$ gives the sender total: sorting these boosts partitions the orthant exactly into the full singleton-prefix flag cones ending at $`H`$. Its boundary at $`t>0`$, $`x_i=t`$ for the least boosted H point, consists of receiver flag cones ending at $`H+C`$; at $`t<0`$, $`x_i=0`$ and adding $`-t`$ to every score gives the receiver cones ending at $`H+D`$. Generic translation makes these intersections transverse and avoids boundaries where two coordinates attain the least boost or where another equality of boost order occurs. Thus every transverse exit through those sides gives at least one unit of the desired summed receiver weight. The lattice identification is integral: the prefix-difference parameters and terminal parameter generate the same lattice as the sorted boost coordinates.

## 2. Off finitely many exterior score collisions, the curve is a single graph

Fix a value of $`t`$ where the outside scores $`w_j(t)=z_j+t1_{j\in C}`$ are all distinct. For the generic slice of the thickened cycle, the maximizing initial matroid must have at least $`h`$ rank in non-coloops: loops of the opposite initial matroid are its coloops. In an equal-score block with $`b`$ points of $`H`$ and one outside point, the non-coloop rank is at most $`b`$; in a nonempty H-only block it is at most $`b-1`$. This follows since the rank cannot exceed the block size, and if full every point is a coloop. Consequently every H element must be tied in a block with precisely one outsider and its block must have rank $`b`$ with no coloops (a circuit after contracting all scores above it). In each such block the H points can all be chosen together, hence some maximizing basis contains all of $`H`$. Its exterior part $`J`$ must be the greedy basis of $`M/H`$ on the outside scores. Because $`C,D`$ split in $`M/H`$ and each boost is common within a component, $`J`$ is independent of $`t`$.

For every outside point $`j\notin J`$, use the fundamental circuit of $`j`$ in basis $`H\cup J`$ and put $`P_j`$ equal to its intersection with $`H`$. Exchanges with points of $`J`$ are strict: their fundamental circuit in $`M/H`$ lies in the same exterior component and the chosen greedy points have strictly larger scores. The remaining basis optimality conditions are just $`z_i+x_i\ge w_j(t)`$ for $`i\in P_j`$. As each H point must be a non-coloop in the maximizing face, it must have an equality in at least one such exchange. This forces

```math
x_i(t)=\max\{\alpha_i+t,\beta_i\},
\quad
\alpha_i=\max_{j\in C-J:\ i\in P_j}z_j-z_i,\qquad
\beta_i=\max_{j\in D-J:\ i\in P_j}z_j-z_i .
```

An empty maximum is $`-\infty`$. If a coordinate has both maxima empty, there is no sender; ignore that case. Conversely at these thresholds all H points are non-coloops and the points of $`J`$ are forced, so the point lies in the slice support. Thus away from the finite exterior score collisions the curve is exactly this graph. Its slice weight there is one: the $`h`$ equalities are indexed by internal points, each anchored to its outside score, so their relative determinant is one. In particular $`W_H`$ is one or zero.

## 3. Balancing gives a receiver even when every threshold stays inside

Assume $`W_H=1`$, i.e. every $`x_i(0)>0`$. If the graph exits $`K`$ as $`|t|`$ grows, the exit already provides a receiver. If it stays in $`K`$, then every $`\alpha_i,\beta_i>0`$: if $`\alpha_i<0`$ eventually $`x_i(t)<t`$, and if $`\beta_i<0`$ eventually $`x_i(t)<0`$ as $`t\to-\infty`$; equality zero is excluded by distinct scores. Thus each coordinate has a bend at $`t=\beta_i-\alpha_i`$, and genericity includes $`t\ne0`$ at any bend.

Fix a bend $`t_*`$. There is precisely one curve point with nonvertical incident edges in that fiber, by uniqueness of the graph on both adjacent generic slices and continuity. The two graph edges there have the same weight (balance in the $`t`$-coordinate), with net outgoing vector having at least one positive H coordinate and none negative, by convexity of the coordinatewise maximum formula. The other edges are vertical in the $`t`$-projection. Consider all vertical edges connected to this junction and stop them where they leave $`K`$. If there is no exit, all their unbounded rays have nonnegative H-coordinate directions since each H coordinate is bounded below within the fixed fiber. Summing vector balancing over this component cancels every bounded edge and leaves those nonnegative vectors together with the nonzero nonnegative graph imbalance, impossible. Therefore there is a boundary exit in this fiber, giving a receiver as well. The argument does not assert that a receiver uses the sending prefix order.

## Exact strict counterexample to the individual flag comparison

Use the following columns over $`\mathrm{GF}(11)`$:
    (1,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0),
    (5,8,4,1,0), (6,9,9,1,0), (8,4,10,1,0),
    (1,9,6,0,1), (3,2,0,0,1), (3,7,5,0,1).
Let $`H`$ be the first three, and $`C,D`$ the two exterior triples. This matroid is rank five, corank four, 3-connected, and every nonempty subset has positive deficit. Both exterior parts have rank one after $`H`$, each with three points (positive top, excess one); each lower interval of the original ordered flag is a rank-one singleton with ordinary factor 1. Use distinct positive scores
    [1,13,2197,4826809,28561,169,815730721,371293,62748517].
They are a permutation of the first nine powers of 13; the greedy basis complement is even independent. For the order 0,1,2 the original cone has one intersection (H boosts 62748516,62748504,62746320), while **both** receiver cones with that same prefix order have none. Its original intersection ties the three H points with point 8 after the unique higher point 6 has entered; their tie block is a rank-three circuit. But summing all six orders gives totals $`1,2,0`$: receiver orders 0,2,1 and 1,0,2 each contribute one. The exact cubic of the matroid is 23, so the example concerns the transfer strategy, not nonnegativity. The companion verifier enumerates independent tie equations by spanning trees on the four level blocks and checks every candidate by exact ranks.

## 4. Local receiver capacity, and the next obstruction

In the high-rank antepenultimate flags of interest, an exterior component $`C`$ has rank $`a`$, size $`2a+1`$, and positive top, while the independent terminal $`H`$ has rank $`h=r-c+2`$. At receiver $`R=H+C`$, a permutation of the singleton prefixes ends with $`H-b<R`$ for the least-boosted H point $`b`$. The last local factor is $`A(Y)=g_{r(Y)}(Y^+)`$, where $`Y=(M|R)/(H-b)`$ has rank $`a+1`$, is balanced, and $`Y/b=C`$. Then

```math
A(Y)=0\ \text{if \(b\) is a coloop of \(Y\)}, \qquad
A(Y)\ge \omega(C)>0\ \text{otherwise}.
```

Indeed a subset of $`Y`$ containing $`b`$ has deficit one more than its image in $`C`$, so is saturated only when it is the whole ground. For a proper subset avoiding $`b`$, its rank is at least its rank in $`C`$, and $`\omega(C)>0`$ implies every proper subset of $`C`$ has nonnegative deficit by the top crowding obstruction. Thus the only possible overfull subset of $`Y`$ is the whole exterior $`C`$, and it is overfull exactly when $`b`$ is a coloop. The crowding criterion in that case gives $`A(Y)=0`$. Otherwise any saturated proper subset of $`Y`$ avoids $`b`$ and is saturated in $`C`$. In $`C`$, the published one-excess top formula says its minimal saturated sets are pairwise covering and $`\omega(C)=(p-1)/2`$, for $`p`$ such sets ([Fink–Shaw–Speyer, §12.2](https://arxiv.org/html/2411.19521v2#S12.SS2)). Thus $`Y`$ has at most one saturated atom (its atoms are disjoint, while any two minimal saturated $`C`$ sets cover an odd-size ground). If there is none, $`A(Y)=a+1\ge\omega(C)`$. If one atom has rank $`u`$, $`A(Y)=u`$ by the balanced free-extension top formula. Its underlying saturated subset of $`C`$ contains a minimal saturated set of $`C`$; the complements of all other minimal saturated $`C`$ sets are disjoint and lie inside that $`2u`$-point subset. Hence $`p-1\le 2u`$ and $`A(Y)\ge\omega(C)`$.

In particular, if every element of $`H`$ has a fundamental-circuit support in **both** exterior parts (in the basis $`H\cup J`$ of §2), then any receiver produced by the geometric theorem has enough local capacity for the sender. Indeed support in the boosted part is exactly the condition that $`b`$ not be a coloop of $`Y`$. This handles the local comparison for those flags, not yet simultaneous assignments over many different $`H`$.

The support condition cannot just be omitted. Even summed over all six orders, there are strictly uncrowded 3-connected examples where the only geometric receiver uses a last H point that is a coloop in its local interval. One explicit rank-five example over $`\mathrm{GF}(11)`$ has columns
    (1,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0),
    (4,10,6,1,0), (9,6,2,1,0), (10,4,0,1,0),
    (0,1,5,0,1), (2,2,5,0,1), (8,1,5,0,1)
and scores
    [2197,28561,4826809,62748517,371293,815730721,1,13,169].
Again take $`H`$ the first three points and $`C,D`$ the exterior triples. The geometric totals are $`1,0,1`$, with the original and receiver both in order 0,1,2. Point 2 has no support in $`D`$ (the two differences in the exterior D triple have last H coordinate zero), so the receiver's last ordinary factor vanishes. This rules out a blanket locally weighted receiver comparison preserving the terminal $`H`$ and using only permutations of its singleton prefixes. It is not a negative Speyer coefficient. Additional rerouting would have to change prefixes beyond their order, use a different displacement, or mix terminal flats.
