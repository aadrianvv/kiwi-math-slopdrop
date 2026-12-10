# The first attached interval, not necessarily the terminal interval, accepts a parallel pair

4 December 2026. Working lemma in arbitrary rank under strictly balanced free-extension interval hypotheses. This is the ordinary top-weight step, not a simultaneous geometric assignment.

Let $`N`$ be a simple matroid with a flag

```math
\varnothing=F_0\subset F_1\subset\cdots\subset F_h=F
```

of flats. Let $`D=\{d_1,d_2\}`$ be a parallel rank-one **component** of $`N/F`$ on two points. Assume each ordinary interval $`X_i=(N|F_i)/F_{i-1}`$, of rank $`a_i`$, has $`|X_i|=2a_i-1`$ and free-extension top 1. In a type-2 shared-two-triangle quintic loss this holds for all nonzero lower intervals by equality in the rank-size bound. (The extension of a positive balanced ordinary interval is connected, and has no proper nonempty crowded subsets by [Fink–Shaw–Speyer, Proposition 12.1](https://arxiv.org/html/2411.19521v2#S12); in particular $`X_i`$ has strictly positive deficit on every nonempty subset.)

Define

```math
j=\min\{i: r_N(F_i+D)-r_N(F_i)=1\}.
```

It exists since the final gain is one, $`N`$ is simple so it is initially two, and rank gains are nonincreasing. Then replace $`F_i`$ by $`F_i+D`$ for all $`i\ge j`$, leaving the earlier prefix fixed.

## All the altered prefixes are flats and all ordinary weights survive

For $`i\ge j`$, the rank gain of $`D`$ is one. The set $`F_i+D`$ is a flat. In fact for $`x\notin F_i+D`$, if $`x\in F`$, the gain of $`D`$ still equals one over $`F_i+x`$, since it lies between the gain over $`F_i`$ and the gain over $`F`$; then adding $`x`$ to $`F_i+D`$ increases rank because $`F_i`$ is a flat. If $`x\notin F+D`$, the rank gain of $`D`$ over $`F+x`$ is still one because $`D`$ is a separate component of $`N/F`$. The same sandwich, and the flatness of $`F_i`$, show rank increases here as well. This proves flatness and strictness of the replacement flag.

At interval $`j`$, the new interval $`Y`$ is $`X_j`$ with the two points added through rank gain one; they are independent of each other before the interval, because the rank gain of $`D`$ over $`F_{j-1}`$ is two. Each point individually is independent over $`X_j`$ since it is a nonloop even after $`F`$. For any nonempty subset $`U\subseteq X_j`$, its strict deficit $`2r(U)-|U|>0`$ stays positive on adjoining either or both pair points: the rank grows by at least one, at the cost of at most two points. Subsets of the pair alone are independent, and the full interval has deficit one. Thus $`Y^+`$ is strictly uncrowded balanced and has top one (a nonspanning subset with the free point gets an extra rank, and a proper spanning subset has at most $`2r(Y)-1`$ points). For $`i>j`$, the old and new interval ranks agree on every subset $`U\subseteq X_i`$, because the rank gain of $`D`$ is constant one throughout the intermediate sets between $`F_{i-1}`$ and $`F_i`$. All earlier ordinary factors are unchanged.

In the shared-two-triangle type-2 model, either old two-point component can be promoted in this manner. The old remaining terminal has signed top $`-1`$; adding the mark to the still-exterior points gives the parallel connection of the remaining triangle and lifted 4-circuit, whose degree-one polynomial has vanishing rank-two top. Thus such an altered flag, when geometrically present, gains a positive unit in the marked difference. Its added pair is chosen from the **two fixed pairs determined by the two original triangles**. Given a receiver flag and which of these pairs was promoted, deleting that pair from every prefix reconstructs the source flag uniquely. For type 2 specifically, the receiver exterior contains exactly the other full pair, so even the promoted pair is identifiable.

## Remaining geometric gap

A fixed last-block two-ray argument can promote a pair too late: then its points have already become parallel over the preceding prefix and its balanced free extension has top zero. The first-attachment rule eliminates this algebraic problem, and reconstruction eliminates reuse between different type-2 sources. What is not proved is that the geometric weight of the sender is bounded by the two receivers using their *first attached* intervals, after appropriate aggregation over lower flags. Do not silently substitute first-attachment algebra for a geometric transfer inequality.

## The nullity-one type 3 has the same algebraic receiver

In type 3 every old lower interval has rank one and all but one are singletons; the nontrivial interval is a parallel pair. If first attachment is at a singleton, the above argument applies. If it is at the parallel interval, its enlargement has binary rank two on four points: the two appended points are independent over the preceding prefix, neither is parallel to an original point, and the original pair remains parallel. The simplification is a triangle, so the free-extension simplification is $`U_{2,4}`$ and its rank-top is one by parallel invariance. The rest of the intervals work as above. The old remaining terminal is a rank-one pair and the dual $`K_4`$ block with signed top $`-1`$; the new parallel connection of the lifted triangle and Fano-dual has degree three, so the rank-four terminal top is zero. Again the marked receiver earns one if geometrically present.

A type 2 receiver exposes the other pair and three further points, while a type 3 receiver exposes the other pair and six further points. Thus these algebraic assignments also cannot collide across types 2 and 3. This still requires the separate geometric comparison.
