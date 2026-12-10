# Colorful convex partitions for every prime number of groups

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/p1a.md)

For every prime p, every dimension d≥2, every group size k≥d, and every feasible color profile, p disjoint colorful groups exist. This removes the residual-slack and bounded-light assumptions from the previous prime-group draft. There is no computer component.

## Statement

**Conventions** (as in [Holmsen–Kynčl–Valculescu (HKV), arXiv:1602.02264](https://arxiv.org/abs/1602.02264), §1). A finite set $`X\subset\mathbb R^d`$ is in *general position* if every subset of at most $`d+1`$ points is affinely independent; in particular every affine hyperplane contains at most $`d`$ points of $`X`$, and those are affinely independent. An *m-coloring* of $`X`$ is a partition into color classes $`X_1,\dots,X_m`$ (empty classes allowed), with stocks $`c_i=|X_i|`$. A subset is *d-colorful* if it meets at least $`d`$ color classes. For integers $`n\ge1`$ and $`k\ge d`$, a colored set with $`|X|=kn`$ is *feasible* (for $`n`$ groups) if $`X`$ can be partitioned into $`n`$ d-colorful sets of size $`k`$, with no geometric condition.

**Count criterion** (equivalent to [HKV, Lemma 4](https://arxiv.org/abs/1602.02264)). $`X`$ is feasible for $`n`$ groups iff

```math
\sum_i \min(c_i,n)\ \ge\ dn .
```

*Proof.* Necessity: choose $`d`$ points of distinct colors in each group; a color supplies at most one such witness per group, hence at most $`\min(c_i,n)`$ witnesses. Sufficiency: choose $`dn`$ representatives using every color at most $`n`$ times, list them in consecutive runs by color and deal them cyclically into the $`n`$ groups; since a run has length at most $`n`$ it never reaches the same group twice, so each group receives $`d`$ distinct colors; fill the remaining $`k-d`$ slots arbitrarily. Equivalence with HKV's form: $`\sum_i\min(c_i,n)=kn-\sum_{c_i>n}(c_i-n)`$, so the criterion says $`\sum_{i\in H}c_i\le(k-d+|H|)n`$ for the set $`H`$ of colors with $`c_i>n`$, which is HKV's inequality (1) for the $`t=|H|`$ largest classes. ∎

**Theorem (prime group counts).** Let $`p`$ be a prime, $`d\ge2`$, $`k\ge d`$, and let $`X\subset\mathbb R^d`$ be a colored set of $`kp`$ points in general position with $`\sum_i\min(c_i,p)\ge dp`$. Then $`X`$ can be partitioned into $`p`$ d-colorful sets of size $`k`$ whose convex hulls are pairwise disjoint (equivalently, $`X`$ spans $`p`$ pairwise disjoint d-colorful k-islands in HKV's terminology; for a partition, disjointness of the hulls implies $`X\cap\mathrm{conv}Y=Y`$).

This is [HKV, Conjecture 3](https://arxiv.org/abs/1602.02264) for every prime number $`n=p`$ of groups, every $`d\ge2`$, every $`k\ge d`$ and every number $`m`$ of colors. Composite group counts are not claimed.

## Setup and notation

- $`C_p=\mathbb Z/p`$ acts on $`\{1,\dots,p\}`$ (the cells) by cyclic relabelling. $`W_p=\{y\in\mathbb R^p:\sum_\ell y_\ell=0\}`$ is the reduced permutation representation, and $`\pi(e_\ell)`$ denotes the projection of the $`\ell`$-th standard basis vector to $`W_p`$; the vectors $`\pi(e_1),\dots,\pi(e_p)`$ span $`W_p`$ and their only linear relation is $`\sum_\ell\pi(e_\ell)=0`$.
- $`e\in H^{p-1}(BC_p;\mathbb F_p)`$ is the mod-p Euler class of $`W_p`$ (for $`p=2`$, the first Stiefel–Whitney class). For a free $`C_p`$-space $`Y`$ we write "$`e^a`$ vanishes on $`Y/C_p`$" when the pullback of $`e^a`$ along the classifying map is zero in $`H^*(Y/C_p;\mathbb F_p)`$; this holds in particular when the bundle $`Y\times_{C_p}W_p^{\oplus a}`$ has a nowhere-zero section, i.e. when there is a $`C_p`$-map $`Y\to W_p^{\oplus a}\setminus\{0\}`$. In Fadell–Husseini terms, it says $`e^a\in\mathrm{Index}_{C_p}(Y;\mathbb F_p)`$.
- $`F(\mathbb R^d,p)`$ is the space of ordered $`p`$-tuples of pairwise distinct *sites* in $`\mathbb R^d`$, with the free $`C_p`$-action relabelling sites.
- *Smoothing.* Replace each point $`x\in X`$ by the uniform probability measure on the ball $`B(x,\varepsilon)`$ and add a background measure $`\beta\gamma`$ ($`\gamma`$ a standard Gaussian, $`\beta>0`$). For sites $`s\in F(\mathbb R^d,p)`$ the site-indexed power diagram equipartitioning the total measure exists, has cells determined up to measure zero, and depends continuously on $`s`$ (optimal transport to $`p`$ equal atoms at the sites: [Karasev–Hubard–Aronov, arXiv:1306.2741, §2, Theorem 2.1 and the remark after it](https://arxiv.org/abs/1306.2741); [Aurenhammer–Hoffmann–Aronov 1998](https://doi.org/10.1007/PL00009187)). Its cells are $`C_\ell(s)`$; for a color $`i`$, $`x_{\ell,i}(s)`$ is the smoothed mass of color $`i`$ in $`C_\ell(s)`$. Cell masses are continuous, $`C_p`$-equivariant functions of $`s`$.
- A color is *heavy* if $`c_i\ge p`$, *light* otherwise.

## The new arithmetic lemma

Let c_1,…,c_m be positive integers below p, and suppose S=sum_i c_i≥pr with r≥2. Put j=S−pr. There are thresholds h_i≥1 with these properties:

1. sum_i (ceil(c_i/h_i)−1)≤r(p−1);
2. the sum of the r−1 largest values h_i−1 is at most j/p.

**Construction and proof.** Start integer $`x_i=c_i`$ and set $`h_i=c_i/x_i`$. If $`\sum_i(x_i-1)\le r(p-1)`$, do nothing (then all $`h_i=1`$ and both properties hold). Otherwise decrement $`x_i`$, one unit at a time, choosing an index $`x_i>1`$ whose next value $`c_i/(x_i-1)-1`$ is smallest. Stop at

```math
\sum_i x_i=r(p-1)+m.
```

This is possible since the target is at least $`m`$. Let $`t`$ be the last chosen value, and let $`z_i=c_i/x_i-1`$ be the final value at $`i`$ ($`z_i=0`$ if $`i`$ was never decremented). The successive greedy values are nondecreasing (a decrement only raises the next value at its own index). Hence every $`z_i\le t`$, and every next value at an index admitting another decrement is at least $`t`$. Since some decrement was made, $`t\ge1/(p-1)`$ (indeed a chosen value is $`c_i/(x-1)-1\ge x/(x-1)-1=1/(x-1)`$ with $`x-1\le c_i-1\le p-2`$; for $`p=2`$ all $`c_i=1`$ and no decrement ever occurs).

Let $`I`$ contain the $`r-1`$ largest $`z_i`$, $`J`$ its complement, and write $`e_i=c_i-x_i`$, $`B=\sum_{i\in I}(p-x_i)`$. There are enough indices since $`m>r`$ (because $`m(p-1)\ge S\ge pr`$). From the stopping equality,

```math
\sum_{i\in J}(x_i-1)=p+B-1.
```

The lower bound on every next value gives $`e_i+1\ge t(x_i-1)`$ for $`i\in J`$, also true when $`x_i=1`$. Summing over $`J`$ (which has $`m-r+1`$ elements) and using $`t(p-1)\ge1`$, it follows that

```math
tB\le\sum_{i\in J}(e_i+1)-t(p-1)\le\sum_{i\in J}e_i+m-r.
```

Consequently, since $`pz_i=e_i+(p-x_i)z_i`$ and $`0\le z_i\le t`$, $`p-x_i\ge0`$,

```math
p\sum_{i\in I}z_i=\sum_{i\in I}e_i+\sum_{i\in I}(p-x_i)z_i\le\sum_i e_i+m-r=j,
```

where the last equality is $`\sum_ie_i=S-r(p-1)-m`$. And ceil(c_i/h_i)−1=x_i−1 by construction. QED.

We write $`b_i=x_i-1=\lceil c_i/h_i\rceil-1`$; then $`b_i\le c_i-1<p`$ and $`\sum_ib_i\le r(p-1)`$.

## Apply it to the geometric problem

Take the heavy colors (those with at least p points). If there are at least d heavy colors, merge to d colors all having at least p points (keep d−1 heavy colors and merge all remaining colors, which include a heavy one, into a single class). The smoothed proof below also covers this branch; [published discrete equipartition](https://arxiv.org/abs/1705.03953) (Blagojević–Rote–Steinmeyer–Ziegler, Theorem 4) suffices for mere existence. If there are exactly d−1, merge the light colors into one more, which has size ≥p by the capped count criterion.

For readers using the strict power-diagram corollary, these heavy branches also admit the required site-indexed smoothing. After merging to exactly d colors, designate d−1 of them and balance their individual masses while the power construction balances total mass. A failure to find a zero would give a nowhere-zero section of the bundle for d−1 copies of the reduced permutation representation on the site-configuration quotient, contradicting the nonzero Euler power used below. The untested color is balanced by subtraction as the background mass tends to zero; then each of the d colors supplies one witness. The same rounding network works for this branch. Merger is safe because distinct merged colors necessarily come from distinct original colors.

In the remaining case retain all the heavy colors separately and set r=d−number of heavy colors≥2. The capped count condition in [HKV, Lemma 4](https://arxiv.org/abs/1602.02264) gives S≥pr for the light colors (heavy colors contribute exactly $`p`$ each to $`\sum_i\min(c_i,p)\ge dp`$). Apply the lemma to their populations.

Smooth points and equipartition total mass with the site-indexed power diagram construction in [Karasev–Hubard–Aronov, §2](https://arxiv.org/abs/1306.2741). Use one W_p balancing vector for each heavy color, where W_p is the reduced representation. For each light color in each cell use the positive excess over its threshold h_i, multiplied by the positive r-witness shortage (r−sum_i min(x_i,1))_+, where x_i is the light mass in that cell. At most r−1 markers can be positive in a row: a shortage cannot coexist with r colors strictly above one. The column cap of color i is ceil(c_i/h_i)−1 (strict exceedance in each marked row). Caps are below p.

Explicitly, the test map is the $`C_p`$-equivariant continuous map $`\Phi=(\Phi_H,\Phi_L)`$ on $`F(\mathbb R^d,p)`$ with

```math
\Phi_H(s)=\Big(\big(x_{\ell,i}(s)-c_i/p\big)_{\ell=1}^{p}\Big)_{i\ \mathrm{heavy}}\in W_p^{\oplus(d-r)},\qquad
\Phi_L(s)_{\ell,i}=\big(x_{\ell,i}(s)-h_i\big)_+\Big(r-\sum_{i'\ \mathrm{light}}\min\big(x_{\ell,i'}(s),1\big)\Big)_+ ,
```

the second being a nonnegative $`p\times m`$ array over the light colors. A marker $`(\ell,i)`$ can be positive only if $`x_{\ell,i}>h_i\ge1`$; since color $`i`$ has total mass $`c_i`$, fewer than $`c_i/h_i=x_i`$ rows can have it, i.e. at most $`b_i`$ rows; and a row with positive shortage has at most $`r-1`$ light colors of mass above one. So the support of a nonzero $`\Phi_L(s)`$ is a simplex of the *marker complex* $`K`$ defined below.

By the cloning lemma proved in the details below, e(W_p)^(r−1) vanishes on this marker complex: split each column into its cap-many column-cap-one clones by normalized equivariant chain lift, and assign the clones to r simplex ray types with at most p−1 clones each. In a no-zero test, join that complex with the balancing sphere for the d−r heavy vectors. Relative cup product kills the universal class e(W_p)^((d−r)+(r−1))=e(W_p)^(d−1), contrary to [Blagojević–Lück–Ziegler, Theorem 6.1](https://arxiv.org/abs/1207.2852). Thus there is a simultaneous zero.

In the limiting cells (ball radius and positive background tend to zero), each heavy class has balanced mass at least one, and light mass is T=S/p. If a cell still had positive light shortage, all its light masses would be ≤h_i because its markers vanish. At most r−1 of them exceed one, and their total excess is then at most the sum of the r−1 largest h_i−1≤j/p=T−r. That gives capped light mass at least r, a contradiction. So capped light and heavy masses supply d different witnesses per cell. Integer witness/filler flow rounds with *zero* shortage. The limiting pairwise separating planes give disjoint hulls by general position, as shown below.

(Light mass: at a zero each cell has total mass $`k+\beta/p`$ and heavy mass $`\sum_{\mathrm{heavy}}c_i/p`$; its background mass lies in $`[0,\beta]`$, so its light mass lies within $`\beta`$ of $`k-\sum_{\mathrm{heavy}}c_i/p=S/p`$ and tends to $`S/p`$ as $`\beta\to0`$. The markers are continuous functions of the cell masses, so they also vanish at the limiting masses.)

The theorem applies to arbitrary feasible color profiles; no assumptions on the number, sizes, or geometric separation of the colors remain. Composite group counts are not proved by this argument: the cloning averages and the configuration-space index use a prime.

## Details of the topological and discrete steps

Let C_p act by cyclically relabeling the p cells, and let W_p be its reduced real permutation representation. Write e for its mod-p Euler class (the first Stiefel–Whitney class when p=2). For odd p, W_p splits as real oriented two-planes of rotation weights 1 through (p−1)/2. Hence its Euler class is the product of those nonzero weights times the degree-two generator raised to (p−1)/2, and all its powers are nonzero in the polynomial part of H*(BC_p;F_p). For p=2 the class is the polynomial generator in degree one. The index theorem cited above does not kill its (d−1)-st power on the configuration quotient: by [BLZ, Theorem 6.1](https://arxiv.org/abs/1207.2852), $`\mathrm{Index}_{\mathbb Z/p}(F(\mathbb R^d,p);\mathbb F_p)=H^{\ge(d-1)(p-1)+1}(\mathbb Z/p;\mathbb F_p)`$, which does not contain the nonzero class $`e^{d-1}`$ of degree $`(d-1)(p-1)`$ (equivalently, [BLZ, Theorem 8.3](https://arxiv.org/abs/1207.2852): there is no $`\mathbb Z/p`$-map $`F(\mathbb R^d,p)\to S(W_p^{\oplus(d-1)})`$). The marker complex K has vertices (cell, light color), row cap a=r−1, and column caps b_i=ceil(c_i/h_i)−1; that is, a set of vertices is a simplex iff it has at most $`a`$ vertices in each row and at most $`b_i`$ in column $`i`$. Every nonempty simplex has trivial stabilizer because invariance would use all p rows in some column (a nontrivial element of $`C_p`$ generates $`C_p`$), so $`C_p`$ acts freely on $`|K|`$.

Replace color i by b_i clones, each of column cap one, keeping the row cap a. Send an oriented simplex to the average of all simplex lifts obtained by assigning distinct clones to the vertices within each color. The falling factorials counting these lifts are invertible mod p, since b_i<p. Deleting a vertex commutes with the average, since each lift of the smaller simplex has equally many extensions (a lift of $`\sigma\setminus v`$, with $`v`$ in column $`i`$ and $`n_i`$ vertices of $`\sigma`$ in that column, has exactly $`b_i-n_i+1`$ extensions, and the lift counts of $`\sigma`$ and $`\sigma\setminus v`$ differ by the same factor). This is an equivariant augmentation-preserving chain map. It respects universal cohomology classes: compose with a classifying chain map to an augmented free C_p-resolution, which is unique up to equivariant chain homotopy. Thus it suffices to show e^a vanishes on the quotient of the clone complex. Explicitly, let P be a free resolution of the trivial module over the group ring of C_p over F_p. Both augmented maps from the source chains to P lift the same augmentation, so their difference is null-homotopic by inductive lifting using freeness of the source chains and exactness of P. Applying invariant cochains gives the same pullback of a universal cocycle. The induced map on quotient chains is legitimate because every simplex has trivial stabilizer.

Allocate the clone columns to a+1 types, at most p−1 per type, which is possible by the cap sum. Map a simplex affinely into W_p tensored with R^a by sending its vertex (row, clone) to the projected row coordinate tensored with the simplex ray of the clone's type. Use a+1 rays whose only relation is their sum zero. A zero of the map would mean that all row vectors formed from the barycentric weights on rays coincide. Every row uses at most a types, so its nonnegative coefficient vector has minimum coordinate zero; such a representation of a vector is unique. The common vector cannot be zero because the total barycentric weight is one. Some type therefore has positive weight in all p rows, requiring p distinct clones of that type, a contradiction. This gives a nowhere-zero section of the bundle for W_p^a and kills e^a.

(In formulas: a point of a clone simplex is $`\sum_{\ell,c}\lambda_{\ell,c}\,\pi(e_\ell)\otimes u_{\tau(c)}=\sum_\ell\pi(e_\ell)\otimes v_\ell`$ with $`v_\ell=\sum_t w_{\ell,t}u_t`$, $`w_{\ell,t}=\sum_{\tau(c)=t}\lambda_{\ell,c}\ge0`$; it vanishes iff all $`v_\ell`$ are equal; two nonnegative coefficient vectors representing the same $`v`$ differ by a multiple of $`(1,\dots,1)`$, so those with a zero coordinate are unique.)

If a continuous equivariant no-zero test existed, pull back to the configuration space the two invariant open sets where the heavy balancing vector or the array of markers is nonzero, respectively. Their images after normalization lie in the balancing sphere or K. On their quotients, e^(d−r) or e^(r−1) respectively vanishes. The relative cup product makes e^(d−1) vanish on the whole configuration quotient, contrary to the configuration-space index theorem. If a component is absent or identically zero, use only the other open set, whose exponent is at most d−1. For smoothing, use balls of radii tending to zero and, if strictly positive density is needed for uniqueness of power weights, add background mass tending to zero. Since total mass is balanced and heavy colors are individually balanced at a test zero, light mass tends to S/p in each cell.

(In index language: with $`U_1=\{\Phi_H\ne0\}`$ and $`U_2=\{\Phi_L\ne0\}`$, monotonicity of the Fadell–Husseini index along $`U_1\to S(W_p^{\oplus(d-r)})`$ and $`U_2\to|K|`$ gives $`e^{d-r}\in\mathrm{Index}(U_1)`$ and $`e^{r-1}\in\mathrm{Index}(U_2)`$, and the product property for an open invariant cover gives $`e^{d-1}\in\mathrm{Index}(U_1\cup U_2)`$. If $`\Phi`$ had no zero, $`U_1\cup U_2=F(\mathbb R^d,p)`$, contradicting BLZ Theorem 6.1.)

Take a subsequence so the fractional allocation of each point's unit ball converges. Between each pair of cells take the power bisector with unit normal oriented toward a fixed side; since each cell has at least one point with positive limiting allocation, its offset stays bounded. A further subsequence yields a hyperplane weakly separating the two sets of eligible points (points with positive limiting allocation for the respective cells).

(Details: write the bisector of cells $`\ell,\ell'`$ at stage $`\nu`$ as $`\{u_\nu\cdot y=b_\nu\}`$ with $`|u_\nu|=1`$, $`C_\ell\subset\{u_\nu\cdot y\le b_\nu\}`$, $`C_{\ell'}\subset\{u_\nu\cdot y\ge b_\nu\}`$. If $`x`$ has positive limiting allocation to $`\ell`$, then for late $`\nu`$ the ball $`B(x,\varepsilon_\nu)`$ meets $`C_\ell`$, so $`u_\nu\cdot x\le b_\nu+\varepsilon_\nu`$; symmetrically for a point $`x'`$ eligible for $`\ell'`$, $`u_\nu\cdot x'\ge b_\nu-\varepsilon_\nu`$. Each cell has limiting mass $`k\ge1`$, so such $`x,x'`$ exist and $`b_\nu`$ is bounded; along a subsequence $`(u_\nu,b_\nu)\to(u,b)`$ and every point eligible for $`\ell`$ (resp. $`\ell'`$) lies in $`\{u\cdot y\le b\}`$ (resp. $`\{u\cdot y\ge b\}`$). This is the power-diagram intercept compactness step.)

The rounding network sends one unit out of each point to one of its eligible cells, with an optional witness route. The witness route uses a node for the point's color and cell with outgoing capacity one; the aggregate witness node of each cell has outgoing lower bound d into that cell. The filler route goes directly from the point to the cell. The cell sends exactly k units to the sink. The limiting fractional allocation is feasible: the capacity for witnesses of a cell's color is exactly the smaller of one and that color's mass there, and these capacities sum to at least d. Integrality of network flow yields an integral assignment with at least d distinct colors per cell. If two assigned convex hulls met, their intersection would lie on the limiting separating plane and in the convex hull of each group's points on that plane. General position gives at most d affinely independent input points on any such hyperplane; disjoint subsets of an affinely independent set have disjoint hulls. This completes the rounding argument.

(Equivalently, with only upper capacities: source → point (capacity 1) → (cell, color) node, for eligible pairs only → either the cell's witness lane (capacity 1 per (cell, color) node) or its filler lane; the witness lane has sink capacity $`d`$ and the filler lane $`k-d`$. Sending, in each cell, $`d`$ units through the witness lane, at most $`\min(1,\text{mass})`$ per color, and the remaining $`k-d`$ through the filler lane, the limiting allocation is a fractional flow of value $`kp`$, the total capacity of the sink arcs; an integral maximum flow therefore saturates every lane. Convex hulls meeting on the separator: a convex combination of points lying in a closed half-space that lands on its boundary hyperplane uses only points on that hyperplane.)

## Prior work and what is new

- **The problem and its known cases.** The finite problem, its count criterion and colour mergers are [HKV 2016/2017, Conjecture 3, Lemma 4, Lemma 8](https://arxiv.org/abs/1602.02264). Known cases: $`d=2`$ (HKV Theorem 1 with Lemma 8); $`k-1=m=d`$ (HKV Theorem 2); $`k=m=d`$ (Akiyama–Alon, HKV Theorem 5); $`k=d`$, $`m=d+1`$ ([Kano–Kynčl, The hamburger theorem, Theorem 4](https://arxiv.org/abs/1503.06856)); and $`m=d`$ for **every** $`n`$ ([Blagojević–Rote–Steinmeyer–Ziegler 2019, Theorem 4](https://arxiv.org/abs/1705.03953)). Consequently every profile with at least $`d-1`$ heavy colors (merge to $`d`$ colors of size $`\ge p`$) and the case $`p=2`$ follow from BRSZ Theorem 4; the present theorem adds nothing there. The [mass-partition survey of Roldán-Pensado–Soberón (arXiv:2010.00478, §3.2)](https://arxiv.org/abs/2010.00478) lists the conjecture as open beyond these cases.
- **Ingredients not new here.** Smoothing points to small balls and rounding a limiting fractional allocation by integral network flow, with general position turning weak separation into disjoint hulls: BRSZ §§2–3 (Lemma 5 and the flow argument). Site-indexed power diagrams equipartitioning a measure: Aurenhammer–Hoffmann–Aronov 1998; KHA §2 (Theorem 2.1). The configuration-space index $`\mathrm{Index}_{\mathbb Z/p}F(\mathbb R^d,p)`$ and the nonexistence of $`\mathbb Z/p`$-maps to $`S(W_p^{\oplus(d-1)})`$: [BLZ, Theorems 6.1 and 8.3](https://arxiv.org/abs/1207.2852) (also KHA Theorem 1.10, after Fuks, Vassiliev, Karasev). Fadell–Husseini index monotonicity and the product property for open covers: BLZ §6.1. Test spaces recording "too few measures in a cell" for prime-power counts appear in [Blagojević–Palić–Soberón–Ziegler, Cutting a part from many measures, Theorems 1.4–1.5, 2.1–2.2](https://arxiv.org/abs/1710.05118), which proves continuous analogues (positive mass of $`c`$ measures in each cell) but not the capped integral witness count needed here.
- **What this writeup adds.** The threshold lemma, the thresholded marker test map whose zero set forces a capped light mass $`\ge r`$ in every cell, the vanishing of $`e^{r-1}`$ on the marker complex by the averaged clone chain map plus the explicit ray section, and the resulting discrete theorem: HKV Conjecture 3 for every prime number of groups. Beyond the cases listed above, this is new coverage for odd primes $`p`$, $`d\ge3`$, at most $`d-2`$ color classes of size $`\ge p`$, and profiles not reducible by merging to Kano–Kynčl's case. A targeted search (see the report) found no earlier statement with this scope; that is not a priority claim.

## Reproducibility

The proof has **no theorem-critical computation**. Two optional checks, both `SANITY-ONLY`, standard library only, run from this directory:

| Command | What it checks | Expected last line | Time |
|---|---|---|---|
| `python3 checks/check-prime-threshold-lemma.py` | the greedy threshold lemma and its capped-mass consequence on all light profiles with $`p\le11, r\le3, j\le8`$ and $`p\le7, r\le5, j\le6`$ (exact rationals) | `threshold lemma verified on 171839 stock profiles, grid [(11, 3, 8), (7, 5, 6)]` | ~20 s |
| `python3 checks/check-prime-groups-small-cases.py` | the theorem's conclusion by exhaustive search on 160 random general-position instances with $`n=p=3`$, $`d=3`$, including the open Kano–Suzuki profile $`k=d=3`$, stocks $`(2,2,2,2,1)`$ | `all 160 random instances (n=3, d=3, profiles [...]) admit 3 colorful hull-disjoint groups` | ~5 s |
