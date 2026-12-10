# A direct proof with the sharp inverse-width rate

**Theorem.** For every fixed $`d\ge1`$ and every full-dimensional lattice polytope $`P`$ of lattice width $`w\to\infty`$,

```math
\ell^*(P;t)/V(P)=A_d(t)/d!+O_d(w^{-1})
\quad\text{coefficientwise},
```

where $`V(P)=d!\mathrm{vol}(P)`$ and $`A_d(t)=\sum_{k=1}^d\langle {d\atop k-1}\rangle t^k`$. The error order cannot be improved uniformly. In particular this gives a second proof of [Nill's Conjecture 1.3](https://arxiv.org/html/2608.03635v1), independent of the coherent mesh argument. The new ingredient is a bound for all proper-face terms in terms of normalized facet volume alone. No external priority assertion.

## 1. Control of the toric face contributions

For a nonempty lattice face $`F`$, let $`V(F)`$ denote relative normalized lattice volume (a vertex has volume one); put $`V(\varnothing)=1`$. Then

```math
\sum_{F<P} V(F) g([F,P];1)\ \le C_d\sum_{G\text{ facet}} V(G). \qquad (1)
```

Here $`g`$ is the toric polynomial of the indicated face interval.

First, the coefficient $`\ell^1`$-norm of $`g(B;t)`$ for any Eulerian interval $`B`$ of rank $`n`$ is at most $`c_n`$ times the number of its maximal chains. This follows by induction from [Katz–Stapledon, Definition 3.7](https://arxiv.org/pdf/1411.7736): for $`n>0`$, projecting their recursion to degrees $`<n/2`$ expresses $`g(B;t)`$ as the negative truncation of the proper-element sum. The term from an element of rank $`j<n`$ has norm at most $`2^{n-j}`$ times the norm for its bottom interval. At each rank $`j`$, the total number of maximal chains of these bottom intervals is at most the number of maximal chains of $`B`$, by extending each prefix to a full chain; distinct prefixes have distinct extensions. Thus $`c_0=1,\ c_n=\sum_{j<n}2^{n-j}c_j`$ suffice. In (1), we can now bound $`g([F,P];1)`$ by a dimension-dependent constant times the number of maximal flags from $`F`$ to $`P`$.

Take one lattice triangulation of the boundary, conforming to all faces (e.g. a pulling triangulation of $`P`$, restricted to its boundary). For each flag $`F=F_f\subset F_{f+1}\subset\cdots\subset F_{d-1}\subset P`$, with $`\dim F_i=i`$ and $`F\ne\varnothing`$, and each top-dimensional simplex $`\sigma_f`$ of the triangulation on $`F`$, choose a nested chain of top-dimensional simplices $`\sigma_f\subset\sigma_{f+1}\subset\cdots\subset\sigma_{d-1}`$, one within each $`F_i`$. Purity of each face's triangulation makes each extension possible. Charge $`V(\sigma_f)`$ to the top facet simplex $`\sigma_{d-1}`$. For $`F=\varnothing`$, charge one for each flag by starting with its vertex $`\sigma_0`$ instead. Each charge is at most $`V(\sigma_{d-1})`$: normalized volume of a lattice simplex equals that of a codimension-one face times its positive integral height in the simplex's own affine lattice. This applies successively, including a point face.

For fixed target $`\sigma_{d-1}`$, one charge is determined by the starting dimension (possibly $`-1`$) and the resulting nested sequence of simplex faces. Indeed the full-dimensional simplex $`\sigma_i`$ in $`F_i`$ determines the unique $`i`$-face $`F_i`$ containing it, since different $`i`$-faces intersect only in smaller dimension. There are at most $`d!`$ such sequences per starting dimension: every suffix extends to a full flag of the facet simplex. Hence the multiplicity is at most $`(d+1)d!`$. Add across simplices and facets, using additivity of normalized volume within each face. This proves (1).

## 2. Boundary volume relative to lattice width

There is a single interior point $`c`$ at lattice height at least $`w/[2(d+1)]`$ from every facet. Choose a maximum-volume inscribed $`d`$-simplex with vertices $`v_0,\dots,v_d`$ and barycenter $`c`$. Each barycentric coordinate $`\lambda_i(x)`$ of $`x\in P`$ satisfies $`|\lambda_i(x)|\le1`$, by replacing $`v_i`$ by $`x`$ in the simplex determinant. For any primitive integral outward facet normal $`u`$, put $`M=\max_i u(v_i)`$. Every $`x\in P`$ satisfies

```math
|u(x)-M|\le\sum_i(M-u(v_i))=(d+1)(M-u(c)).
```

Therefore $`w\le\mathrm{width}_u(P)\le2(d+1)(h_P(u)-u(c))`$, since $`h_P(u)=\max_{x\in P}u(x)\ge M`$. Coning facets to $`c`$ yields the lattice-normalized pyramid identity

```math
V(P)=\sum_{G\text{ facet}}(h_P(u_G)-u_G(c)) V(G).
```

This holds also for nonlattice $`c`$: the covolume of the kernel lattice of a primitive integral functional is the Euclidean length of its normal, which cancels the conversion of lattice height to Euclidean height. Thus $`\sum_G V(G)\le 2(d+1)V(P)/w`$.

## 3. Conclusion and sharpness

[Katz–Stapledon, Lemma 7.3(2)](https://arxiv.org/pdf/1411.7736) gives

```math
h^*(P;t)-\ell^*(P;t)=\sum_{F<P}\ell^*(F;t)g([F,P];t).
```

Both factors are nonnegative, and $`\ell^*(F;1)\le V(F)`$ by the same expansion on $`F`$, including the empty face with polynomial 1. Hence each coefficient of the difference lies between 0 and its value at 1, which is $`O_d(V(P)/w)`$ by (1) and §2.

[Nill's proof of Theorem 1.1](https://arxiv.org/html/2608.03635v1#S3) already gives the same inverse-width rate for the global polynomial: his Lemma 2.1 gives $`|iP\cap\mathbb Z^d|/\mathrm{vol}(iP)=1+O_d(w^{-1})`$ for $`1\le i\le d`$, by choosing $`c=iw/(2N_d)`$ in that lemma. The $`i=0`$ lattice-point count contributes $`O_d(1/w)`$ after normalization because the pyramid bound gives $`V(P)\ge w/[2(d+1)]`$. Inversion of the Ehrhart series now gives $`h^*(P;t)/V(P)=A_d(t)/d!+O_d(w^{-1})`$. Subtracting the bounded boundary terms proves the theorem. The limit has $`d`$ simple real roots, so sign changes in disjoint small intervals around each root persist once $`w`$ is sufficiently large, and the zero constant term pins the root at 0. This proves the claimed real-rootedness.

For sharpness take $`P=m\Delta_d`$, where $`w=m`$. A coordinate facet $`F=m\Delta_{d-1}`$ has $`g([F,P];1)=1`$ and $`\ell^*(F;1)=m^{d-1}+O_d(m^{d-2})`$ for $`d>1`$, by the box count in the first proof. For $`d=1`$ the empty face contributes $`g([\varnothing,P];1)=1`$, so use that face instead. Consequently $`1-\ell^*(m\Delta_d;1)/V(m\Delta_d)`$ is at least a constant times $`1/m`$. The limit has value 1 at $`t=1`$; a uniform coefficientwise $`o(1/w)`$ estimate would contradict this.
