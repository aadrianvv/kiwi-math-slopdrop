# Balanced prefix transport and full Speyer positivity for near-spanning cocircuits

Complete proof at the stated near-spanning cocircuit threshold.

**Theorem.** If $`M`$ has rank $`r`$ and every cocircuit has rank at least $`r-1`$, then every coefficient of $`g_M(t)`$ is nonnegative. No rank or size bound and no representability assumption is needed. This is a class theorem, not the general Speyer conjecture.

The aggregate transport lemma below applies more generally to any two-part upper split; higher-rank shores require an additional local comparison. The proof replaces unsuccessful pointwise higher-flag transport by transport of the entire balanced prefix cycle. The individual three-flag counterexample in the preceding note still stands.

## 1. Signed flags, and the balanced lower cycle

Use the corrected [Fink–Shaw–Speyer formula, Theorem 3.8 and Lemma 4.1](https://arxiv.org/abs/2411.19521v2), and nonnegativity of the ordinary top coefficient from [Eur–Fink–Larson](https://arxiv.org/abs/2510.05207v2). Loops or coloops give zero; under the stated cocircuit hypothesis a loopless matroid of rank at least three cannot have two positive-rank components, since each component would contain a cocircuit of rank at least $`r-1`$. The rank-at-most-two cases follow from the known rank-two formula. Simplification preserves the ranks of cocircuits, since every hyperplane is a union of parallel classes. The polynomial is unchanged under parallel extension, so we may assume simplicity when using the ordinary capacity comparisons. We work with a loopless coloopless connected matroid below.

Put $`k=r-i`$ for $`g_i`$. For $`k=0`$ use the ordinary top theorem. For $`k\ge1`$, a flat flag of length $`k`$ ending at $`H`$ has signed coefficient

```math
(-1)^{c(M/H)-1}\omega(M/H)
\prod_{j=1}^{k} A((M|F_j)/F_{j-1}),\qquad F_0=\varnothing,\quad F_k=H,
```

where $`A(L)=\deg(c_{r(L)-1}(\mathcal Q_L)\cap\mathrm{Berg}(L))=\omega(L^+)`$. The identity with the free extension follows because its extra quotient root on its Bergman fan is minus the lowest greedy basis score of the deletion: this is a largest quotient root there, so omitting it leaves the old ordinary Chern class, and rank-preserving deletion pushes the Bergman class forward. Here the sign in the corrected formula comes only from the last block. The accompanying cone intersection weight against $`W=c_k(\mathcal S_M^*)\cap[\Sigma_E]`$ is nonnegative; all cones below use the same generic displacement.

Let $`h=r(H)`$. If $`k>h`$ there is no flag ending at $`H`$. Otherwise let

```math
Z_H=c_{h-k}(\mathcal Q_{M|H})\cap\mathrm{Berg}(M|H)
```

in $`\mathbb R^H/\mathbb R\mathbf1`$. This is an effective balanced cycle of dimension $`k-1`$. At the cone of a prefix $`F_1<\cdots<F_{k-1}<H`$ its weight is exactly the product of the $`k`$ ordinary factors above: restricting to the star splits Chern roots and Bergman fans into interval-minor factors, and total degree forces each interval of rank $`d`$ to receive degree $`d-1`$. Thus the weights of prefixes are not arbitrary; collectively they are balanced.

## 2. Aggregate two-cone transport

Let $`E=H\sqcup C\sqcup D`$, with both outside parts nonempty. Fix $`h_0\in H`$ to give a **linear** normalization of $`Z_H`$, and embed $`Z_H\times\mathbb R^2`$ into the ambient quotient vector space as scores $`\xi`$ on $`H`$ with $`\xi_{h_0}=0`$, score $`-X`$ on $`C`$, and score $`-Y`$ on $`D`$. This is an integral linear embedding, not a min-normalized lift. Its generic stable intersection with $`W`$ is a positive balanced **curve** $`\Gamma`$, since the dimensions are $`k+1`$ and ambient dimension minus $`k`$.

On the curve define $`m=\min_{a\in H}\xi_a`$, $`x=X+m`$, and $`y=Y+m`$. The three flag slices in the region $`x,y\ge0`$ are

```math
x=y>0\quad(H),\qquad x=0<y\quad(H+C),\qquad y=0<x\quad(H+D).
```

Indeed subtracting $`m`$ makes the lowest prefix-block score zero, and adjoining an outside group to the terminal flat makes it equal that score. The top-dimensional cones of $`Z_H`$ give exactly the prefixes, with their ordinary factors, for the first slice. For the other slices use the *same* prefix weights from $`H`$, even though the terminal is larger. Generic displacement makes these intersections transverse and avoids all lower-dimensional walls at slice crossings; their lattice weights are the curve weights times the primitive crossing derivatives. This is also seen directly by adding the slice equation to the score-equality matrix.

Inside a top-dimensional prefix cone there are $`k`$ groups on $`H`$, plus $`C,D`$. A generic curve edge is specified by $`k`$ independent braid equalities among these $`k+2`$ groups. Their incidence graph is a forest with two components. Hence a primitive tangent vector takes just two group values whose difference is one. Relative to the lowest $`H`$-group, and upon orienting the edge, $`dx,dy\in\{0,1\}`$; edges on which both vanish carry no flow. This remains true after subdivision at changes of the minimum. The use of a generic displacement ensures no edge lies in a lower-dimensional prefix cone.

Give each oriented edge its tropical weight times $`dx`$ as $`x`$-flow, and analogously for $`y`$. **The min-normalization does not create an interior source.** At a vertex the sums of weighted outgoing derivatives of $`X`$ and $`Y`$ vanish by ordinary balancing. But the sum of those of $`m`$ is nonpositive: choose any minimizing coordinate at the vertex, whose outward slope on each edge bounds the slope of $`m`$ from above, and sum using balancing for that linear coordinate. Thus the divergence of each of the two flows at every interior vertex is nonpositive. This is what replaces conservation on a single prefix, which was false across its collapsed-prefix boundaries.

Along an $`x`$-flow path $`x-y`$ cannot decrease, because $`dx=1`$ and $`dy\le1`$. To contribute a positive crossing of the diagonal the path must start on the side $`x-y<0`$, and can cross at most once. Tracing backward, it cannot originate at an interior vertex (no sources), at infinity (the $`x`$ coordinate strictly increases at unit primitive rate on a finite polyhedral curve), or on $`y=0`$ (wrong sign). It is therefore supplied by the $`x=0`$ slice. The symmetrical argument pays negative diagonal crossings from $`y=0`$. Genericity avoids tangencies and the corner, and every actual diagonal crossing is of one of these two types. Decomposing each finite weighted directed flow into paths, allowing sinks, gives:

```math
\sum_{\text{prefixes}}\!(\text{ordinary weight in }H)\,w(\text{prefix},H)
\ \le\
\sum_{\text{prefixes}}\!(\text{same weight})\bigl[w(\text{prefix},H+C)+w(\text{prefix},H+D)\bigr]. \qquad (1)
```

Note the use of the whole balanced cycle $`Z_H`$; a single prefix cone does have extra boundary sources. On the explicit preceding three-flag counterexample, exact enumeration over all prefixes gave aggregate weights $`(1,1,1)`$ for the sender and two receivers in five generic perturbations, even though its singled-out prefix gave $`(1,0,0)`$.

## 3. Application to the polynomial

For a negatively signed $`H`$ with connected upper components $`C,D`$, send its aggregate contribution by (1). Its positive receiver $`J=H+C`$ has upper contraction isomorphic to the rank-$`r_{M/H}(D)`$ connected component $`D`$, so its unchanged top factor is $`\omega(D)`$. The normalized incoming factor includes $`\omega(C)`$. In the near-spanning cocircuit class, the only possible negative split is $`r-r(H)=2`$ into $`1+1`$: a component of $`M/H`$ contains an original cocircuit and hence has relative rank at least $`r-1-r(H)`$. In particular $`\omega(C)=1`$. Each $`C,D`$ has original rank $`r-1`$ and spans $`H`$. Thus a given receiver $`J`$ has at most one incoming $`H`$, namely $`J\cap\mathrm{cl}_M(E-J)`$; if a second were to send to $`J`$ its complement $`D=E-J`$ would determine the same flat.

For the same prefix ending at $`F<H`$, the positive capacity differs from the transported ordinary factor only by replacing $`A(H/F)`$ by $`A(J/F)`$. In $`J/F`$ the former is a hyperplane coefficient with exterior rank at least $`r-1-r(F)\ge2`$, so the single-hyperplane capacity proved below pays it. This comparison holds after simplification and also when that hyperplane is a point. Every prefix at the receiver not used by (1) is additional nonnegative capacity. This establishes every coefficient for the near-spanning cocircuit class.

## 4. Direct rank-one receiver capacity

Let $`N`$ have rank $`s`$, and $`P`$ be a hyperplane whose exterior $`D`$ has physical rank at least two in $`N`$. We show $`A(N)\ge A(N|P)`$, using only a single cut of the ordinary rank-preserving free extension on a point $`p`$. Slice its base polytope at $`x(P\cup\{p\})=s-1`$. Its edges change the left side by at most one, so the two cells are the convex hulls of their original bases. The lower cell is the principal extension on $`P`$: any basis containing $`p`$ must have an exterior element, and all old bases remain. The upper cell is the rank-$`s`$ truncation of $`N|P\oplus U_{1,\{p\}}\oplus U_{1,D}`$. These descriptions follow immediately by checking the allowed old elements and whether $`p`$ is used. On the common facet the matroid is $`(N|P)^+\oplus N/P`$: choose $`s-1`$ independent labels of $`P\cup\{p\}`$ and one exterior point. Both factors are connected (a free extension on a positive-rank loopless restriction is connected, and $`N/P`$ is loopless rank one). At a relative interior point of their product, a proper subset could attain its original $`N^+`$-rank bound only if it is a union of seam components. But $`P\cup\{p\}`$ has original rank $`s`$, not $`s-1`$, and $`D`$ has original rank at least two, not one. Hence the seam is interior, and the two cells are the full-dimensional cells of a matroid subdivision. Its top contribution by multiplicativity is $`\omega((N|P)^+)=A(N|P)`$. The full-dimensional cell contributions are nonnegative by the top theorem, so covaluativity gives the claimed inequality. This is the only ordinary receiver capacity used in the theorem.
