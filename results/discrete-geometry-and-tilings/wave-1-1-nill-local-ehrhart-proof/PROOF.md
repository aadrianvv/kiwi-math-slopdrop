> **ID:** `Wave 1.1` · **Category:** Result on Externally Posed Problem
> **Field:** Discrete geometry and tilings · **Source Year:** 2026
> **Target / Source:** [Nill, arXiv:2608.03635, Conj. 1.3](https://arxiv.org/abs/2608.03635)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Supporting Proofs:** [`supporting/01b-Nill-linear-width-rate.md`](supporting/01b-Nill-linear-width-rate.md), [`supporting/01-Nill-independent-audit.md`](supporting/01-Nill-independent-audit.md)
> **Scope & Prior-Work Credit:** Nill (2026) Thms. 1.1–1.2 prove the ordinary-h* case for all lattice polytopes and the local case for simplices, and pose Conj. 1.3; retained scope is the proof of Conj. 1.3 for all lattice polytopes, with a sharp uniform coefficientwise rate $`O_d(w^{-1})`$.
> **Independent overlapping work.** This result was also obtained independently by Zixuan He ([Zenodo 10.5281/zenodo.24858577](https://doi.org/10.5281/zenodo.24858577)) as part of a large-scale rapid publication campaign preceding the public release of this collection. The present proof was developed independently under a research workflow prioritizing mathematical review, reproducibility, and formal verification over speed of publication. The accompanying Lean 4 formalization is original to this project.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-1-1.md)
>
> **Lean ranked closure (2026-12-25):** [`wave1_1_ranked_closure`](../../../formalization/KiwiLean/Nill/Wave1_1Closure.lean) packages the complete rate, real-root/positivity, and sharpness statement for arbitrary full-dimensional lattice polytopes. The [strict 141-module cold replay](../../../formalization/WAVE1-1-SCOPE.md) passed with 213 reports using only `propext`, `Classical.choice`, and `Quot.sound`.

---

# The local Ehrhart polynomial of a lattice polytope of large width

**Status:** Complete proof candidate for Benjamin Nill's Conjecture 1.3, written 5 December 2026. No publication or priority claim. Sources and dependencies are listed below.

## Statement

**Setup and notation.** A *lattice polytope* $`P\subset\mathbb R^d`$ has all vertices in $`\mathbb Z^d`$; it is full-dimensional if $`\dim P=d`$. Its *lattice width* is $`w=\mathrm{width}(P)=\min_{0\ne u\in(\mathbb Z^d)^*}\bigl(\max_P u-\min_P u\bigr)`$. Its Ehrhart series is $`\sum_{n\ge0}|nP\cap\mathbb Z^d|\,t^n=h^*(P;t)/(1-t)^{d+1}`$, and $`h^*(P;1)=V(P):=d!\,\mathrm{vol}(P)`$ (normalized volume). The *local $`h^*`$-polynomial* (Stanley; Borisov–Mavlyutov; Katz–Stapledon, Definition 7.2) is

```math
\ell^*(P;t)=\sum_{Q\subseteq P}(-1)^{\dim P-\dim Q}\,h^*(Q;t)\,g([Q,P]^*;t),
```

the sum over all faces including the empty face (with $`h^*(\varnothing;t)=1`$), where $`g`$ is the toric $`g`$-polynomial of an Eulerian poset (Katz–Stapledon, Definition 3.7). For a lattice simplex it is the box polynomial (Katz–Stapledon, Example 7.4). For a nonempty face $`F`$, $`V(F)`$ denotes its normalized volume in the affine lattice $`\mathrm{aff}(F)\cap\mathbb Z^d`$ (a vertex has $`V=1`$), and $`V(\varnothing)=1`$. Finally $`\left\langle {d\atop j}\right\rangle`$ are the Eulerian numbers and $`A_d(t)=\sum_{k=1}^d\left\langle {d\atop k-1}\right\rangle t^k`$ is the shifted Eulerian polynomial, with $`A_d(1)=d!`$.

**Source.** Nill, *Lattice polytopes of large width have real-rooted Ehrhart $`h^*`$-polynomials*, arXiv:2608.03635v1 (4 Aug 2026). Theorem 1.2 there: for every $`d\ge1`$ there is $`C^{\square}_d>0`$ such that the local $`h^*`$-polynomial of every $`d`$-dimensional lattice simplex $`S`$ of lattice width greater than $`C^\square_d`$ has positive coefficients $`\ell^*_1(S),\dots,\ell^*_d(S)`$, a simple root at $`0`$ and $`d-1`$ distinct negative real roots. **Conjecture 1.3:** "Theorem 1.2 also holds for lattice polytopes." Nill normalizes by $`\mathrm{vol}`$ and obtains the limit $`A_d(t)`$; dividing by $`V=d!\,\mathrm{vol}`$ instead gives the limit $`A_d(t)/d!`$ used below.

**Theorem.** For each integer $`d\geq 1`$ there is a constant $`C_d`$ such that every full-dimensional lattice polytope $`P\subset\mathbb R^d`$ of lattice width $`w>C_d`$ has a local Ehrhart polynomial

```math
\ell^*(P;t)=\sum_{k=1}^{d}\ell^*_k(P)t^k
```

with positive displayed coefficients, a simple zero at zero, and $`d-1`$ distinct negative real zeros. More precisely, writing $`V(P)=d!\mathrm{vol}(P)`$ and $`A_d(t)=\sum_{k=1}^d\left\langle {d\atop k-1}\right\rangle t^k`$, one has the coefficientwise estimate, with an implied constant depending only on $`d`$,

```math
\frac{\ell^*(P;t)}{V(P)}=\frac{A_d(t)}{d!}+O_d(w^{-1}) \qquad (w\to\infty),
```

and the exponent $`-1`$ cannot be improved uniformly (§4.4). Sections 1–3 give a first proof with the weaker rate $`O_d(w^{-1/2})`$, which already implies the real-rootedness statement; Section 4 gives a second, shorter proof with the sharp rate (it reproduces [`supporting/01b-Nill-linear-width-rate.md`](supporting/01b-Nill-linear-width-rate.md) so that this file is self-contained).

## 1. Two facts about a regular lattice subdivision

Use Katz and Stapledon's local Ehrhart polynomial. For a regular lattice polyhedral subdivision `S` of `P`, their Lemma 7.12(4) writes the local polynomial as a sum over cells of their local Ehrhart polynomials multiplied by local link polynomials. Both factors are coefficientwise nonnegative (Theorems 6.1 and 7.17). A full-dimensional cell has carrier `P` and trivial link, so its multiplier is exactly 1 (Katz–Stapledon, proof of Corollary 4.6: $`l_B(\Gamma,x,y;t)=1`$ when $`\sigma(y)=x`$ and $`y`$ has the rank of $`x`$). Consequently, if `J` is any chosen collection of full-dimensional cells, then

```math
R(t)=\ell^*(P;t)-\sum_{Q\in J}\ell^*(Q;t)\quad\text{is coefficientwise nonnegative}.
```

Also `ℓ*(P;t) ≤ h*(P;t)` coefficientwise, by the face expansion `h*(P;t) = ∑_{F≤P} ℓ*(F;t) g([F,P];t)` (Katz–Stapledon, Lemma 7.3(2)) and nonnegativity of the toric g-polynomial (their formula (8)). Since `h*(P;1)=V(P)`,

```math
0\le [t^i]R(t)\le R(1)\le V(P)-\sum_{Q\in J}\ell^*(Q;1).
```

Thus there is no need to identify, or even count, the boundary cells or the links.

## 2. A coarse lattice grid occupies almost all the volume

By Averkov, Hofscheier and Nill, Corollary 2.2, after an integral unimodular *linear* change of coordinates, `P` contains a real translate of `(w/(d Flt(d))) Δ_d`. Thus it contains a translate `c+[-L/2,L/2]^d` of an axis-parallel cube with `L=w/(d² Flt(d))`. The real center `c` is used only in the volume estimate; no nonlattice translation of `P` is made.

Let `m = floor(sqrt(L))` for `L` sufficiently large, and use the mesh-`m` grid, whose vertices lie in `m Z^d`. Put `δ=2m/L<1` and `P'=(1−δ)P+δc`. Convexity yields

```math
P'+[-m,m]^d=(1-\delta)P+\delta\bigl(c+[-L/2,L/2]^d\bigr)\subseteq P .
```

Any mesh cube meeting `P'` lies in `P`, since the coordinatewise distance between two points of a mesh cube is at most `m`. If `U` is the union of all whole mesh cubes contained in `P`, then

```math
(1-\delta)^d\le\frac{\mathrm{vol}(U)}{\mathrm{vol}(P)}\le1.
```

Crucially, intersecting the grid with `P` does **not** generally give a lattice subdivision. Instead take the regular subdivision of the finite configuration `P∩Z^d` from heights `F(x)=∑ᵢ f(xᵢ)`, where `f` is the piecewise-linear interpolation of `s²` at `m Z`. The affine extension of the interpolation on `[jm,(j+1)m]` is a global lower supporting function for `f`, and equality holds exactly on that interval (adjacent segment slopes differ strictly). Summing those affine functions gives a lower support whose equality region on the configuration is exactly the lattice points of the mesh cube. Whenever the whole cube lies in `P`, all its vertices are configuration points and the projected lower face is the entire cube. Taking the convex hull of all configuration points gives `P` since its vertices are lattice points. All other subdivision cells likewise have lattice vertices.

Instead of triangulating boundary cells, we can expose the desired staircase simplices directly. Restrict the point configuration to the vertex set of the first subdivision. Its convex hull is still $`P`$, and the vertices of that configuration lying in a full mesh cube are precisely its corners: in a polytopal complex a zero-dimensional cell meeting another cell must be a face of it. Add a sufficiently small positive multiple of $`H(x)=-\sum_{i<j}x_ix_j`$ to $`F`$ on this finite vertex set. On the cube with least corner $`v`$, modulo an affine function, $`H(v+m\varepsilon)=-m^2\binom{k}{2}`$, where $`\varepsilon`$ is a zero-one vector of weight $`k`$. For a permutation $`\pi`$, the affine function $`-m^2\sum_{i=1}^{d}(i-1)\varepsilon_{\pi(i)}`$ is a lower support: the sum of any $`k`$ distinct weights from $`0,\ldots,d-1`$ is at least $`\binom{k}{2}`$, with equality exactly for the first $`k`$ positions. Accordingly its contacts are exactly the vertices of the staircase simplex for $`\pi`$. Add the scaled support, restoring the affine part of $`H`$, to the old support for the cube. Outside the cube the old inequality was strict; there are finitely many constraints, cubes and permutations, so all these strict inequalities persist for a single sufficiently small perturbation. Thus the new regular lattice subdivision contains all $`d!`$ staircase simplices in every full mesh cube as full-dimensional cells. They partition each cube (order the fractional coordinates). The successive partial sums of the $`e_{\pi(i)}`$ form a unimodular basis, so all of these simplices are integrally affinely equivalent to $`m\Delta_d`$. The other cells need not be simplices.

## 3. The common contribution and the estimate

Let `B_m(t)=ℓ*(m Δ_d;t)`. Its box-polynomial formula (Katz–Stapledon, Example 7.4) gives

```math
[t^k]B_m(t)=\#\{(a_0,...,a_d)\in\{1,...,m-1\}^{d+1}:\ \textstyle\sum_i a_i=km\}
=\sum_{j=0}^{k}(-1)^j\binom{d+1}{j}\binom{(k-j)m+j-1}{d}.
```

In the last formula $`1\le k\le d`$, $`m>d+1`$, and binomials with top smaller than (d) vanish. This is bounded stars-and-bars after setting $`b_i=a_i-1`$. Terms with $`j>k`$ vanish. The box coordinates give the equation above because the $`i`$-th spatial coordinate is $`m\lambda_i=a_i`$ for $`i\geq 1`$ and the height being integral then forces $`m\lambda_0=a_0`$ integral as well. Hence, coefficientwise,

```math
B_m(t)/m^d=A_d(t)/d!+O_d(m^{-1}),\qquad B_m(1)/m^d=1+O_d(m^{-1}).
```

This follows from the usual Eulerian alternating-sum formula, including the zero `j=k` leading term.

If there are `N` selected top simplices, `Nm^d=V(U)` and

```math
\ell^*(P;t)/V(P)=\frac{V(U)}{V(P)}\frac{B_m(t)}{m^d}+R(t)/V(P).
```

By §1, each coefficient of the last term is nonnegative and at most
`1 - (V(U)/V(P))(B_m(1)/m^d) = O_d(m/L+1/m)`.
Together with §2 and the choice of `m` this proves the estimate.

The shifted Eulerian polynomial has $`d`$ simple real roots, including zero and $`d-1`$ negative ones. Choose pairwise disjoint short real intervals with a sign change around each negative root, all lying strictly below zero. Coefficient closeness preserves every sign at their endpoints and makes each coefficient in degrees (1,...,d) positive. The constant term is zero for full-dimensional $`P`$ (Katz–Stapledon, Lemma 7.3(4)); therefore there are $`d`$ distinct real roots counting the root zero, exactly as required. (In detail: $`\ell^*(P;t)/t`$ has degree exactly $`d-1`$ because $`\ell^*_d>0`$, and it changes sign in each of the $`d-1`$ disjoint negative intervals, so its roots are exactly one simple root in each interval; the zero at $`t=0`$ is simple because $`\ell^*_1>0`$. All constants depend only on $`d`$, since the error bound is uniform in $`P`$.) The same proof includes $`d=1`$, with no negative-root intervals.

## 4. Second proof, with the sharp inverse-width rate

This section proves $`\ell^*(P;t)/V(P)=A_d(t)/d!+O_d(w^{-1})`$ coefficientwise; with the root argument at the end of §3 it gives the Theorem again. (Reproduced from [`supporting/01b-Nill-linear-width-rate.md`](supporting/01b-Nill-linear-width-rate.md).) The new ingredient is a bound for all proper-face terms in terms of normalized facet volume alone.

### 4.1 Control of the toric face contributions

For every full-dimensional lattice polytope $`P`$,

```math
\sum_{F<P} V(F)\, g([F,P];1)\ \le C_d\sum_{G\text{ facet}} V(G), \qquad (1)
```

the sum over all proper faces including $`F=\varnothing`$, where $`g`$ is the toric polynomial of the indicated face interval.

First, the coefficient $`\ell^1`$-norm of $`g(B;t)`$ for any Eulerian interval $`B`$ of rank $`n`$ is at most $`c_n`$ times the number of its maximal chains. This follows by induction from [Katz–Stapledon, Definition 3.7](https://arxiv.org/pdf/1411.7736): for $`n>0`$, the term $`x=\hat1`$ of their recursion $`t^ng(B;t^{-1})=\sum_{x\in B}g([\hat0,x];t)(t-1)^{n-\rho(x)}`$ is $`g(B;t)`$, while $`t^ng(B;t^{-1})`$ has only monomials of degree $`>n/2`$; projecting to degrees $`<n/2`$ therefore expresses $`g(B;t)`$ as minus the truncation of the proper-element sum $`\sum_{x<\hat1}g([\hat0,x];t)(t-1)^{n-\rho(x)}`$. The term from an element of rank $`j<n`$ has norm at most $`2^{n-j}`$ times the norm for its bottom interval. At each rank $`j`$, the total number of maximal chains of these bottom intervals is at most the number of maximal chains of $`B`$, by extending each prefix to a full chain; distinct prefixes have distinct extensions. Thus $`c_0=1,\ c_n=\sum_{j<n}2^{n-j}c_j`$ suffice. In (1), we can now bound $`g([F,P];1)`$ by a dimension-dependent constant times the number of maximal flags from $`F`$ to $`P`$.

Take one lattice triangulation of the boundary, conforming to all faces (e.g. a pulling triangulation of $`P`$, restricted to its boundary). For each flag $`F=F_f\subset F_{f+1}\subset\cdots\subset F_{d-1}\subset P`$, with $`\dim F_i=i`$ and $`F\ne\varnothing`$, and each top-dimensional simplex $`\sigma_f`$ of the triangulation on $`F`$, choose a nested chain of top-dimensional simplices $`\sigma_f\subset\sigma_{f+1}\subset\cdots\subset\sigma_{d-1}`$, one within each $`F_i`$. Purity of each face's triangulation makes each extension possible. Charge $`V(\sigma_f)`$ to the top facet simplex $`\sigma_{d-1}`$. For $`F=\varnothing`$, charge one for each flag by starting with its vertex $`\sigma_0`$ instead. Each charge is at most $`V(\sigma_{d-1})`$: normalized volume of a lattice simplex equals that of a codimension-one face times its positive integral height in the simplex's own affine lattice. This applies successively, including a point face.

For fixed target $`\sigma_{d-1}`$, one charge is determined by the starting dimension (possibly $`-1`$) and the resulting nested sequence of simplex faces. Indeed the full-dimensional simplex $`\sigma_i`$ in $`F_i`$ determines the unique $`i`$-face $`F_i`$ containing it, since different $`i`$-faces intersect only in smaller dimension. There are at most $`d!`$ such sequences per starting dimension: every suffix extends to a full flag of the facet simplex. Hence the multiplicity is at most $`(d+1)d!`$. Since $`\sum_{\sigma_f}V(\sigma_f)=V(F)`$ (additivity of normalized volume within each face), summing the charges gives $`\sum_{F<P}V(F)\cdot\#\{\text{maximal chains of }[F,P]\}\le(d+1)d!\sum_G V(G)`$, which with the norm bound proves (1).

### 4.2 Boundary volume relative to lattice width

There is a single interior point $`c`$ at lattice height at least $`w/[2(d+1)]`$ from every facet. Choose a maximum-volume inscribed $`d`$-simplex with vertices $`v_0,\dots,v_d`$ and barycenter $`c`$. Each barycentric coordinate $`\lambda_i(x)`$ of $`x\in P`$ satisfies $`|\lambda_i(x)|\le1`$, by replacing $`v_i`$ by $`x`$ in the simplex determinant. For any primitive integral outward facet normal $`u`$, put $`M=\max_i u(v_i)`$. Every $`x\in P`$ satisfies

```math
|u(x)-M|\le\sum_i(M-u(v_i))=(d+1)(M-u(c)).
```

Therefore $`w\le\mathrm{width}_u(P)\le2(d+1)(h_P(u)-u(c))`$, since $`h_P(u)=\max_{x\in P}u(x)\ge M`$. Coning facets to $`c`$ yields the lattice-normalized pyramid identity

```math
V(P)=\sum_{G\text{ facet}}(h_P(u_G)-u_G(c))\, V(G).
```

This holds also for nonlattice $`c`$: the covolume of the kernel lattice of a primitive integral functional is the Euclidean length of its normal, which cancels the conversion of lattice height to Euclidean height. Thus $`\sum_G V(G)\le 2(d+1)V(P)/w`$. Since every $`V(G)\ge1`$, the same identity also gives $`V(P)\ge w/[2(d+1)]`$.

### 4.3 Conclusion

[Katz–Stapledon, Lemma 7.3(2)](https://arxiv.org/pdf/1411.7736) gives

```math
h^*(P;t)-\ell^*(P;t)=\sum_{F<P}\ell^*(F;t)\,g([F,P];t).
```

Both factors are nonnegative (Lemma 7.3(3) and formula (8)), and $`\ell^*(F;1)\le V(F)`$ by the same expansion on $`F`$, including the empty face with polynomial 1. Hence each coefficient of the difference lies between 0 and its value at 1, which is $`O_d(V(P)/w)`$ by (1) and §4.2.

[Nill's proof of Theorem 1.1](https://arxiv.org/html/2608.03635v1#S3) already gives the same inverse-width rate for the global polynomial: his Lemma 2.1 (Basu–Oertel) gives $`e^{-1/c}\le|K\cap\mathbb Z^d|/\mathrm{vol}(K)\le e^{1/c}`$ whenever $`\mathrm{width}(K)>cN_d`$; applied to $`K=iP`$ ($`1\le i\le d`$, width $`iw`$) with $`c=iw/(2N_d)`$ it gives $`|iP\cap\mathbb Z^d|/\mathrm{vol}(iP)=1+O_d(w^{-1})`$. The $`i=0`$ lattice-point count contributes $`O_d(1/w)`$ after normalization because $`V(P)\ge w/[2(d+1)]`$ (§4.2). Inversion of the Ehrhart series, $`h^*_j=\sum_{i=0}^j(-1)^{j-i}\binom{d+1}{j-i}|iP\cap\mathbb Z^d|`$, now gives $`h^*(P;t)/V(P)=A_d(t)/d!+O_d(w^{-1})`$, because $`\sum_{i=0}^{j}(-1)^{j-i}\binom{d+1}{j-i}i^d=\left\langle {d\atop j-1}\right\rangle`$. Subtracting the bounded boundary terms proves the coefficientwise estimate of the Theorem, and the root argument at the end of §3 applies verbatim.

### 4.4 Sharpness

For sharpness take $`P=m\Delta_d`$, where $`w=m`$. A coordinate facet $`F=m\Delta_{d-1}`$ has $`g([F,P];1)=1`$ and $`\ell^*(F;1)=m^{d-1}+O_d(m^{d-2})`$ for $`d>1`$, by the box count in §3. For $`d=1`$ the empty face contributes $`g([\varnothing,P];1)=1`$, so use that face instead. Consequently $`1-\ell^*(m\Delta_d;1)/V(m\Delta_d)`$ is at least a constant times $`1/m`$. The limit has value 1 at $`t=1`$; a uniform coefficientwise $`o(1/w)`$ estimate would contradict this.

## Prior work and what is new

- [Nill (2026), arXiv:2608.03635v1](https://arxiv.org/abs/2608.03635): Theorem 1.1 (real-rooted $`h^*`$ for all lattice polytopes of large width), Theorem 1.2 (local $`h^*`$ of lattice simplices), Lemma 2.1 (Basu–Oertel lattice-point/volume comparison, [Basu–Oertel, SIAM J. Optim. 27 (2017), Lemma 3.8]) and Lemma 2.2 (stability of simple real roots). The ordinary polynomial for all polytopes and the local polynomial for simplices are his results; §4.3 reuses his Theorem 1.1 argument with an explicit rate.
- [Katz–Stapledon, Adv. Math. 286 (2016)](https://arxiv.org/pdf/1411.7736): Definition 3.7 (toric $`g`$), formula (8) ($`g\ge0`$ for face intervals), Theorem 6.1 (nonnegativity of local $`h`$-polynomials of rational subdivisions), Definition 7.2 and Lemma 7.3 ((2) face expansion of $`h^*`$; (3) $`\ell^*\ge0`$; (4) $`\ell^*_0=0`$, $`\ell^*_1=\#\mathrm{int}(P)\cap\mathbb Z^d`$), Example 7.4 (box polynomial), Lemma 7.12(4) (local $`h^*`$ under subdivision), Theorem 7.17.
- [Averkov–Hofscheier–Nill, Manuscripta Math. 170 (2023)](https://link.springer.com/article/10.1007/s00229-021-01363-x), Corollary 2.2: every convex body $`K\subseteq\mathbb R^d`$ contains an $`\mathbb R`$-unimodular copy of $`\frac{\mathrm{width}(K)}{\mathrm{Flt}(d)\,d}\Delta_d`$.
- What is new: the statement of Nill's Conjecture 1.3 for arbitrary lattice polytopes, with a uniform coefficientwise rate $`O_d(w^{-1})`$ that is sharp. The two ingredients not in Nill's note are (i) the mesh/staircase regular subdivision in §§1–3 and (ii) the bound (1) of the toric face contributions by facet volume together with $`\sum_G V(G)=O_d(V(P)/w)`$ in §4.
- Searches (December 2026 campaign): arXiv API title/abstract queries "lattice width" + real-rooted, "local h*" + width, "box polynomial" + width, author Nill + "large width"; web search for the conjecture. Only Nill's note was found; no later proof of Conjecture 1.3 was located (negative search result, not a priority certificate).

- Zenodo record (added in the verification campaign, 11 December 2026): the same theorem is stated in Z. He, *An Eulerian limit for local Ehrhart polynomials at large lattice width*, Zenodo [10.5281/zenodo.24858577](https://doi.org/10.5281/zenodo.24858577) (record created 5 December 2026). Its Theorem 2 is Nill's Conjecture 1.3 for every full-dimensional lattice polytope, and its Theorem 1 is the coefficientwise limit $`\ell^*(P;t)/\mathrm{vol}(P)\to A_d(t)`$ with error $`O_d(w^{-1})`$. The record bounds the toric face contributions by normalized facet volumes and the total facet volume by a constant times $`V(P)/w`$, as in §4 here. Not in the record: the sharpness of the exponent (§4.4) and the proof by the mesh/staircase subdivision in §§1–3.

## Reproducibility

The proof uses no computation. A `SANITY-ONLY` check, [`checks/sanity_local_hstar.py`](checks/sanity_local_hstar.py) (command and verbatim expected output in [`checks/REPLAY.md`](checks/REPLAY.md)), computes $`\ell^*`$ from the defining face sum for dilated simplices and dilated cubes (a nonsimplex family) in dimensions $`d\le6`$, confirms the box formula of §3 against the definition, and observes the $`O(1/w)`$ rate and real-rootedness for widths up to 80.

## Sources and scope

- [Nill (2026), Theorems 1.1–1.2 and Conjecture 1.3](https://arxiv.org/html/2608.03635v1). The ordinary polynomial for all polytopes and local polynomial for simplices are his results. The claim here concerns the local polynomial of arbitrary lattice polytopes. Point-counting on a single simplex does not suffice for that statement.
- [Katz–Stapledon, Local h-polynomials, invariants of subdivisions, and mixed Ehrhart theory](https://arxiv.org/pdf/1411.7736), formula (8), Theorems 6.1 and 7.17, Lemmas 7.3 and 7.12.
- [Averkov–Hofscheier–Nill, Generalized flatness constants, spanning lattice polytopes, and the Gromov width](https://link.springer.com/article/10.1007/s00229-021-01363-x), Corollary 2.2.
- An initial exact-title, citation and statement search found Nill's paper but no primary source settling the arbitrary-polytope local case. This is not a guarantee of absolute priority. No outreach or publication has been made.
