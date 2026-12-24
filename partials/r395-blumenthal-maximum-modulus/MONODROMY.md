# Blumenthal rigidity with doubly transitive logarithmic-derivative monodromy

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

A ramified case of [Hayman–Lingham Problem 2.15](https://arxiv.org/pdf/1809.07200#page=29), complementary to the [unramified argument](PROOF.md). This still does **not** settle the problem for all polynomials or all entire functions. The same prior-work qualifications apply, in particular the [Hayman–Tyler–White](https://doi.org/10.1090/conm/591/11833) case of at most four nonzero terms.

For a nonzero polynomial write $M_f(r)=\max_{|z|=r}|f(z)|$ and $f^*(z)=\overline{f(\bar z)}$. Removing a monomial factor shifts $P_f(z)=zf'(z)/f(z)$ by a constant and does not change its monodromy.

**Theorem.** Let $f,g$ be polynomials with $M_f=M_g$ on the positive axis. Suppose $P_f$, as a rational map after cancellation, has doubly transitive monodromy on its sheets. Then
$$
g(z)=\eta f(\xi z)\quad\text{or}\quad g(z)=\eta f^*(\xi z),\qquad |\eta|=|\xi|=1 .
$$
There is no hypothesis on $P_g$ or on the first and last gaps of either polynomial.

Here monodromy is equivalently the action of the Galois group of the inverse equation over $\mathbb C(t)$ on its roots. A sufficient condition checkable directly on $P_f$ is given at the end.

## 1. A common product and equal degrees

Remove the same power of $z$ at zero and normalize both constant terms to $1$ using the leading asymptotics at zero. Assume both polynomials now have positive degree $d$ (determined by growth at infinity). The lowest positive exponent $e$ and the gap $h$ from degree $d$ to the next lower exponent agree for the two polynomials: near zero,
$$
M_f(r)=1+|[z^e]f|r^e+O(r^{e+1}),
$$
and we can apply the same observation to the reversed polynomials at infinity.

For small positive $r$ a maximizing point can be selected analytically at zero: $r^{-e}\log|f(re^{i\theta})|$ extends real analytically there and at $r=0$ has $e$ nondegenerate maxima. Continue each by the implicit function theorem. Compactness restricts the maximizing points to these branches, and their finitely many real analytic value germs have a fixed ordering for sufficiently small positive $r$. Choose one branch for each polynomial. Angular stationarity and radial differentiation on the chosen branches give
$$
P_f(z_f(r))=P_g(z_g(r))=t(r)=r(\log M_f)'(r)
=e|[z^e]f|r^e+O(r^{e+1}).
$$
The local inverses along these branches give algebraic Puiseux germs $X(t),Y(t)$ vanishing at zero, using the positive $e$-th root of $t$. Hence
$$
XX^*=YY^*, \tag{1}
$$
where star conjugates coefficients, since the two maximizing radii coincide.

Work in the simultaneous splitting field $L$ of the four inverse equations for $P_f,P_g,P_f^*,P_g^*$ over $\mathbb C(t)$, embedded in the Puiseux field at zero. Write $G$ for its Galois group. For each of $U=X,X^*,Y,Y^*$, write $H_U$ for its stabilizer. These inverse equations are irreducible by the degree formula for a rational function field extension. The number $n_f$ of sheets for $X$ is the number of distinct roots of $f$: the poles of $P_f$ are precisely these roots, all simple, and $P_f(\infty)=d$. The product of the inverse branches is
$$
\prod_{i=1}^{n_f} X_i=c_f T,\qquad T=\frac{t}{d-t},\quad c_f\ne0 ,
$$
by comparing constant and leading coefficients in the inverse equation. The analogous formulas hold for the other maps. Multiplying all $G$-translates of (1) and comparing orders at zero shows $2|G|/n_f=2|G|/n_g$. Write $n=n_f=n_g$.

If $e=1$ or $h=1$ the [unramified argument](PROOF.md) applies. Hence assume $e,h\ge2$. Since $e,h$ are the respective local degrees at zero and infinity, $n\le2$ now requires $e=h=n=2$. When $e=h=n$, $P_f/(d-P_f)$ is a constant times $z^n$ by its zeros and poles, and similarly for $g$. These constants have equal modulus by the first nonconstant Taylor coefficients, so rotation identifies the logarithmic derivatives, hence the polynomials. Assume henceforth $n\ge3$.

**Two elementary finishes.** If a member $U$ of the $X$ pair and a member $W$ of the $Y$ pair have the same stabilizer, then $\mathbb C(U)=\mathbb C(W)$ by Galois correspondence, since $t$ belongs to both. Thus $W=cU/(1+bU)$ because they are rational generators vanishing at zero. Equality $UU^*=WW^*$ gives $|c|=1$ and, if $b\ne0$, $U^*=-bU/(\bar b(1+bU))$. So $W$ is a rotation of $U$ or $U^*$, giving the conclusion by the inverse equations and integration of logarithmic derivatives. Also, if $W=cU_i$ for **any** conjugate branch $U_i$, substitution gives equality of the corresponding logarithmic derivatives after this scaling. Normalization at zero and equality of the moduli of the first nonconstant coefficients give $|c|=1$.

## 2. Centered divisors

Use divisors in the one-variable function field $L$, with the usual integral orders. Real linear combinations supported over $t=0,d$ form a Euclidean space with the places as orthonormal basis; $G$ acts by isometries. Put
$$
u_U=\operatorname{div}U-\frac1n\operatorname{div}T,\qquad
V_U=\operatorname{span}_{\mathbb R} G u_U .
$$
All these divisors are supported over $0,d$. Their orbit sums vanish by the product formula. At a place over zero exactly $e$ of the $n$ inverse branches tend to zero, each with order $\operatorname{ord}(t)/e$; the others have order zero. At a place over $d$ exactly $h$ tend to infinity with order $-\operatorname{ord}(t-d)/h$, the others having order zero. These statements follow from the local degrees and hold at every such place by Galois conjugacy. Thus the four vectors have the same norm: at each place the sum of squares over the $n$ branches is the same for all four equations, and the branch norms within each equation coincide.

Their common norm is positive: otherwise $e=h=n$, forcing cyclic monodromy of $P_f$, not doubly transitive for $n\ge3$. By (1),
$$
u_X+u_{X^*}=u_Y+u_{Y^*}. \tag{2}
$$

For a doubly transitive $n$-action, the sum-zero subspace of its permutation representation is irreducible over $\mathbb R$: every commuting matrix has constant diagonal and constant off-diagonal, so an invariant orthogonal projection on the sum-zero space is scalar. Thus $V_X$ is a copy of this $(n-1)$-dimensional representation, by sending the basis vectors to the orbit of $u_X$. The same holds for $X^*$. Each such orbit is a regular simplex of $n$ vectors; the stabilizer of $u_U$ is exactly $H_U$.

The left side of (2) is nonzero. Otherwise $u_{X^*}=-u_X$, so $H_{X^*}=H_X$ and $XX^*\in\mathbb C(X)$ has divisor $(2/n)\operatorname{div}T$. We use the following observation repeatedly:

> For any doubly transitive inverse action of degree $n\ge3$, no element $A$ of $\mathbb C(U)^\times$ has $\operatorname{div}A=q\operatorname{div}T$ with nonintegral rational $q$.

Indeed write $q=a/b$ in lowest terms, $b>1$. Then $A^b=cT^a$ since functions of zero divisor are constant. By Bézout, $\mathbb C(U)$ contains $T^{1/b}$ up to a constant. This generates a nontrivial cyclic extension of $\mathbb C(t)$ of degree $b$ (use the simple zero of $T$). But $H_U$ is maximal since the action is doubly transitive, so there is no proper intermediate field. The whole extension cannot be cyclic by double transitivity and $n\ge3$.

At least one of $V_X,V_{X^*}$ has nonzero orthogonal projection of the common vector in (2); otherwise this vector would be perpendicular to itself. Projecting the right side to that space shows that one of $V_Y,V_{Y^*}$ maps onto it by irreducibility. Each is a quotient of an $(n-1)$-dimensional sum-zero permutation space, so that projection is an isomorphism on the selected space. Its sum-zero permutation representation is therefore isomorphic to that of a doubly transitive action. This implies double transitivity: adding the constant line gives the same representation, whose commuting algebra has dimension two, the number of orbits on ordered pairs. Conjugation by star gives the same conclusion for the other member of the pair.

## 3. Two simplex facts

We give details to avoid any classification of multiply transitive groups. For two of these doubly transitive actions consider nonzero marked vectors $v,w$ in their sum-zero simplex models, i.e. the images of the centered basis vectors. These can be placed by any equivariant isomorphisms into invariant subspaces of a common orthogonal $G$-space. Label the orbit of $v$ by $v_1,\ldots,v_n$.

If the two irreducible representations are not isomorphic the spaces are orthogonal by equivariant projection. Otherwise $H_w$ has exactly two orbits on the $v_i$, by the dimension of the fixed space in the isomorphic permutation representations. Take a smaller orbit $B$, of size $k\le n/2$. Its $n$ translates indexed by the $w_j$ are well-defined and distinct, since $H_w$ is maximal and $B$ is not invariant under $G$. By double transitivity on the $v_i$, each point lies in $k$ translates and each ordered pair of distinct points lies in
$$
\lambda=\frac{k(k-1)}{n-1}
$$
translates. In particular this number is integral.

**Angle bound.** If $n\ge4$ and $H_v\ne H_w$, then
$$
|\langle v,w\rangle|<\tfrac12\|v\|\|w\| . \tag{3}
$$
Normalize both orbits to unit length. The inner products $\langle v_i,w\rangle$ have two possible values, constant on the two orbits, and sum to zero. Their squared sum is at most $n/(n-1)$ by the regular simplex identity $\sum v_i v_i^\top=\frac n{n-1}\Pi$ for projection $\Pi$ onto their span. Thus the absolute values on the smaller and larger orbit are bounded by $\sqrt{(n-k)/(k(n-1))}$ and $\sqrt{k/((n-k)(n-1))}$ respectively. If $k=1$, the marked $v$ cannot be the fixed point because the stabilizers differ but have the same size; the bound is then $1/(n-1)$. The value $k=2$ is impossible by integrality, and $k=3$ requires $n=7$ for $n\ge6$, giving $\sqrt{2/9}<1/2$. For $k\ge4$ the asserted strict bound follows at once.

**Coincident spaces.** If $V_U=V_W$ for original divisor vectors, then $W=cU_i$ for some conjugate branch $U_i$. Indeed the $H_W$-fixed line in this common space is spanned by $\sum_{i\in B}u_{U_i}$. By the equal norms and the simplex inner products,
$$
a u_W=\varepsilon\sum_{i\in B}u_{U_i},\qquad
a=\sqrt{\frac{k(n-k)}{n-1}},\quad \varepsilon\in\{1,-1\}.
$$
The coordinates are rational and the vectors nonzero, so $a$ is rational; as $a^2=k-\lambda$ is an integer, $a$ is an integer. The $H_W$-invariant function
$$
W^a\Big(\prod_{i\in B}U_i\Big)^{-\varepsilon}\ \in\ \mathbb C(W)
$$
has divisor $((a-\varepsilon k)/n)\operatorname{div}T$. For $k>1$, $0<a<k\le n/2$ gives a nonintegral coefficient, impossible by the observation in §2. For $k=1$ only $\varepsilon=1$ is possible, giving $W=cU_i$.

## 4. The four vectors

Assume no stabilizer from the $X$ pair equals one from the $Y$ pair, and no space from one pair equals a space from the other: otherwise the elementary finishes and the coincident-spaces fact apply. The two spaces within at least one pair are distinct, since otherwise the nonzero common vector in (2) lies in the intersection of two irreducible spaces and makes them equal. Interchange the pairs if necessary so $V_Y\ne V_{Y^*}$.

Project (2) orthogonally away from $V_Y$. The three remaining vectors are nonzero, each projection being an equivariant isomorphism on its original irreducible space onto its image. Thus their stabilizers are unchanged. If $H_X=H_{X^*}$, the sum on the left is fixed by this subgroup, which gives $H_X=H_{Y^*}$ by equality of orders, a contradiction. Hence the three stabilizers are distinct. For $n\ge4$ this is impossible by (3): three unit vectors with all pairwise inner products of absolute value less than $1/2$ are linearly independent by strict diagonal dominance of their Gram matrix.

For $n=3$ the projected relation involves three distinct stabilizers and three isomorphic actions. To see the last assertion, none of the three unit vectors can be orthogonal to both others; hence the graph joining nonorthogonal vectors is connected, and adjacent representations are isomorphic. The three stabilizers are conjugate because $k=1$ in the two-orbit argument. Their common conjugacy class has size three, as a point stabilizer in a doubly transitive action of degree three fixes no other point. Star permutes that class, interchanging $H_X$ and $H_{X^*}$, so it fixes $H_{Y^*}$, i.e. $H_Y=H_{Y^*}$. If $V_X\ne V_{X^*}$, projecting away from $V_X$ now forces $H_{X^*}=H_Y$, as before. Otherwise $V_X=V_{X^*}$ and the sum on the left of (2) is a nonzero vector in that irreducible space fixed by $H_Y$. This last possibility needs a separate check below.

In that last case $u_{X^*}=u_{X_j}$ by the coincident-spaces fact, for a branch different from $X$. Write $Z$ for the third branch. Then $H_Z=H_Y=H_{Y^*}$, so $Y=M(Z)$ and $Y^*=N(Z)$ for Möbius functions $M,N$. By (1) and the product formula,
$$
M(Z)N(Z)=cT/Z=c\,\frac{P_f(Z)}{Z(d-P_f(Z))}.
$$
If $e=2$, the third branch tends at zero to the sole nonzero preimage of $0$ under $P_f$, an unramified point. Both $M$ and $N$ vanish there, impossible since the right side has a simple zero there as a rational function of $Z$. If $e=3$, both $M,N$ vanish at $Z=0$. The right side has a pole of order $h-1\ge1$ at $Z=\infty$, so at least one of $M,N$ also fixes infinity. That one is a scaling, which concludes by the second elementary finish.

## 5. A sufficient condition

Suppose every branch value other than $0,d$ has just one ramified preimage of local degree two, and the fibers of $0,d$ have no ramification except possibly at $0,\infty$ respectively. If $e=h=n$ the direct binomial case of §1 applies. Otherwise at least one of those two fibers contains an unramified point. The normal subgroup generated by the transpositions from the other branch values has orbits forming a block system. On these blocks the monodromy is cyclic, generated by the two remaining branch permutations which are inverse on blocks by the sphere relation. One fixes a block because of the unramified point, hence this transitive cyclic action is trivial. The transpositions thus generate a transitive group, necessarily the full symmetric group (use a spanning tree of their edge graph). This verifies the hypothesis for $n\ge2$ under that condition.
