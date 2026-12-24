# Multiplicities at 16 and 81 general points in projective four-space

Proof draft, characteristic zero. This is a case of the **powers** version of Fröberg–Iarrobino and hence also of Fröberg for arbitrary generic forms. Unlike a rank experiment, it works for every multiplicity by the same two small grids. See §4 on prior scope: the 16-point result follows from a limiting scheme in Évain’s proof; the 81-point case goes further. No priority claim.

**Theorem.** For $k=2,3$ and every $m\ge1$, $k^4$ general points in $\mathbb P^4$ impose independent order-$(m-1)$ jets up to the dimension bound in every degree $t$. Explicitly the dimension of the degree-$t$ space vanishing with multiplicity at least $m$ at all points is
\[
 \max\{0,\binom{t+4}{4}-k^4\binom{m+3}{4}\}.
\]
The transition is between $2m$ and $2m+1$ if $k=2$, and between $3m+1$ and $3m+2$ if $k=3$. Consequently $16$ or $81$ general linear forms in five variables, all raised to the same positive power $d$, give the full predicted Hilbert series. So do $16$ or $81$ general degree-$d$ forms.

## 1. A complete intersection grid and simultaneous jets

Dehomogenize on an affine chart. Let $G_i(x_i)=\prod_{j=0}^{k-1}(x_i-j)$ for $1\le i\le4$, let $Z=\{0,\ldots,k-1\}^4$, and $D=\mathbb K^Z$. Denote by $Q_h\subset D$ the values of polynomials of degree at most $h$; take it zero for negative $h$. The grid monomials $x^\beta$, $0\le\beta_i<k$, are a basis after evaluation by ordinary tensor interpolation. Those of total degree $\le h$ span $Q_h$ by division by the monic $G_i$. Write $R=4(k-1)$. With
\[
 \langle f,g\rangle=\sum_{z\in Z} w_z f(z)g(z),
 \qquad w_z=1/\prod_i G_i'(z_i),
\]
one has $Q_h^\perp=Q_{R-1-h}$. Indeed in one coordinate the weighted sum vanishes on degrees $<k-1$ by Lagrange interpolation; apply this to monomial products and count the complementary exponents by $\beta_i\mapsto k-1-\beta_i$.

Take $t=km+c$ with $0\le c<k$ and $3k+c\ge R$. Consider the map $J$ evaluating all jets modulo the $m$-th powers of the maximal ideals at the grid points, on polynomials of degree $\le t$. At each grid point use $Y_i=G_i(x_i)$ as local parameters, which is legitimate since their linear parts are invertible diagonal matrices. A polynomial basis of the domain is
\[
 x^\beta G^\alpha,\qquad 0\le\beta_i<k,\quad |\beta|+k|\alpha|\le t:
\]
its leading monomials are distinct and exhaust the ordinary monomial basis. Terms with $|\alpha|\ge m$ map to zero, and those with $|\alpha|<m$ are independent after jet evaluation: at minimal $|\alpha|$ the coefficient of each $Y^\alpha$ is a linear combination of independent grid monomials. This argument does not assume that a polynomial has constant Taylor coefficients in $Y$ beyond its leading layer. It gives exactly
\[
 \ker J=\{P(x,G(x)): P\in\mathbb K[x]_{\le c}\otimes\mathbb K[Y]_m\}.
\]
Here $\mathbb K[Y]_j$ means homogeneous degree $j$. The top jet layer maps to a **subspace** of the old cokernel isomorphic to
\[
 (D/Q_{k+c})\otimes\mathbb K[Y]_{m-1}.
\]
Indeed a vector supported only in the highest layer belongs to the image precisely when each coefficient belongs to $Q_{k+c}$; the same minimal-layer independence prevents any cancellation from lower layers. If $2k+c\ge R$ all lower layers can be eliminated successively and this is the entire cokernel. Otherwise the further quotient by this subspace is $(D/Q_{2k+c})\otimes\mathbb K[Y]_{m-2}$ by the same argument, since $3k+c\ge R$ makes all still lower layers full. Interpret a negative-degree space as zero. This includes $m=1$, when there are no lower layers.

## 2. Moving the centers

Move each $z$ to $z+\epsilon v_z$ arbitrarily. Identify the jet at the moving point with that at $z$ by translation, keeping the original $Y$ coordinates in this fixed jet space. Define $a_i(z)=G_i'(z_i)(v_z)_i$; the four functions $a_i\in D$ are independently arbitrary. On the old kernel write a pure tensor as $p(x)B(G(x))$, $B\in\mathbb K[Y]_m$. Its derivative lives only in jet order $m-1$: terms differentiating $p$ have order at least $m$, and derivatives of $G_i$ multiply terms of order $m-1$ so only their constant values matter. The induced kernel-to-cokernel map is
\[
 p\otimes B\longmapsto\sum_i [a_i\cdot p|_Z]\otimes\partial_{Y_i}B. \tag{1}
\]
After pairing, the coefficient $[a_i p]$ is the functional $q\mapsto\sum_z w_z a_i(z)p(z)q(z)$ on $Q_{R-1-k-c}$. If (1) is injective then so is the general jet map, even when the top layer is not the whole cokernel. If (1) is onto and the top layer is the whole cokernel, then the general jet map is onto. To see this, pivot on an invertible old-rank minor; the lower right Schur complement begins with $\epsilon$ times (1), so every full-rank minor of (1) gives that many additional pivots at general $\epsilon$. The resulting rank condition is open in the centers.

For injectivity it suffices that $p\mapsto[a_i p]$ be injective separately for each $i$ with the four images in direct sum: then every partial derivative in $Y$ vanishes, impossible on a nonzero homogeneous polynomial of positive degree in characteristic zero. For surjectivity, it suffices to use only $a_1$ with coefficient map onto, since $\partial_{Y_1}$ is onto from degree $m$ to $m-1$.

## 3. Four instantiations and the series

- $k=2,\ c=0$: the test pairs against $Q_1$. Choose $a_i$ supported at the single point $e_i$, with $w_{e_i}a_i(e_i)=1$. Constants map independently to the four coordinate evaluations on $Q_1$, so (1) is injective.
- $k=2,\ c=1$: the test pairs against $Q_0$. Taking $a_1$ supported at zero and nonzero there makes the coefficient map onto.
- $k=3,\ c=1$: the test pairs against $Q_3$. For each $i$ take $a_i=1/w_z$ on the five points
\[
 A_i=\{e_i,2e_i\}\cup\{2e_i+e_j:j\ne i\}
\]
and zero elsewhere. The four sets are disjoint. Each is an affine basis, so the coefficient map from affine polynomials is onto the span of its five evaluations. All twenty evaluations are independent on $Q_3$: they belong to the lower set $0\le z_i<3,\ \sum_i z_i\le3$ on which degree-$3$ polynomials interpolate, by the triangular matrix of $\prod_i\binom{x_i}{\beta_i}$ indexed by this set in increasing total degree. Thus (1) is injective.
- $k=3,\ c=2$: the test pairs against $Q_2$. Use only $a_1=1/w_z$ on the fifteen points $\sum z_i\le2$, zero elsewhere. Degree-$2$ evaluation there is an isomorphism by the same triangular argument, so the pairing of coefficient space with $Q_2$ is perfect and (1) is onto.

Both surjectivity cases satisfy $2k+c\ge R$. For $k=3,c=1$ one has $2k+c=7<8$, so the injectivity conclusion uses the top-layer embedding, not equality with the whole cokernel. In the four cases the dimensions of coefficient space and of the highest-layer quotient are respectively $(1,5),(5,1),(5,31),(15,15)$. Since $\dim\mathbb K[Y]_m=\binom{m+3}3$ and $\dim\mathbb K[Y]_{m-1}=\binom{m+2}3$, the original domain minus target dimension is the first listed coefficient times $\binom{m+3}3$ minus the second times $\binom{m+2}3$, with an additional subtraction of $\binom{m+1}3$ only in the $k=3,c=1$ case because $D/Q_7$ then has dimension one. The ratio $(m+3)/m$ is at most $4$ and above $1$, proving the strict sign changes stated in the theorem for all $m\ge1$. Ordinary multiplication by the homogenizing coordinate descends injectivity and propagates surjectivity of jets, so these two adjacent degrees suffice for each multiplicity.

In degree $t\ge d$, the multiplication image $\sum_i L_i^d S_{t-d}$ has annihilator consisting of forms with multiplicity $m=t-d+1$ at all dual points: after putting one $L_i$ along a coordinate, the orthogonal monomials are exactly those with sum of transverse exponents at least $m$. Thus the Hilbert function equals $\max(0,\binom{t+4}4-k^4\binom{t-d+4}4)$ in these degrees. For $d\ge2$ it vanishes by $t=2d-2$ (then $m=d-1$), strictly before $2d$, and the binomial ratio decreases with $t$ for $t\ge d$. The predicted truncation of $(1-z^d)^{k^4}/(1-z)^5$ therefore agrees everywhere. For $d=1$ the forms span all linears. These arguments treat each multiplicity or generating degree on its own nonempty open set; one need intersect only finitely many such opens for each fixed Hilbert series. Arbitrary general forms inherit the same maximal ranks by openness.

## 4. Prior scope

[Évain, Theorem 3](https://arxiv.org/pdf/math/0407144#page=2), reproved in [Paul, Theorem 5.3](https://arxiv.org/pdf/1205.1773#page=23), already gives emptiness for $k^4$ general points through degree $km$ here. In fact the **entire 16-point statement follows from Évain's proof**. In the base case $(s,d)=(2,4)$ of [pp.10–11](https://arxiv.org/pdf/math/0407144#page=10), after the first compression $\Delta_1=(1,-1,-1,-1)$, every surviving exponent has degree at most $2m+1$: all four-odd-coordinate exponents of degree $2m+2$ move down to $2m$. Propositions 10 and 13 place the corresponding monomial scheme in the closure of the general fat-point locus. Its standard monomials all have degree $\le2m+1$, so jet evaluation at $2m+1$ is onto by semicontinuity. The grid proof above is an alternative short argument for that case.

The cited theorem statements do not include either adjacent test $3m+1,3m+2$ for $81$. Moreover the explicit dimension induction in [Évain p.12](https://arxiv.org/pdf/math/0407144#page=12) cannot directly certify the $3m+1$ injection by staircase containment. Before the final compression, the first-coordinate-zero slice contains only $27\binom{m+2}3$ elements, fewer than $\binom{3m+4}3$ required to contain all its exponents through degree $3m+1$. The last compression $(1,-1,-1,0)$ moves exponents only toward increasing first coordinate and cannot repair this shortfall. Nor does that staircase directly give surjectivity at $3m+2$. In the first-coordinate slice $3m-1$ the other three coordinates initially form $\{0,1,2\}^3$. The first shift sends $(2,2,1)$ to $(3,0,1)$, and leaves $(0,0,2)$ at the end of the line also containing $(3,0,1)$ for the second shift. The second shift therefore retains both. The third shift cannot advance $(3,0,1)$, and the final shift cannot advance it either, since a decreased coordinate is already zero. The resulting standard monomial has degree $3m+3$. These observations distinguish the explicit earlier staircase from this argument; priority remains provisional.