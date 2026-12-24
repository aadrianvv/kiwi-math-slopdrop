# One dimension more rigidity for spheres with no large missing faces

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r419.md). This is not peer review or formal verification.


**Theorem.** Let $d\ge5$, and let $\Delta$ be a simplicial $(d-1)$-dimensional $\mathbb F_2$-homology sphere. Assume every missing face has at most three vertices. Then its graph is generically infinitesimally rigid in $\mathbb R^{d+1}$. In particular
$$
 f_1\ \ge\ (d+1)f_0-\binom{d+2}{2},
 \qquad\text{equivalently}\qquad g_2\ge g_1.
$$
Here the homology-sphere condition includes the conditions on links. A missing face is an inclusion-minimal nonface. This includes ordinary triangulations of spheres, and the hypothesis holds in particular for every flag sphere.

This proves [Chudnovsky–Nevo, Conjecture 3.1, p. 9](https://arxiv.org/pdf/2110.14394#page=9) on $(d+1)$-rigidity of flag spheres. The numerical conclusion at $d=5$ is the $S(2,4)$ case of Nevo's conjecture, in exactly the convention of [Novik–Zheng, pp. 1–2, 10](https://arxiv.org/pdf/2604.16905#page=2). Their Theorem 4.7 proves the lower bound with slope $2/5$ in $f_0$, through the point $(8,2)$ for $(f_0,g_2)$; here the slope becomes one. We do not assert the general higher $g$-number conjectures.

The cone-and-gluing reduction to dimension four is as in Chudnovsky–Nevo. The main step is an algebraic two-form injectivity statement. It uses the characteristic-zero anisotropy theorem of Karu–Xiao. To handle a potentially nonsurjective multiplication map we compress an operator to the sum of two moving subspaces and differentiate its spectral projectors in **both** linear forms.

## 1. Algebraic statement and prolongation

Let $A$ be a standard graded commutative Artinian Gorenstein algebra of socle degree $5$ over a field $k$ of characteristic zero. Write $T=A_1$, $R=A_2$, and $\deg:A_5\longrightarrow k$ for a socle identification. Assume:

* the ideal of $A$ in $\operatorname{Sym}(T)$ is generated in degrees at most three;
* for a generic linear form $\ell$, the form $a\mapsto\deg(\ell a^2)$ on $R$ is anisotropic over the field with the indeterminate coefficients of $\ell$ adjoined.

Take two generic linear forms $\ell,z$ with jointly independent indeterminate coordinates in a fixed basis of $T$. Extend scalars throughout to the resulting rational function field $K$. Anisotropy persists on adjoining the extra indeterminates: a nonzero polynomial vector representing zero would give one over the smaller infinite field by specialization.

**Algebraic lemma.** Under these assumptions
$$
 \{y\in T: zy\in \ell T\} = K\ell.                         \tag{1}
$$

We first record the following consequences of the degree bound on generators, valid over field extensions.

1. If $f:T\to R$ is linear with $x f(t)=t f(x)$ for all $x,t\in T$, then $f(t)=t u$ for some fixed $u\in T$.
2. If $b:T\to T$ is linear with $x b(t)=t b(x)$ for all $x,t\in T$, then $b$ is scalar.

For the first assertion the four-linear function $\deg(f(t)x_1x_2x_3)$ is symmetric in all slots. It factors through $A_4$: each generating relation can be put in the three slots outside $f$. By perfect pairing it therefore equals $\deg(u t x_1x_2x_3)$ for some $u$, and the pairing of $A_2,A_3$ gives the result. For the second assertion use the five-linear function $\deg(b(t)x_1x_2x_3x_4)$ in exactly the same way, now obtaining a functional on $A_5$.

## 2. A moving invariant subspace

Use the nondegenerate symmetric pairing
$$
 (a,b)_\ell=\deg(\ell a b)\quad(a,b\in R).
$$
Multiplication $\ell:R\to A_3$ is an isomorphism by perfect pairing. Also $\ell:T\to R$ is injective: if $\ell x=0$ then $\ell(x t)=0$ for all $t$, so $xT=0$ and $x=0$. Write $M_x:R\to R$ for multiplication by $x$ followed by the inverse of $\ell:R\to A_3$. This operator is self-adjoint since $(M_x a,b)_\ell=\deg(x a b)$. In particular
$$
 M_x(\ell t)=xt,\qquad M_x(st)=M_s(xt) \quad(x,s,t\in T).
$$

Fix any $y$ in the left-hand side of (1), with coefficients in $K$, and choose $w$ with $zy=\ell w$. Put
$$
 J=\ell T+zT\ \subset R.
$$
Differentiate $zy=\ell w$ with respect to $z$ in an arbitrary constant direction $t$. This gives $t y\in J$. Differentiating in $\ell$ similarly gives $t w\in J$. Thus $M_y$ preserves $J$, since
$$
 M_y(\ell t)=y t,\qquad M_y(z t)=w t.
$$
Anisotropy over $K$ ensures that $J$ is nondegenerate, so $R=J\perp J^\perp$ and $M_y$ preserves both summands.

For $x,t\in T$ write $C(x,t)=[M_x,M_t]$. It is skew-adjoint and kills $\ell T$ since $M_x(tu)=M_t(xu)$. The Jacobi identity applied to $\ell z$ gives
$$
 C(x,y)(tz)+C(y,t)(xz)+C(t,x)(yz)=0;
$$
indeed the terms with the commutator applied first vanish. The last displayed term vanishes as well since $yz\in\ell T$. Consequently
$$
 (C(x,y)(tz),uz)_\ell
$$
is symmetric in $x,t$ and skew in $t,u$. Such a trilinear form is zero (the two braid words for the transposition of $x,u$ give opposite signs). Together with $C(x,y)(\ell T)=0$, this proves
$$
 (C(x,y)J,J)_\ell=0\qquad\text{for every }x\in T.              \tag{2}
$$
No assertion that $J=R$ is needed.

The restriction $M_y|_J$ is semisimple. In fact, if its minimal polynomial over $K$ had repeated factors, the product of its distinct monic irreducible factors evaluated on the restriction would be a nonzero nilpotent self-adjoint operator. A suitable power would be nonzero with square zero, giving an isotropic vector in its image. This contradicts anisotropy. Characteristic zero gives separability.

Pass to a finite splitting field $K'$ for this polynomial. Nondegeneracy of $J$ and of $R$ persists; no anisotropy over $K'$ is required. Decompose $J$ orthogonally into eigenspaces $J_i$ of $M_y|_J$ for its **distinct** eigenvalues $\lambda_i$. By (2),
$$
 (M_x J_i,J_j)_\ell=0\qquad(i\ne j,\ x\in T),                \tag{3}
$$
as multiplying the pairing by $\lambda_i-\lambda_j$ gives the corresponding commutator pairing. Each $J_i$ is nondegenerate. Let $P$ denote the orthogonal projector onto any one of these spaces, extended by zero on $J^\perp$. It commutes with $M_y$ on all of $R$.

## 3. Differentiating the projector

Work in fixed bases of the original algebra. The coordinate derivations in $\ell$ and $z$ extend uniquely to $K'$ since this is a finite separable extension. They still commute, since their commutators are derivations vanishing on $K$. All projector and operator identities below are identities over this function field. In particular $y,w$, the subspace $J$ and the eigenspaces are allowed to vary; we do **not** differentiate with a fixed eigenspace decomposition.

For any one such derivative $D$ we claim
$$
 ((DP)J,J)_\ell=0.                                        \tag{4}
$$
By differentiating $\ell M_y a=y a$ for constant $a$ one gets
$$
 DM_y=M_{Dy}-M_{D\ell}M_y .
$$
Hence $DM_y$ has zero pairing between distinct $J_i,J_j$ by (3). Differentiate the operator identity $M_yP=PM_y$ before pairing with vectors. Its $(J_i,J_j)$ pairing for $i\ne j$ now gives zero for the pairing of $DP$ between these spaces, since the factor multiplying it is a nonzero eigenvalue difference. Within one eigenspace use $P(DP)P=0$ and $(1-P)(DP)(1-P)=0$, obtained by differentiating $P^2=P$. This proves (4), including when an eigenvalue also occurs on $J^\perp$.

For constant $x,t\in T$ put
$$
 q(x,t)=(P(\ell x),\ell t)_\ell .
$$
Every $z$-derivative of this scalar is zero by (4). On the other hand, with $\partial_{\ell,u}$ denoting the $\ell$-derivative in a constant direction $u\in T$, we have
$$
 \begin{aligned}
 \partial_{\ell,u}q(x,t)
   &= \deg\big(u\,P(\ell x)\,\ell t\big)
       +(P(ux),\ell t)_\ell +(P(\ell x),ut)_\ell\\
   &=3(P(\ell x),ut)_\ell .                                \tag{5}
 \end{aligned}
$$
The term involving $\partial_{\ell,u}P$ drops out by (4). The first and third terms agree directly. For the middle term, $ux=M_u(\ell x)$ and
$$
 (P M_u a,b)_\ell=(M_u P a,b)_\ell\qquad(a,b\in J)
$$
by (3), which suffices by self-adjointness of $M_u$.

Taking a $z$-derivative in (5) gives zero on the left by commutation of derivatives. Since the products $ut$ span $R$ and the pairing is nondegenerate and independent of $z$, we conclude
$$
 D_z\big(P(\ell x)\big)=0                                 \tag{6}
$$
for every coordinate derivative in $z$. This conclusion concerns the vectors themselves, not just their pairings with $\ell T$.

Write $f(x)=P(\ell x)$. By (3), the vector
$$
 b=M_x f(t)-M_t f(x)
$$
is orthogonal to $J$: in pairing against $J$ one can move $P$ past $M_x,M_t$, and $M_x(\ell t)=M_t(\ell x)$. In particular $(b,zu)_\ell=0$ for every constant $u$. By (6), $b$ is killed by the $z$-derivatives, so differentiation in the constant $z$-direction $a$ gives $(b,au)_\ell=0$. The products span, hence $b=0$.

Thus $x f(t)=t f(x)$, so §1 gives $f(t)=t u_0$ for some $u_0\in T$. Taking $t=\ell$ gives $P(\ell^2)=\ell u_0$. We now show that $u_0$ is a multiple of $\ell$.

Indeed all $z$-derivatives also kill $u_0$ by (6) and injectivity of multiplication by $\ell$ on $T$. For a constant $a\in T$, differentiate $f(x)=x u_0$ in the $\ell$-direction $a$. By (4) and the same commutation in pairings as in (5),
$$
 x\,\partial_{\ell,a}u_0
   =(\partial_{\ell,a}P)(\ell x)+P(ax)
   \ \equiv\ M_a P(\ell x)=M_a(xu_0) \pmod{J^\perp}.
$$
Both extreme terms are killed by all $z$-derivatives. As before, pairing their difference with $zt$ and differentiating in $z$ makes this an actual equality. Multiply by $\ell$ to obtain
$$
 x\big(\ell\,\partial_{\ell,a}u_0-a u_0\big)=0\qquad(x\in T).
$$
Perfect pairing and generation in degree one imply $\ell\,\partial_{\ell,a}u_0=a u_0$. Extend $a\mapsto\partial_{\ell,a}u_0$ from a constant basis as a $K'$-linear map $b:T\to T$. Then $\ell(xb(a)-a b(x))=0$, so $xb(a)=a b(x)$ by injectivity on $R$. The second assertion of §1 makes $b$ scalar; thus $u_0$ is a scalar multiple of $\ell$.

We have proved that $P$ acts on $\ell T$ as a scalar, necessarily zero or one. If zero, then $P$ kills $zT=M_z(\ell T)$ too by (3) and nondegeneracy of $J$; this is impossible for a nonzero eigenspace of the restriction. Hence every eigenspace projector acts as identity on $\ell T$, so there can only be one. Therefore $M_y|_J$ is scalar. Evaluating on $\ell^2$ gives $y\ell\in K'\ell^2$, so $y\in K\ell$. This proves (1).

## 4. The face ring and the rigidity matrix

Take $d=5$, and let $n=f_0$. Work in the Stanley–Reisner ring of $\Delta$ over the rational function field $k$ over $\mathbb Q$ in the coefficients of five independent generic linear forms $\theta_1,\ldots,\theta_5$. Take $A$ to be its quotient by those forms. An $\mathbb F_2$-homology sphere is also a rational homology sphere, so the standard face-ring theorem gives a regular sequence and an Artinian Gorenstein reduction of socle degree five (see also [Novik–Zheng, §2](https://arxiv.org/pdf/2604.16905#page=4)). Eliminating the five linear forms leaves defining relations of degrees at most three, since the original ideal is generated by the squarefree monomials of the missing faces.

The required anisotropy is [Karu–Xiao, Theorems 1.2–1.3, pp. 2–3](https://arxiv.org/pdf/2204.07758#page=3), in degree two, with $n$ **in their dimension notation** equal to $5$. Their form uses the sum of the variables. This suffices for a generic $\ell$: for $\ell=\sum c_i X_i$ with independent indeterminates $c_i$, rescale the variables to $c_i X_i$. The monomial ideal is unchanged; the new parameter coefficients together with the $c_i$ are still algebraically independent and generate the same field. The sum-of-variables case, extended by the $c_i$, applies. A change in socle identification only rescales the form. Equivalently one can use generic coordinates of $\ell$ in $T$ since these extend to coordinates in the unreduced degree-one space. The same scalar-extension convention permits a second generic form $z$.

It follows that all linear syzygies on the **seven** generic linear forms
$$
 \theta_1,\ldots,\theta_5,\ell,z
$$
in the original face ring are Koszul, that is, given by skew matrices of constants over the coefficient field applied to the column of forms. Indeed, reducing a syzygy modulo the first five gives a relation $z y=\ell w$ in the notation of (1). Thus $y$ is a multiple of $\ell$, and $w$ is the same multiple of $z$. Subtract this Koszul relation, then use Koszul relations with the first five to remove the last two coefficients, which now lie in their linear span. The remaining syzygies are Koszul by regularity of the first five forms.

For clarity this is generic rigidity in dimension six, not just an edge count. Scale the variables so that the first form is $\sum X_v$ and the others have columns $p_v\in\mathbb R^6$ at the vertices, with generic coordinates. This is the same generic change of variables as above; alternatively one can read the following matrix ranks over the corresponding function field. In a syzygy let the coefficients at $X_v$ of the last six multipliers form a vector $u_v$. Vanishing at $X_v^2$ forces the coefficient in the first multiplier to be $-p_v\cdot u_v$. Vanishing at $X_v X_w$ for every edge says exactly
$$
 (p_v-p_w)\cdot(u_v-u_w)=0.
$$
There are no further degree-two equations. The skew matrices on the seven forms give exactly $u_v=b+S p_v$ with $S$ skew-symmetric, the trivial infinitesimal motions. Thus the graph is generically $6$-rigid.

## 5. Higher dimensions and the numerical conclusion

Link formation preserves the size bound on missing faces: if $F$ is missing in a link, a minimal nonface in its union with the linking face must contain all of $F$. Induct on $d$. For $d>5$ the vertex links have graphs generically rigid in dimension $d$, hence their cones, the vertex stars, are generically rigid in dimension $d+1$. For the cone step place the apex at zero and the other points at $(p_i,1)$ for a rigid placement in dimension $d$. After fixing the apex by a translation the first $d$ components of the motions are trivial motions of that placement, and the apex edges determine the last component. These motions are restrictions of rotations in dimension $d+1$, proving rigidity at this placement and therefore generically.

Stars of adjacent vertices overlap on the two endpoints and the vertices of the edge link. That link has dimension $d-3$, so it has at least $d-1$ vertices. Hence the two trivial motions agree on $d+1$ affinely independent points in a generic placement in dimension $d+1$, and are equal: a skew matrix vanishing on a codimension-one subspace is zero. Connectivity now proves the assertion in every dimension claimed.

There are at least $d+2$ vertices, since the only $(d-1)$-sphere on $d+1$ vertices is a simplex boundary, excluded here. Counting the independent infinitesimal constraints gives $f_1\ge(d+1)f_0-\binom{d+2}{2}$ as asserted. For $d=5$ this is $f_1\ge6f_0-21$, or $g_2\ge f_0-6$. Equality is attained, for example, by the join of two triangle boundaries and a two-point sphere.
