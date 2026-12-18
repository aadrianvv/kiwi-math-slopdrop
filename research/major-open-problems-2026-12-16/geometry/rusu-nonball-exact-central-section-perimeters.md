# Nonball bodies with exactly the ball's central-hyperplane perimeters

Research draft, 18 December 2026. This concerns the nonsymmetric ball-comparator question, not global uniqueness for two origin-symmetric bodies.

[Anamaria Rusu, *Determining Starlike Bodies By Their Curvature Integrals*, PhD thesis, 2008, Problem 8, p. 5](https://people.math.sc.edu/howard/Theses/rusu.pdf#page=13) asks whether a convex body other than the Euclidean ball in $\mathbb R^3$ can have boundary-intersection length $2\pi$ in every plane through the origin. The answer is yes. [Ryabogin–Yaskin, Theorem 2.4](https://www.math.kent.edu/~ryabogin/RYversion4.pdf#page=4) instead constructs pairs of noncongruent bodies with matching section invariants, by keeping each unordered pair of antipodal radii fixed; their mechanism cannot take one member to be a ball centered at the section origin. The examples below have the exact ball data and can have centroid at the section origin without being centrally symmetric.

**Theorem.** For each $d\ge3$ there are positively curved $C^\infty$ convex nonballs $K\subset\mathbb R^d$, arbitrarily close to the unit ball in $C^\infty$ radial topology, for which
\[
 \mathcal H^{d-2}(\partial K\cap S)=|\mathbb S^{d-2}|
                          \qquad(S\in\operatorname{Gr}(d,d-1)).            \tag{1}
\]
In fact every sufficiently small smooth odd function on $\mathbb S^{d-1}$ is exactly the odd part of the radial function of a smooth convex body with these data. The examples can be chosen with centroid zero.

## 1. The preconditioned data and its derivative

Let $E,O$ be the even and odd subspaces of $C^\infty(\mathbb S^{d-1})$ and write $r=1+e+o$ for $e\in E$, $o\in O$. Put $m=d-2$, $s=m/2$. For a central hyperplane $S$, let $V=S\cap\mathbb S^{d-1}$ with normalized angular measure. The normalized section perimeter and its first derivative are
\[
 \mathcal P(r)(S)=\int_V r^{m-1}(r^2+|\nabla_V r|^2)^{1/2},\qquad
 D\mathcal P(r)f(S)=T_rf(S)=\int_Vw_r(S,x)f(x).
\]
These are obtained by the radial area element and integration by parts on $V$. In detail, with $a=\nabla_Vr$, $B=\nabla_V^2r$, $D=(r^2+|a|^2)^{1/2}$, the weight is
\[
  w_r=r^{m-1}\left[\frac{mr-\operatorname{tr}B}{D}
                     +\frac{r|a|^2+B[a,a]}{D^3}\right],\qquad w_1=m.      \tag{2}
\]
All of these formulas hold without origin symmetry.

Identify the Grassmannian of hyperplanes with the projective sphere via normals. Then the unweighted Funk transform $Ff(S)=\int_V f$, restricted to even functions, is an isomorphism $H^b_{\rm even}\to H^{b+s}$ for every real $b$. Indeed the eigenvalue for the normal variable on degree $\ell$ is $C_\ell^{(d-2)/2}(0)/C_\ell^{(d-2)/2}(1)$. On even $\ell=2j$ these are nonzero of absolute size comparable to $(1+j)^{-s}$ by the explicit Gegenbauer coefficients; odd harmonics vanish. Let $F^{-1}$ denote the inverse into the even subspace.

Consider the map
\[
        \Phi(e,o)=\big(F^{-1}[\mathcal P(1+e+o)-1],\,o\big): E\times O\longrightarrow E\times O.
\]
It is smooth tame on a neighborhood of zero in the usual smooth-function graded spaces. In fact the forward integral is pullback of the first jet to a fixed compact incidence manifold, composition with a smooth finite-dimensional function where $r>0$, and integration on the fibers of a fixed smooth sphere bundle. Pullback and fiber integration are continuous linear tame maps by local charts and fixed fiber measure; finite-jet composition is smooth tame by the ordinary product and composition estimates. Finally $F^{-1}$ has a fixed Sobolev loss $s$. The even and odd spaces are tame direct summands (the parity projections commute with spherical harmonic smoothing). The derivative of $\Phi$ is block triangular:
\[
            D\Phi(e,o)(f,h)=(A_r f+B_r h,h),\qquad
 A_r=F^{-1}T_r|_E,\quad B_r=F^{-1}T_r|_O.                                  \tag{3}
\]
It remains to prove a tame inverse for $A_r$, not just invertibility of $A_1$.

## 2. Uniform low norm and tame inverse

We first give the estimate that avoids hiding a loss of radial derivatives. On the incidence relation write $M_S$ for the plane projection matrix, $P_x=I-xx^\top$, and $H=\nabla^2r(x)$ extended by zero radially. Then $a=P_x M_S\nabla r$, $\operatorname{tr}B=\operatorname{tr}(M_SH)$ and $B[a,a]=a^\top H a$ in (2). This gives a weight $W_r(M,x)$ for arbitrary real $M$ by using $a=P_x M\nabla r$, $\operatorname{tr}(MH)$ and $a^\top H a$; it is smooth in $M$ because $D\ge r>0$. Use a fixed smooth cutoff in a matrix box equal to one on the projection matrices and take the Fourier series there. The following weight estimate results: for a general smooth weight $W$ on a fixed box containing the projection matrices, if $T_W f(S)=\int_V W(M_S,x)f(x)$, then
\[
 \|F^{-1}T_W\|_{L^2\to L^2}
                   \le C\max_{|\alpha|\le q_0}\|\partial_M^\alpha W\|_\infty           \tag{4}
\]
for some fixed integer $q_0$ depending on $d$. To verify it, the weight series is $\sum_\nu a_\nu(x)b_\nu(S)$ with $b_\nu(S)=\exp(\mathrm{i}c\,\nu:M_S)$; integration by parts in the matrix variable bounds $\|a_\nu\|_\infty$ by the right side of (4) times $C(1+|\nu|)^{-q_0}$. The summands are $F^{-1}[b_\nu F(a_\nu f)]$. The unweighted $F:L^2\to H^s$ bound holds on all functions, and the multiplier norms of $b_\nu$ on $H^s$ grow polynomially by differentiation and interpolation. The series is summable at sufficiently large fixed $q_0$. In particular (4) uses no derivatives of the weight in $x$.

By (2) and the matrix extension, $\|A_r-mI\|_{L^2_{\rm even}\to L^2_{\rm even}}\le C\|r-1\|_{C^2}$ on a fixed positive neighborhood. Thus $A_r$ has an $L^2_{\rm even}$ inverse of uniformly bounded norm on a sufficiently small $C^2$ neighborhood of $1$.

To bootstrap it, take the infinitesimal rotation generators $X$ acting on sphere functions. They commute with parity and the unweighted transform intertwines the group action. For a general weight $W$, conjugating $F^{-1}T_W$ by a rotation is exactly the transform with the weight transported by $(M,x)\mapsto (Q^{-1}M Q,Q^{-1}x)$. It follows by differentiation that an $\ell$-fold commutator with rotation generators is an operator of the same form with weight obtained by $\ell$ derivatives along the simultaneous rotation action. Its $L^2$ norm is controlled by (4), requiring at most $\ell$ derivatives of the weight in $x$ and arbitrarily many, but finitely many depending on $\ell$, in $M$. For the weight $W_r$ each such expression uses at most $\ell+2$ derivatives of $r$, and by the product/chain rule and interpolation,
\[
           \|\operatorname{ad}_{X_1}\cdots\operatorname{ad}_{X_\ell} A_r\|_{2\to2}
                   \le C_\ell(1+\|r\|_{C^{\ell+2}}).                      \tag{5}
\]
Indeed all coefficients on the bounded second-jet range are bounded; in a product of differentiated radial jets the sum of the derivative orders beyond the respective base jets is at most $\ell$. Interpolating each such factor between the fixed $C^2$ bound and $C^{\ell+2}$ bounds the product by a constant times $1+\|r\|_{C^{\ell+2}}$. Extra matrix derivatives do not cost radial derivatives. The rotating weight may be extended to a slightly larger matrix box when applying (4), which leaves a fixed cutoff neighborhood of the compact space of projection matrices.

For $g\in H^1_{\rm even}$, write $f=A_r^{-1}g$ for the $L^2$ solution and $U_h$ for a one-parameter rotation. Covariance gives
\[
 A_r(U_hf-f)=U_hg-g-(A_{U_hr}-A_r)U_h f.
\]
Divide by $h$; the terms on the right are bounded in $L^2$ by $g\in H^1$, smoothness of $r$, and (4). Uniform invertibility proves that $Xf\in L^2$ weakly, for every generator $X$. Thus $f\in H^1$. Higher regularity follows inductively: apply each rotation word of length $q$ to $A_rf=g$ and move the derivatives past $A_r$. On the right, besides the length-$q$ derivative of $g$, appear commutator operators applied to derivatives of $f$ of length less than $q$. Every one of these commutators is bounded $H^1\to H^1$ for fixed smooth $r$, by its own $L^2$ bound and the bound of its next commutator. Thus for $g\in H^{q+1}$ and $f\in H^q$, the differentiated equation has $H^1$ right side and the first bootstrap applies to each length-$q$ derivative of $f$. Rotation generators span each tangent space, so these Sobolev criteria are equivalent to the ordinary ones.

For $q\ge1$ the same commutator identity, now as an estimate at order $q$, gives
\[
 \|f\|_{H^q}\le C_q\left(\|g\|_{H^q}
       +\sum_{\ell=1}^q(1+\|r\|_{C^{\ell+2}})\|f\|_{H^{q-\ell}}\right).
\]
Interpolate $C^{\ell+2}$ between $C^2$ and $C^{q+2}$ and $H^{q-\ell}$ between $L^2$ and $H^q$. Each summand is bounded by a constant times
\[
       (1+\|r\|_{C^{q+2}})^{\ell/q}
           \|f\|_{H^q}^{1-\ell/q}\|f\|_2^{\ell/q}.
\]
Young's inequality absorbs the $H^q$ factor, and the $L^2$ inverse bound controls the other factor. We obtain
\[
       \|A_r^{-1}g\|_{H^q}\le C_q\big(\|g\|_{H^q}
                               +(1+\|r\|_{C^{q+2}})\|g\|_2\big).          \tag{6}
\]
This is locally tame jointly in $(r,g)$ by Sobolev embedding with a fixed derivative shift (and local boundedness of $\|g\|_2$). The inverse family is continuous in the smooth spaces: apply (6) to the identity
\[
 A_r^{-1}g-A_{\tilde r}^{-1}\tilde g
 =A_r^{-1}\big(g-\tilde g+(A_{\tilde r}-A_r)A_{\tilde r}^{-1}\tilde g\big)
\]
and use smooth-tame continuity of the operator family from (3). Since the original family is smooth tame, [Hamilton, *The inverse function theorem of Nash and Moser* (1982), Part II, Theorem 3.1.1](https://doi.org/10.1090/S0273-0979-1982-15004-2) upgrades this continuous tame family of inverses to smooth tame. Equation (3) now has the smooth tame inverse $(u,v)\mapsto(A_r^{-1}(u-B_rv),v)$ throughout a neighborhood of zero.

## 3. Prescribing the odd part and obtaining convex examples

The Nash–Moser inverse theorem (Hamilton, Part III, Theorem 1.1.1) applies to $\Phi$ by the above inverse family. For each sufficiently small smooth odd $o$, the target $(0,o)$ has a preimage $(e(o),o)$ near zero. The resulting radial function satisfies $\mathcal P(r)\equiv1$, giving (1), and its odd part is exactly $o$. Positivity and everywhere positive curvature hold for all sufficiently small $C^2$ perturbations of the ball. Equivalently, the degree-one gauge $p(x)=|x|/r(x/|x|)$ then has positive Hessian on a complement to the radial direction and zero radial Hessian; it is convex along all lines, including those through zero by positivity, so the corresponding star body really is convex.

For a centroid-zero subfamily choose $o(x)=\varepsilon x_1x_2x_3$. This is invariant under the finite group of coordinate sign changes whose signs on the first three coordinates have product $+1$ and are arbitrary on the other coordinates. This group has no nonzero fixed vector. The data are rotation and reflection equivariant, so the local inverse preserves these finite symmetries: for small $\varepsilon$ all group images of the solution lie in the neighborhood of uniqueness and solve the same equation. The group's invariance makes the centroid zero. For $\varepsilon\ne0$, the radial function is not even and hence the body is not centrally symmetric about zero or about any other point, since a central symmetry center would coincide with the centroid. In particular it is not a ball. As $\varepsilon\to0$, the inverse's continuity gives convergence in $C^\infty$. In dimension three, (1) is exactly length $2\pi$ in every central plane, as required in Rusu's Problem 8.
