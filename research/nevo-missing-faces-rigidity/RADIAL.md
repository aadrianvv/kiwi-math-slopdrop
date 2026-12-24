# Generic radial reconstruction of a prime simplicial four-polytope

Research draft. Proposed proof, pending external review. Companion to [generic reconstruction](STRESSES.md).

**Theorem.** Let $p_1,\ldots,p_n$ be the vertices of **any** convex simplicial four-polytope containing the origin in its interior. Suppose its boundary $\Delta$ has no missing tetrahedron and is not a simplex boundary. For generic positive numbers $c_i$ near $1$, the affine $2$-stresses of the points $p_i/c_i$ on this graph determine the resulting point configuration up to affine equivalence. More precisely, the conclusion holds outside a proper algebraic subset of the radial parameters, wherever the rescaled points remain the vertices of a polytope with this boundary. The directions themselves need not be generic.

This is a restricted case of [Kalai's conjecture as stated by Murai–Novik–Zheng, Conjecture 1.1](https://arxiv.org/pdf/2306.09816#page=2). The result with all point coordinates generic is known from [Cruickshank–Jackson–Tanigawa, Theorem 8.4](https://arxiv.org/pdf/2204.02503#page=44). Murai–Novik–Zheng prove the unrestricted natural result in dimensions at least five. We do **not** remove genericity on the lengths here. The simplex case, if admitted, is automatic by affine independence.

## 1. Fixed fan, variable last form

Use $A=\mathbb R[\Delta]/(\theta_1,\ldots,\theta_4)$, where the four parameter rows have columns $p_i$, and write $T=A_1$. These are parameters since every facet has four linearly independent columns. The algebra is Artinian Gorenstein of socle degree four. Every missing face has size at most three: a missing face of size five would give a simplex boundary of full dimension, which must be the whole sphere by ridge connectivity. Thus the ideal defining $A$ in $\operatorname{Sym}T$ is generated in degrees at most three.

For a generic linear form $\ell=\sum c_i X_i$, with the $c_i$ independent variables, set $K=\mathbb R(c_i)$ and extend scalars to $K$. Fix a socle identification. The form
$$
 H(a,b)=\deg(\ell^2 a b),\quad a,b\in T
$$
is nondegenerate, and any totally isotropic subspace over $K$ has dimension at most one. Indeed at $c_i=1$ the form is Lorentzian up to overall sign by the Hodge–Riemann relations on the simplicial normal fan of the polar polytope (McMullen–Timorin; see [Karu, §2.1](https://arxiv.org/pdf/math/0112087#page=8)). The fan's piecewise polynomial algebra is the face ring, with the Courant functions at the rays $p_i$ as its variables, and global linear functions are the four parameter rows. The sum of the variables is the strictly convex support function of the polar, taking value $1$ at each ray generator. The same signature persists on a real neighborhood. Any rational-function basis of a totally isotropic plane could be specialized there avoiding all poles and a vanishing independence minor, a contradiction.

As in [the stress note](STRESSES.md), put
$$
 U=\{x\in T:xT\subseteq\ell T\},\qquad
 \ell^2 M_t a=\ell t a\quad (t,a\in T).
$$
For $x\in U$, $\ell M_x a=x a$, $M_x$ commutes with every $M_t$ and all $M_t$ are self-adjoint for $H$. Nondegeneracy is enough for these assertions.

## 2. Excluding distinct eigenvalues without anisotropy

For $x\in U$, $M_x$ has only one eigenvalue over a splitting field. Indeed the projector proof of [the stress note](STRESSES.md), §§2–3, works here with **generalized** eigenspaces. We give the details that avoid semisimplicity. Projectors onto generalized eigenspaces along the others are polynomials in $M_x$ by the relatively prime primary factors. They are self-adjoint and commute with every $M_t$. For a coordinate derivative $D$ in the $c_i$,
$$
 D M_x=M_{Dx}-M_{D\ell} M_x
$$
commutes with $M_x$; derivatives extend to the finite splitting field. Hence for any such projector $P$, differentiating $[P,M_x]=0$ gives $[DP,M_x]=0$. Thus $DP$ commutes with $P$ itself. Differentiating $P^2=P$ gives $DP=0$.

Now $\deg(\ell t(Pa)b)=\deg(\ell ta(Pb))$. Differentiating for constant $t,a,b$ and extending linearly makes this true with $\ell t$ replaced by any quadratic. Thus $\deg((Pa)buv)$ is symmetric in all four linear arguments: $P$ can be moved from $a$ to $b$, and the other slots provide a buffer. The functional factors through $A_4$, since every defining relation can be placed in the three unprojected slots. Perfect pairing makes $P$ scalar, proving the assertion.

## 3. Excluding a nilpotent part

Here it matters that the socle degree is four. For $x\in U$, set $z=M_x x$. Then $x^2=\ell z$. Differentiate in a constant $\ell$-direction $t$:
$$
 2xD_t x=t z+\ell D_t z .
$$
Since $xD_t x\in\ell T$, this proves $z\in U$. Also $M_z=M_x^2$, directly by multiplying by $\ell^2$ and using $\ell M_x a=x a$. Thus repeated squaring of an operator from $U$ stays in this family.

The sole eigenvalue of $M_x$ is in $K$ by taking its normalized trace. Since $M_\ell=1$, if $M_x$ is not scalar, subtracting the eigenvalue times $\ell$ and repeatedly squaring gives some $y\in U$ with $M_y\ne0$ but $M_y^2=0$. Its image is totally isotropic, hence one-dimensional by §1. Since $y a=\ell M_y a$ and multiplication by $\ell$ on $T$ is injective, $y T$ has dimension one.

This is impossible. The symmetric cubic tensor $\deg(y a b c)$ would have flattening rank one by perfect pairing, hence be a nonzero scalar multiple of $\varphi(a)\varphi(b)\varphi(c)$ for a nonzero linear functional $\varphi$. Indeed the rank-one form $\varphi(a)B(b,c)$ must be symmetric in all slots. Put $I=\{i:\varphi(X_i)\ne0\}$. Every triple of vertices from $I$, allowing repetitions, has nonzero product in $A$, so every subset of $I$ of size at most three is a face. The missing-face condition now says $I$ is a face. But $\sum_i\varphi(X_i)p_i=0$ from the parameters, contrary to linear independence on faces.

Thus $M_x$ is scalar, so $x=M_x\ell$ is a multiple of $\ell$. This proves $U=K\ell$. Finally rescale to $Y_i=c_i X_i$: the parameters have columns $p_i/c_i$ and $\ell=\sum Y_i$. As in [the stress note](STRESSES.md), §4, $U=K\ell$ says that the first derivatives of the affine $2$-stresses span all affine dependencies. This is a rank assertion on a nonempty Zariski open set, giving the claimed conclusion.
