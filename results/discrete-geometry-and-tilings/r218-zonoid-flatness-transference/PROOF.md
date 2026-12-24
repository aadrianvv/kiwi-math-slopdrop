# Sharp flatness for polar zonoids and linear transference for zonoid pairs

Proposed proof. See the [internal review and prior-work report](../../../review/reports/r218.md); no formal or external specialist verification is claimed.

Let $\Lambda\subset\mathbb R^n$ be a full lattice, $\Lambda^*$ its dual, $\lambda_i(U,\Lambda)$ the least $r$ for which $rU$ contains $i$ independent lattice vectors, and $\mu(U,\Lambda)=\max_t d_U(t,\Lambda)$ the covering radius in the gauge of $U$. Let $Z$ be an origin-symmetric full-dimensional zonoid and $K=Z^\circ$. Equivalently, $K$ is the unit ball of an $n$-dimensional real subspace of $L_1$, in linear coordinates.

**Theorem.** For all such bodies and lattices,
$$
\boxed{\quad \mu(K,\Lambda)\,\lambda_1(Z,\Lambda^*)\le n/2. \quad}
\tag{1}
$$
Equality holds exactly for the standard cross-polytope and standard lattice up to simultaneous linear transformation and independent scaling. Thus the supremum of lattice widths of hollow translates of these bodies is exactly $n$.

In the reverse orientation one also has
$$
\boxed{\quad \mu(Z,\Lambda)\,\lambda_1(K,\Lambda^*)\le n/2. \quad}
\tag{1'}
$$
Equality in (1′) likewise requires that $Z$ and $\Lambda$ are the standard cross-polytope and standard lattice up to simultaneous linear transformation and independent scaling. This is possible in the zonoid class only for $n\le2$.

In addition,
$$
\lambda_i(K,\Lambda)\,\lambda_{n-i+1}(Z,\Lambda^*)\le n
\qquad (1\le i\le n),
\tag{2}
$$
and for all $t\in\mathbb R^n$,
$$
d_K(t,\Lambda)\le 2n\sup_{0\ne v\in\Lambda^*}
\frac{d(\langle v,t\rangle,\mathbb Z)}{\|v\|_Z}.
\tag{3}
$$
No sharpness is asserted for (2) or (3). These two inequalities also hold after exchanging $K,Z$. In Lewis coordinates, specified below, one can replace the body $K$ on the left of each inequality by $B_2^n$ and the factor $n$ on the right by $\sqrt n$; in the version of (3) after the exchange it is the body $K$ in the denominator on the right that is replaced by $B_2^n$.

**Scope and background.** The three problems correspond to $\mathrm{lh},\mathrm{mh},\mathrm{kh}$ in [Banaszczyk (1995), pp. 218–219](https://link.springer.com/content/pdf/10.1007/BF02574039.pdf#page=2). His [Propositions 3.5–3.6](https://link.springer.com/content/pdf/10.1007/BF02574039.pdf#page=13) give estimates with a $\sqrt{\log n}$ loss for the endpoint $\ell_1,\ell_\infty$ pair; his [1996 paper, Theorem 1 and Corollary 1](https://link.springer.com/content/pdf/10.1007/BF02711514.pdf#page=4) gives general estimates via the $K$-convexity constant. For the mixed $\ell_2,\ell_\infty$ estimate at $i=n$, compare also [*New Transference Theorems on Lattices*, Corollary 4.4](https://eprint.iacr.org/2012/293.pdf#page=11). [Miller and Stephens-Davidowitz, Theorem 3.9](https://eprint.iacr.org/2018/188.pdf#page=10) concern the $\ell_1$ norm on **both** lattices, not this polar pair.

[Tao's Problem 13 at the 2010 AIM workshop, p. 2](https://web.archive.org/web/20260928213022/https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=2) motivates a comparison with the cube. Its display as printed indexes centers by a set difference involving the body and does not specify a scale normalization. We treat the standard scale-invariant transference formulation (1), with **all** lattice translates, or equivalently with $\lambda_1(Z,\Lambda^*)=1$. This is neither a result for general symmetric convex bodies nor an assertion about a covering from which some centers have been deleted.

[Tao's explicit 2010 lattice-coset question](https://mathoverflow.net/questions/34599/polar-body-of-a-convex-body-that-avoids-a-lattice) asks if the closed polar of an open symmetric body avoiding a lattice coset contains a nonzero point of the dual lattice scaled by $2/n$. Missing a coset means the covering radius is at least one, so (1) and (1′) answer that question when either the body or its polar is a zonoid. The planar case was already noted by Tracy Hall in the same discussion; the new scope here is all-dimensional on the stated classes. See also [Kuperberg's Fourier discussion for balls](https://mathoverflow.net/questions/34599/polar-body-of-a-convex-body-that-avoids-a-lattice/34675). The constant in (1′) is not asserted optimal for a fixed dimension above two.

## 1. Lewis coordinates

Write
$$
h_Z(x)=\int_{S^{n-1}} |\langle x,u\rangle|\,d\sigma(u)
$$
for a finite positive measure with spanning support. This representation follows by taking the obvious discrete measures for zonotopes and then a weak limit: their masses are bounded by integrating the support functions on the sphere. It is also exactly the norm representation for a real subspace of $L_1$, by taking the coordinate functions, pushing their vector of values to its direction with mass its length, and conversely using the functions $u\mapsto u_j$.

By applying an invertible linear map to $Z$ and $\Lambda^*$ and its inverse transpose to $K$ and $\Lambda$, arrange that
$$
\int uu^t\,d\sigma(u)=I,\qquad \sigma(S^{n-1})=n.
\tag{4}
$$
Indeed minimize $\int |Au|\,d\sigma(u)$ over matrices with determinant one. The objective dominates a positive constant times the operator norm, by testing a top singular direction and using the spanning assumption. At a minimizer, variation by multiplying on the left by $\exp(sH)$ for symmetric traceless $H$ implies that $\int (Au)(Au)^t/|Au|\,d\sigma(u)$ is scalar. Rescaling $A$ makes this scalar one, and the transformed measure uses directions $Au/|Au|$ and weights $|Au|$. This proves (4). In these coordinates
$$
\|x\|_K=h_Z(x)\le\sqrt n\, |x|
\tag{5}
$$
by Cauchy–Schwarz. Here $|\cdot|$ on vectors is Euclidean length.

## 2. A Dirichlet test function

We construct a nonzero, nonnegative function $f\in H^1(\mathbb R^n)$, supported on $Z/2$, positive on its interior, satisfying
$$
-\Delta f\le n\pi^2 f
\quad\text{in distributions on }\mathbb R^n .
\tag{6}
$$
In particular its Rayleigh quotient is at most $n\pi^2$, and we show that the quotient is strictly smaller unless $Z$ is a rotated cube $[-1,1]^n$.

Let
$$
b(s)=\frac{s}{\pi}\arctan\frac{s}{\pi}
-\frac12\log(1+s^2/\pi^2),
\qquad
B(v)=\int b(\langle u,v\rangle)\,d\sigma(u).
$$
Thus $b''(s)=(\pi^2+s^2)^{-1}$ and $b(s)=|s|/2-\log(1+|s|)+O(1)$. Put
$$
\phi(x)=\sup_v\{\langle v,x\rangle-B(v)\},\qquad f(x)=e^{-\phi(x)}.
$$
Since $B(v)=h_Z(v)/2+O(\log(2+|v|))$, and $D^2 B$ is positive definite, for $x$ in the interior of $Z/2$ the supremum is achieved at a unique $v=\nabla\phi(x)$, with $x=\nabla B(v)$; these maps are smooth inverses. Outside $Z/2$ the supremum is infinite by separation. On its boundary take a supporting unit normal $a$ and put $v=R a$. The difference $h_Z(v)/2-B(v)$ tends to infinity since $|\langle a,u\rangle|$ is bounded below by a positive constant on a set of positive measure. Hence $f=0$ on the boundary and $f$ extends continuously there, by lower semicontinuity of $\phi$.

On the interior,
$$
D^2\phi(x)
=\left(\int\frac{uu^t}{\pi^2+\langle u,v\rangle^2}\,d\sigma(u)\right)^{-1}
\ \preceq\ \int(\pi^2+\langle u,v\rangle^2)uu^t\,d\sigma(u).
\tag{7}
$$
Indeed $U:\mathbb R^n\to L^2(\sigma)$, $Uw(u)=\langle u,w\rangle$, is an isometry. With $D$ multiplication by $\pi^2+\langle u,v\rangle^2$, this is $(U^*D^{-1}U)^{-1}\preceq U^*DU$. The left quadratic form at $w$ is the minimum of $\langle Dg,g\rangle$ under $U^*g=w$, by the minimizer $g=D^{-1}U(U^*D^{-1}U)^{-1}w$. Test with $g=Uw$. Taking traces in (7) gives
$$
-\Delta f/f=\Delta\phi-|\nabla\phi|^2\le n\pi^2.
$$

Here is the boundary justification. For $\epsilon>0$ the function $(f-\epsilon)_+$ is compactly supported on the interior, and testing the interior inequality against it gives
$$
\int_{f>\epsilon} |\nabla f|^2\le n\pi^2\int f(f-\epsilon)_+.
$$
These truncations converge in $H^1$ to the zero extension by the resulting finite gradient integral and dominated convergence. Moreover $-\Delta(f-\epsilon)_+\le n\pi^2 f$ distributionally, by approximating the positive-part truncation by smooth convex functions vanishing below $\epsilon/2$ with slopes in $[0,1]$. This proves (6).

If equality holds in the Rayleigh bound, (7) must be equality for all $v$: otherwise a strictly positive continuous defect on an interior ball persists in the truncation test. By uniqueness of the quadratic minimizer, multiplication by $\pi^2+\langle u,v\rangle^2$ then preserves $\operatorname{ran} U$, and so commutes with $UU^*$. The latter has integral kernel $\langle u,w\rangle$. Therefore
$$
(\langle u,v\rangle^2-\langle w,v\rangle^2)\langle u,w\rangle=0
$$
on the support squared, for every $v$, using continuity of the kernel of the commutator. Any two support directions are consequently parallel or orthogonal. By (4) they lie on $n$ orthogonal axes with total mass one per axis, giving the cube. Conversely for that cube, up to rotation,
$$
f(x)=\prod_j\cos(\pi x_j)\quad (|x_j|\le 1/2),
$$
by the one-dimensional Legendre transform, and its Rayleigh quotient is $n\pi^2$.

## 3. Periodization

For $r>0$ put $g(x)=f(x/r)$, $C=n\pi^2/r^2$. If
$$
\cos(2\pi\langle t,v\rangle)\ge 0
\qquad\text{for all }v\in\Lambda^*\cap\operatorname{int}(r Z),
\tag{8}
$$
we claim
$$
d_2(t,\Lambda)\le \sqrt n/(2r).
\tag{9}
$$
Form
$$
F(x)=\sum_{v\in\Lambda^*}e^{2\pi i\langle t,v\rangle}g(x-v).
$$
This locally finite $H^1_{\mathrm{loc}}$ sum satisfies $F(x+v)=e^{2\pi i\langle t,v\rangle}F(x)$ for $v\in\Lambda^*$. Let $Q$ be a fundamental parallelepiped for $\Lambda^*$. Expanding and unfolding gives
$$
\int_Q |F|^2=\sum_{v\in\Lambda^*}\cos(2\pi\langle t,v\rangle)\int g(x)g(x-v)\,dx
\ \ge\ \int g^2>0,
$$
and the identical expansion holds with gradients and the real dot product of their translates. All overlaps off $\operatorname{int}(rZ)$ have measure zero, since two translates of $r Z/2$ with such a displacement have disjoint interiors. By (6), tested against the nonnegative $H^1$ translate $g(\cdot-v)$ by smooth nonnegative approximation,
$$
\int \nabla g(x)\cdot\nabla g(x-v)\,dx\le C\int g(x)g(x-v)\,dx.
$$
Thus $\int_Q|\nabla F|^2\le C\int_Q|F|^2$. The Fourier series of $e^{-2\pi i\langle t,x\rangle}F(x)$ is $\Lambda^*$-periodic, with frequencies $\lambda\in\Lambda$. Writing its coefficients as $c_\lambda$, Parseval gives
$$
\frac{\int_Q|\nabla F|^2}{\int_Q |F|^2}
=4\pi^2\frac{\sum_{\lambda\in\Lambda}|t+\lambda|^2|c_\lambda|^2}
{\sum_{\lambda\in\Lambda}|c_\lambda|^2}.
$$
This proves (9). It is strict if the Rayleigh bound for $f$ is strict, by the zero-displacement term.

## 4. Covering by the polar, successive minima, and equality

Take $r=\lambda_1(Z,\Lambda^*)$. Then (8) holds for every $t$, proving the Euclidean version of (1). For (2) put $r=\lambda_{n-i+1}(Z,\Lambda^*)$. The space $E$ spanned by dual vectors in $\operatorname{int}(rZ)$ has dimension at most $n-i$. Put $R=\sqrt n/(2r)$. If the primal lattice vectors of length at most $2R$ span a space $W$ of dimension less than $i$, take a unit vector $a$ orthogonal to both $E$ and $W$. Apply (9) with $t=(R+\epsilon)a$ for $\epsilon>0$: (8) holds, and there is a lattice vector outside $W$ within distance $R$ of $t$, of length at most $2R+\epsilon$. Lattice discreteness as $\epsilon\downarrow0$ gives a contradiction. This proves the Euclidean version of (2). Swapping the lattices and taking the complementary index already gives the reversed (2). For (3), denote the supremum there by $s$. If $s=0$ then $t\in\Lambda$. Otherwise (8) holds with $r=1/(4s)$, proving the Euclidean version of (3). Apply (5) for the asserted norm bounds.

If equality holds in (1), then it holds also in the Euclidean estimate. Thus we are in the cube case of §2. Scale the lattice so that $r=\lambda_1(Z,\Lambda^*)=1$ and rotate axes so that $Z=[-1,1]^n$. Choose a maximizing $t$ in the Euclidean estimate. Equality in Parseval's bound forces $c_\lambda=0$ unless $|t+\lambda|=\sqrt n/2$, leaving only finitely many frequencies. On the open half-cube $(-1/2,1/2)^n$, $F=f=\prod_j\cos(\pi x_j)$ because the translates have disjoint interiors. The finite exponential sum for $F$ must therefore equal this same trigonometric product everywhere by analyticity. Its frequencies include all sign choices $(\pm1/2,\dots,\pm1/2)$, so their differences give $\mathbb Z^n\subseteq\Lambda$. Conversely $\Lambda^*\subseteq\mathbb Z^n$ must be the full integer lattice: otherwise an open half-cube around a missing integer point would have $F=0$, a contradiction. This proves the equality characterization. For the standard lattice and cross-polytope equality is immediate at $(1/2,\ldots,1/2)$.

Lattice width of $K$ is $2\lambda_1(Z,\Lambda^*)$, and $t+rK$ is hollow precisely when $r\le d_K(t,\Lambda)$, which gives the width formulation.

## 5. Covering by the zonoid: the mean-zero difference

We now switch the role of the two lattices. Let $t\notin\Lambda$, $r=d_Z(t,\Lambda)>0$, and put $g(x)=f(x/r)$. Consider the ordinary periodization
$$
F(x)=\sum_{v\in\Lambda}g(x-v).
$$
By the overlap calculation of §3 with zero phase, its Rayleigh quotient on $\mathbb R^n/\Lambda$ is at most $n\pi^2/r^2$, strictly less unless $Z$ is a rotated cube. Crucially, $F$ and $F(\cdot-t)$ have disjoint positive sets: an overlap would give $t\in\Lambda+\operatorname{int}(r Z)$. Their gradients likewise have disjoint supports up to null sets. Hence
$$
G=F-F(\cdot-t)
$$
is nonzero, has mean zero and has the **same Rayleigh quotient**. Ordinary Parseval on this torus gives a nonzero frequency $v\in\Lambda^*$ of $G$ satisfying $|v|\le\sqrt n/(2r)$. Maximizing over $t$ and applying (5) proves (1′).

For equality, take a maximizing $t$ and rescale to $r=1$. Equality in the bound just proved forces the cube case. Rotate to $Z=[-1,1]^n$. All nonzero frequencies of $G$ must satisfy $|v|=\sqrt n/2$ and $\|v\|_1=n/2$, so each coordinate is $\pm1/2$. Consequently $G(x+e_j)=-G(x)$ for every $j$, everywhere by continuity. Since $F=G_+$, its positive set, the union of open unit cubes centered at lattice points, cannot intersect its translate by $e_j$. It follows that $\Lambda$ has no nonzero vector $w$ with $\|w\|_\infty<1$: changing sign if necessary, some $0<w_j<1$ would then give $\|w-e_j\|_\infty<1$, contradicting disjointness. Thus the unit cubes centered at lattice points have disjoint interiors. On the open unit cube centered at zero, $G=F=\prod_j\cos(\pi x_j)$, so analyticity gives this expression everywhere.

The connected components of $\{G>0\}$ are therefore the open unit cubes with centers in
$$
D_n=\{m\in\mathbb Z^n:\ \sum_j m_j\text{ is even}\}.
$$
They are also exactly the disjoint open unit cubes with centers in $\Lambda$, giving $\Lambda=D_n$. Since $e_j\in D_n^*$, equality $\lambda_1(K,\Lambda^*)=n/2$ requires $n\le2$. In dimension one this is the lattice $2\mathbb Z$; in dimension two the matrix with columns $(1,1),(1,-1)$ maps $B_1^2$ to the square and $\mathbb Z^2$ to $D_2$. This gives exactly the equality cases in (1′), the converse being immediate from the standard cross-polytope example.

Finally let $p_v$ be the squared Fourier coefficients of $F$, normalized to sum to one. Then
$$
\sum_{v\in\Lambda^*} p_v |v|^2\le n/(4r^2),\qquad
\sum_{v\in\Lambda^*} p_v\cos(2\pi\langle v,t\rangle)=0,
$$
the second identity by disjointness. Since $x\mapsto\cos(2\pi\sqrt x)$ is convex on $[0,1/4]$ (differentiate and use $\sin y-y\cos y\ge0$ for $0\le y\le\pi$), Jensen's inequality gives
$$
\sum_{v\in\Lambda^*}p_v\,d(\langle v,t\rangle,\mathbb Z)^2\ge 1/16 .
$$
Comparing with the second moment bound yields
$$
d_Z(t,\Lambda)\le 2\sqrt n\sup_{0\ne v\in\Lambda^*}
\frac{d(\langle v,t\rangle,\mathbb Z)}{|v|}.
$$
The case $t\in\Lambda$ is trivial, and (5) proves the reversed (3).

All arguments above allow continuous generating measures directly. Alternatively, the non-strict inequalities with the original norms pass to general zonoids by approximating them in Hausdorff distance by zonotopes: for large indices the approximation lies between $(1-\epsilon)Z$ and $(1+\epsilon)Z$, the polar inclusions reverse with reciprocal factors, and all distances, minima and radii squeeze accordingly.
