# A fixed-base improvement on the face lower bound for centrally symmetric polytopes

## 1. Statement

Let $P$ be a full-dimensional centrally symmetric $d$-polytope, and let $s(P)$ count all nonempty faces including $P$. Then
$$
 s(P)\ \ge\ \big(2^{91/100}\sqrt{5/4}\big)^d
 \ >\ 2.10^d \qquad(d\ge1).
 \tag{1}
$$
This gives a positive answer to the **fixed-base improvement** question [reported by Gil Kalai](https://gilkalai.wordpress.com/2021/01/10/open-problem-session-of-huji-combsem-problem-5-gil-kalai-the-3%E1%B5%88-problem/), not to the $3^d$ conjecture. The proof does not invoke Mahler, flags or any asymptotic input. The zero-dimensional case has one nonempty face. All logarithms are natural.

The key argument compares the conditional entropy of the actual face with the spectral binary entropy of its tangent projection. The comparison uses the full symmetry of a third derivative. Central symmetry makes a positive fraction of the comparison strict.

## 2. Gaussian position

Translate the centre to zero and take a standard Gaussian $G$ in $\mathbb R^d$. After an invertible linear change of coordinates, Euclidean nearest-point projection $\pi$ onto the polytope satisfies
$$
 \mathbb E\,D\pi(G)=\tfrac12 I. \tag{2}
$$

Here is a proof. For a positive definite symmetric matrix $L$ write $\pi_L$ for projection onto $LP$ and $M(L)=\mathbb E[\pi_L(G)G^\top]=\mathbb E[D\pi_L(G)]$, by Gaussian integration by parts. Nearest-point projection is 1-Lipschitz and the gradient of $|x|^2/2-\operatorname{dist}(x,LP)^2/2$, so $M(L)$ is symmetric. It is continuous by continuity of projection under compact-set convergence here (take subsequential limits of minimizers and use uniqueness), using $|\pi_L(G)|\le |G|$. Let $rB\subset P\subset RB$ with $B$ the Euclidean unit ball and $0<r\le R$.

On the compact convex matrix interval $aI\le L\le bI$, for a unit eigenvector $e$ of eigenvalue $a$ we have $|\pi_L(G)\cdot e|\le aR$. For one of eigenvalue $b$, put $z=G-\pi_L(G)$. The two points $\pm rb e$ lie in $LP$, so $rb|z\cdot e|\le z\cdot\pi_L(G)\le |G|^2$ by normality and $|z|\le |G|$. Therefore for sufficiently small $a>0$ and sufficiently large finite $b$, $I/2-M(L)$ is positive definite on any $a$-eigenspace and negative definite on any $b$-eigenspace. Apply Brouwer to the map sending $L$ to the nearest point of this matrix interval to $L+I/2-M(L)$ in Frobenius norm. A fixed point satisfies $\langle I/2-M(L),K-L\rangle_F\le0$ for every $K$ in the interval. Varying $K$ inward in the rank-one direction of a boundary eigenvector rules out the boundary. In the interior this forces $M(L)=I/2$, as claimed. Work in that position henceforth.

## 3. Face coding and two parity bounds

Write $X$ for the unique face containing $\pi(G)$ in its relative interior. On the cell indexed by a face $F$, projection is orthogonal projection onto $\operatorname{aff} F$, since the residual is normal to its direction space. These cells are sums of relative interiors of faces and normal cones, so up to a null set there are finitely many full-dimensional polyhedral cells on whose interiors the formula holds. Put
$$
 q(g)=2\pi(g)-g,\qquad A=A_X=Dq(G)=2P_X-I ,
$$
where $P_X$ is the orthogonal projection onto the direction space of $X$. Each $A_X$ is symmetric orthogonal. On each cell $q$ is a fixed affine isometry. By (2), $\mathbb E A=0$.

The map $q$ is odd, and its linear Hermite coefficients vanish since $\mathbb E[q(G)G^\top]=\mathbb E A=0$. Thus
$$
 \mathbb E|q(G)|^2\le\tfrac13\mathbb E\|Dq(G)\|_F^2=d/3. \tag{3}
$$
Indeed, the normalized Gaussian Hermite expansion has only degrees at least three, and the Gaussian Dirichlet integral weights the squared coefficients by their degree. This formula applies componentwise to Lipschitz maps, for example by Gaussian integration by parts against each normalized Hermite polynomial and Parseval for their derivatives. Affine isometry on each face cell and total variance now give
$$
 \mathbb E|G-\mathbb E[G\mid X]|^2
 =\mathbb E|q(G)-\mathbb E[q(G)\mid X]|^2\le d/3,
 \qquad
 \mathbb E|\mathbb E[G\mid X]|^2\ge 2d/3. \tag{4}
$$

For $0\le t<1$, use the coupling
$$
 G=W_t+\sqrt{1-t}\,Z,\qquad W_t\sim N(0,tI),\quad Z\sim N(0,I)
$$
with independent summands before scaling. We only need separate couplings for each $t$. Write $M=\mathbb E[A\mid W_t]$ and $w(t)=d^{-1}\mathbb E\|M\|_F^2$. The centered function $A(G)$ is even, so its Hermite expansion has degrees at least two. Conditional expectation onto $W_t$ multiplies the degree-$k$ terms by $t^{k/2}$ when written in $W_t/\sqrt t$ (by the Gaussian exponential generating function). Hence
$$
 w(0)=0,\qquad w(t)\le t^2\,d^{-1}\mathbb E\|A\|_F^2=t^2. \tag{5}
$$

## 4. Heat identities

Use subscript $t$ on a conditional expectation when useful. At a fixed $W_t$, denote conditional expectation by $\mathbb E_t$ and put
$$
 m=m_X=\mathbb E[Z\mid W_t,X],\qquad B=B_X=A_X-M,\qquad
 U_{ijk}=\mathbb E_t[(A_X)_{ij} Z_k]=\mathbb E_t[B_{ij} m_k].
$$
Then $\mathbb E_t m=0$ and $\mathbb E_t[mm^\top]\preceq I$ by conditional Jensen. Also, by (4) and $\mathbb E[Z\mid G]=\sqrt{1-t}\,G$,
$$
 \mathbb E|m|^2\ge \mathbb E|\mathbb E[Z\mid X]|^2
       \ge \tfrac23(1-t)d. \tag{6}
$$
Regard $M$ as a matrix function of the point $W_t=x$. Gaussian differentiation gives
$$
  \partial_k M_{ij}(t,x)= U_{ijk}/\sqrt{1-t}.
$$
Crucially $U$ is **fully symmetric**: $A$ is the distributional Hessian of $|g|^2/2-\operatorname{dist}(g,P)^2$, a continuously differentiable function with Lipschitz gradient $q$. Gaussian convolution therefore makes the displayed derivative a third derivative, without cell-boundary terms.

Here are the heat identities used below. For a bounded measurable vector or matrix function $f$, the function $u(t,x)=\mathbb E[f(x+\sqrt{1-t}\,Z)]$ solves $\partial_t u=-\Delta u/2$. Consequently for a smooth scalar $\Phi$ with bounded first two derivatives on a neighborhood of the image,
$$
 \frac{d}{dt}\mathbb E\Phi(u(t,W_t))
 =\tfrac12\mathbb E\sum_k D^2\Phi(u)[\partial_k u,\partial_k u].
 \tag{7}
$$
This follows by differentiating the Gaussian integral and integrating by parts, since the density of $W_t$ solves the forward heat equation. Derivatives of $u$ are bounded on each time interval separated from $1$. Endpoint values follow by limits: $u(0,0)=\mathbb E f$, and at $t\uparrow1$ we may take $W_t=\sqrt{t}G_0$ with $G_0$ standard normal; here all terminal functions are continuous off finitely many cell boundaries. Applying (7) to the squared Frobenius norm gives
$$
 d\,w'(t)=\mathbb E\|U\|_F^2/(1-t),\qquad \|U\|_F^2=\sum_{ijk} U_{ijk}^2. \tag{8}
$$

For the face probabilities $p_F(t,x)=\mathbb P(X=F\mid W_t=x)$, we have $\nabla p_F=p_F m_F/\sqrt{1-t}$. Using (7) on each $p_F$ with $\Phi(p)=(p+\epsilon)\ln(p+\epsilon)$, integrating over $0<t<1$ and letting $\epsilon\downarrow0$ yields the discrete entropy identity
$$
 H(X)=\tfrac12\int_0^1\frac{\mathbb E|m|^2}{1-t}\,dt . \tag{9}
$$
Indeed, the terminal indicator gives zero in the limit, the initial sum gives $-H(X)$, and the nonnegative second derivative integrands increase to the stated ones. Any zero-probability face can be omitted.

## 5. Spectral entropy and an exact nonnegative difference

For $0<\rho<1$ use
$$
 \psi(x)=\tfrac12\big[(1+x)\ln(1+x)+(1-x)\ln(1-x)\big],\qquad
 \psi_\rho(x)=\psi(\rho x)/\rho .
$$
Here $\psi(0)=0,\ \psi(\pm1)=\ln2$ by continuity. The matrix $M$ has all eigenvalues in $[-1,1]$. At a fixed $W_t$, choose an orthonormal eigenbasis with eigenvalues $\lambda_i$, and write $R_y=(I+yM)^{-1}$ and $r_i=(1+y\lambda_i)^{-1}$ for $|y|<1$. For any symmetric matrix $V$ the Hessian is
$$
 D^2\operatorname{tr}\psi_\rho(M)[V,V]
  =\int_{-\rho}^{\rho}\sum_{ij}r_i r_j V_{ij}^2\,\frac{dy}{2}.
 \tag{10}
$$
In fact the derivative is $\operatorname{tr}(\psi_\rho'(M)V)$ by the convergent power series, and $\psi_\rho'(M)=\operatorname{atanh}(\rho M)=\int_{-\rho}^{\rho}M(I+yM)^{-1}dy/2$. The derivative of the last matrix integrand is $R_y V R_y$, proving (10) even at repeated eigenvalues.

Applying (7) and (10) to $M$, whose initial value is $0$ and terminal value is symmetric orthogonal, gives
$$
 d\,\psi_\rho(1)=
 \tfrac12\int_0^1\frac{1}{1-t}
 \mathbb E\int_{-\rho}^{\rho} L_y\,\frac{dy}{2}\,dt,
 \qquad L_y=\sum_{ijk}r_i r_j U_{ijk}^2. \tag{11}
$$
Take an independent copy $(B',m')$ of $(B,m)$ **conditionally on $W_t$**. With $U$ written in this eigenbasis on all three indices, full symmetry gives
$$
 L_y=\mathbb E_t\langle B R_y m',B' R_y m\rangle .
$$
Indeed the right side expands as $\sum_{ijk} r_i r_j U_{kij}U_{kji}$. Thus for $J_y=\mathbb E_t|B R_y m'|^2$ one has
$$
 J_y-L_y=\tfrac12\mathbb E_t|B R_y m'-B' R_y m|^2\ \ge 0. \tag{12}
$$
Since $\mathbb E_t B^2=I-M^2$ (use $A_X^2=I$), direct integration gives
$$
 \int_{-\rho}^{\rho} J_y\,\frac{dy}{2}
 =\sum_i \mathbb E_t[m_i^2]\,
       \frac{\rho(1-\lambda_i^2)}{1-\rho^2\lambda_i^2}
 \ \le\ \mathbb E_t|m|^2. \tag{13}
$$
Together (9)–(13) bound $H(X)$ below by $d\psi_\rho(1)$ **plus** the integral of the nonnegative difference (12) on any chosen subregion, with the factor $dt/(2(1-t))$ and the measure $dy/2$. This truncation requires no estimate at a singular resolvent.

## 6. Extracting a fixed-base gain

Integrate the nonnegative drift comparison (12)–(13) on $T<t<1$ rather than the whole interval. The starting term from the scalar entropy now leaves the mutual information $I(X;W_T)$, and the starting spectral term is $\mathbb E\operatorname{tr}\psi_\rho(M_T)$. Thus on letting $\rho\uparrow1$,
$$
 H(X)-d\ln2\ \ge\ I(X;W_T)-\mathbb E\operatorname{tr}\psi(M_T).
$$
Here $M_T=\mathbb E[A\mid W_T]$. The power series $\psi(x)=\sum_{j\ge1}x^{2j}/(2j(2j-1))$ on $[-1,1]$ has nonnegative coefficients summing to $\ln2$. Consequently the spectral cost is at most $d(\ln2)T^2$ by (5).

Meanwhile $W_T/\sqrt T$ is standard Gaussian and jointly with $G$ has the form $\sqrt T\,G+\sqrt{1-T}\,G'$ for an independent standard Gaussian $G'$. Its conditional mean-square error given $X$ is at most $(1-2T/3)d$ by (4). A random vector with mean-square error $c d$ around its mean has differential entropy at most $\frac d2\ln(2\pi e c)$, by comparison with the isotropic Gaussian of that variance. Applying this bound for each face and Jensen's inequality, then subtracting from the unconditional Gaussian entropy, gives
$$
 I(X;W_T)\ge-\frac d2\ln(1-2T/3).
$$
The conditional laws have smooth densities and finite entropies since $0<T<1$. Set $T=3/10$ and use $\ln s(P)\ge H(X)$, proving (1). For a direct check of the strict numerical comparison, the elementary series bounds $\ln(5/4)>0.2231$, $\ln2<0.6932$, and $\ln(21/20)<0.0488$ imply $\tfrac12\ln(5/4)-\tfrac9{100}\ln2>\ln(21/20)$.

## Scope and prior comparison

The result applies in every dimension to arbitrary centrally symmetric polytopes. [Sanyal–Winter](https://arxiv.org/abs/2308.02909) obtain the exact $3^d$ bound for locally anti-blocking bodies, and [Winter’s flag–Mahler relation](https://arxiv.org/abs/2610.09990) concerns full flags rather than face counts. The earlier [dyadic multichain argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/kalai/kalai-multichain.md) gave a subexponential gain over $2^d$ using full flags. The Gaussian proof here needs no result on flags or Mahler volume. Targeted searches did not locate an earlier unrestricted fixed-base gain; priority remains provisional.
