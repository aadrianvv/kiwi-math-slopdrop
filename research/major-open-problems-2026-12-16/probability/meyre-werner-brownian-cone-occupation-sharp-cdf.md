# Sharp endpoint asymptotics for Brownian cone occupation

Research manuscript. Independently checked internally; not externally refereed. This proves the sharp CDF equivalent in (13) of Meyre–Werner (1995) for Lipschitz spherical cones, including all planar wedges and finite unions of separated planar sectors. It does not assert their pointwise density conjecture (14) or the entire occupation-time distribution.

## 1. Statement and prior

Let \(d\ge2\), let \(C\) be a closed cone with vertex zero, and let \(\Omega\) be its angular cross-section on \(S^{d-1}\). Suppose \(\Omega\) is the closure of a nonempty open set with Lipschitz boundary (locally one side of a Lipschitz graph), and \(\Sigma=S^{d-1}\setminus\Omega\) is nonempty. Neither side is required to be connected or convex. Let \(B\) be standard \(d\)-dimensional Brownian motion starting at zero and \(A_t=\int_0^t{\bf1}_{C}(B_s)\,ds\). Write \(\lambda_\Sigma>0\) for the first Dirichlet eigenvalue of \(-\Delta_{S^{d-1}}\) on \(\Sigma\), and \(p>0\) for the root of \(p(p+d-2)=\lambda_\Sigma\). Put \(\alpha=p/2\).

**Theorem.** There are \(c>0\) and \(\varepsilon>0\) such that, as \(u\downarrow0\) and \(t\to\infty\) respectively,
\[
 \mathbb P(A_1<u)\ \sim\ \frac{c}{\Gamma(1+\alpha)}u^\alpha,\qquad
 \mathbb E e^{-t A_1}=c\,t^{-\alpha}\bigl(1+O(t^{-\varepsilon})\bigr). \tag{1}
\]
The same conclusion holds for \(\mathbb P(A_1\le u)\). In a planar wedge of opening \(\theta\in(0,2\pi)\), the corresponding exponents at the two endpoints are \(\pi/[2(2\pi-\theta)]\) and \(\pi/(2\theta)\). For a quadrant these are \(1/3\) and \(1\).

[Meyre–Werner, PTRF 101 (1995), Theorem 2 and §6, (13)–(14)](https://link.springer.com/content/pdf/10.1007/BF01200504.pdf#page=9) prove two-sided power bounds if \(C\) is convex, then conjecture the equivalent and a separate stronger pointwise density equivalent. They normalize their angular eigenvalue for \(-\Delta/2\); with \(\nu=d/2-1\), their \(\xi^{-1}=(\sqrt{\nu^2+\lambda_\Sigma}-\nu)/2=\alpha\). [Bass–Burdzy, EJP 1 (1996), Theorem 1.3](https://digital.lib.washington.edu/bitstreams/2398ad43-df93-4e9b-8743-74ee021d6483/download#page=4) establish the logarithmic exponent for much more general cones. [Desbois (2007), equation (6)](https://electronicsandbooks.com/edt/manual/Magazine/J/Journal%20of%20Physics%20A%20Mathematical%20and%20Theoretical/2007%20Volume%2040/1751-8121_40_10_002.pdf#page=3) restates the wedge density prediction. [Ernst–Shepp (2017)](https://arxiv.org/abs/1602.07605) seek the entire law for the first and third quadrants, distinct from (1). Focused searches for the exact CDF equivalent and soft killing at a conical interface did not locate a later proof of (1).

## 2. Stationary OU and the hard cone

Write \(D=\mathbb R^d\setminus C\), and \(\gamma\) for standard Gaussian measure. The two-sided process \(X_s=e^{-s/2}B_{e^s}\) is stationary Ornstein–Uhlenbeck with generator \((\Delta-x\cdot\nabla)/2\), invariant measure \(\gamma\), and covariance \(e^{-|s-t|/2}I\). For \(a<b\) let
\[
 (P_{a,b}f)(x)=\mathbb E_x\!\left[\exp\!\left(-\int_0^{b-a}e^{a+r}{\bf1}_{C}(X_r)\,dr\right)f(X_{b-a})\right].
\]
Also write \(Q_\ell(M)\) for the same operator over a time of length \(\ell\) with the constant rate \(M\), \(K_\ell\) for the hard OU semigroup killed at entry into \(C\), extended by zero on \(L^2(C,\gamma)\), and \(H_\ell\) for the free OU semigroup. As inequalities of nonnegative kernels, for \(\ell=b-a>0\),
\[
 0\le K_\ell\le P_{a,b}\le Q_\ell(e^a)\le H_\ell. \tag{2}
\]
All these operators possess kernels with respect to \(\gamma\) by domination by the free OU operator.

For clarity, zero occupation of \(C\) up to a fixed positive time is the same as the hard survival event, up to null sets. From any boundary point, there is an open interior cone of some radius, by the Lipschitz charts away from the vertex and the nonempty interior direction set at the vertex. Brownian motion started there enters its interior immediately almost surely: its probability to lie in that local cone at time \(h\) has a positive liminf as \(h\downarrow0\), and the event of arbitrarily early entries has probability zero or one by the germ law. Positive time in the interior follows from continuity. The same applies to the OU process (or use the Brownian representation in §3), and strong Markov at the first hit handles other starts. Hitting at the final deterministic instant without earlier entry has zero probability since the boundary has Lebesgue measure zero and OU has a density.

The hard generator has positive sign Dirichlet form \(\tfrac12\int_D|\nabla f|^2\,d\gamma\) on \(H^1_0(D;\gamma)\). This is the usual part form for OU killed on leaving the open domain. Equivalently it follows by monotone convergence of the forms \(\tfrac12\int|\nabla f|^2d\gamma+M\int_C |f|^2d\gamma\); the limiting domain vanishes on \(C\). In either description, its angular slices for a.e. radius satisfy the \(\Sigma\)-Dirichlet inequality (use zero extension and Lipschitz boundary on the sphere). Write \(w(r)=r^{d-1}e^{-r^2/2}\). Polar coordinates and, first for compact radial support, the identity
\[
 \int_0^\infty \left(|h'|^2+\lambda_\Sigma r^{-2}|h|^2-p|h|^2\right)w(r)\,dr
 =\int_0^\infty |h'-p h/r|^2w(r)\,dr \tag{3}
\]
prove the hard form bound \(\alpha\|f\|_2^2\). It is attained at \(r^p\phi(\omega)\), where \(\phi\) is any nonnegative first angular eigenfunction (extended by zero). Indeed substitute in (3) and in angular equality. Such a function is in the form domain: cut off radially at zero and infinity and approximate \(\phi\) in angular \(H^1_0\); the zero-cutoff energy vanishes by \(2p+d-2>0\) and the infinity cutoff by Gaussian decay. In the limiting-domain description, smooth approximation across the apex is justified by the same bound for the displayed test; equality of the bottom does not require assuming a Lipschitz apex. Thus the bottom eigenvalue is \(\alpha\).

The free kernel \(h_\ell(x,y)\) relative to \(\gamma\) satisfies, for \(\rho=e^{-\ell/2}\), in variables \(z=(x+y)/\sqrt2\), \(w_0=(x-y)/\sqrt2\),
\[
 h_\ell(x,y)=(1-\rho^2)^{-d/2}\exp\!\left(\frac{\rho}{2(1+\rho)}|z|^2-\frac{\rho}{2(1-\rho)}|w_0|^2\right).
\]
In particular \(\sup_{1\le\ell\le2}\|h_\ell\|_{L^{5/2}(\gamma\otimes\gamma)}<\infty\), since \((5/2)\rho/(1+\rho)<1\) uniformly there. Thus \(K_1\) is compact self-adjoint (in fact Hilbert–Schmidt). The self-adjoint contraction \(T=e^\alpha K_1\) has nonzero top orthogonal projection \(\Pi\) onto the eigenspace for eigenvalue one, with \(\|T-\Pi\|<1\). This also holds with several top components of \(D\). For every \(\ell>0\), \(K_\ell\) acts on this eigenspace by \(e^{-\alpha\ell}\).

## 3. Uniform one-step soft-to-hard error

First, for some \(a_0>0\) there is a uniform post-hit bound
\[
 \sup_{x\in C}\mathbb E_x\exp\!\left[-M\int_0^\eta{\bf1}_C(X_r)\,dr\right]\le C_0(M\eta)^{-a_0}
 \quad(0<\eta\le1,\ M\eta\ge1). \tag{4}
\]
Here and below constants depend only on the cone and dimension. Indeed, OU started at \(x\) has the representation \(X_r=e^{-r/2}(x+W_{e^r-1})\) with \(W\) standard Brownian. Conic invariance and substitution give a lower bound \(e^{-1}\int_0^\eta {\bf1}_C(x+W_s)\,ds\) for the occupation in (4). It suffices to prove the corresponding Brownian estimate, absorbing \(e^{-1}\) in the rate. For a fixed nondegenerate circular convex cone \(V\) of small opening, [Meyre–Werner Theorem 2](https://link.springer.com/content/pdf/10.1007/BF01200504.pdf#page=3) gives \(\mathbb P(A_1^V\le z)\le C z^b\) at small \(z\) for some \(b>0\). By integration of that estimate, \(\mathbb E e^{-R A_1^V}\le C' R^{-b}\) for \(R\ge1\), equally for all rotations of \(V\).

Let \(L=M\eta\) be large and \(v=L^{-1/8}\). By the uniform Lipschitz charts on the unit annulus and dilation, at every \(x\in C\) with \(x\ne0\), there is a translate \(x+V_x\) of one fixed circular convex cone shape, truncated at radius \(c_0|x|\), contained in \(C\). In a boundary chart take a sufficiently steep interior cone anchored at \(x\) within the epigraph; points a uniform angular distance inside use an interior ball. If \(|x|\ge\sqrt\eta v\), restrict to the Brownian interval of length \(\eta v^3\). The probability of exit from \(B(0,c_0|x|)\) on this interval is \(O(e^{-c_1/v})\) by the Brownian maximal bound. On the complementary event the exponential is bounded by that from occupation of the rotated cone \(V_x\) by \(W\). By scaling and the preceding comparison its expected contribution is \(O((L v^3)^{-b})\).

If \(|x|<\sqrt\eta v\), take a fixed narrower circular convex cone \(V_*\) with its closed spherical cap strictly inside \(\Omega^\circ\). Then \(w+x\in C\) for every \(w\in V_*\) with \(|w|\ge c_2\sqrt\eta v\), by the positive angular margin. The expected Brownian time in the deleted ball up to \(\eta\) is at most
\[
 \eta\int_0^1\min(1,C v^d r^{-d/2})\,dr
 \le C'\eta v^2(1+|\log v|)
\]
by the free Gaussian density, valid for every \(d\ge2\). Thus its chance of exceeding \(\eta v\) is \(O(v(1+|\log v|))\). The chance that \(V_*\)-occupation is at most \(2\eta v\) is \(O(v^{b_*})\) by the convex comparison for \(V_*\). Outside those two events the \(C\)-occupation of \(x+W\) exceeds \(\eta v\), yielding a remaining \(e^{-L v}\) bound. These two cases prove (4) with some \(a_0>0\).

Let \(1\le\ell\le2\) and start the OU process in stationarity. Denote its first hit of \(C\) by \(\tau\) and let \(\eta=M^{-1/2}\), with \(M\) large. Then
\[
 0\le \langle1,(Q_\ell(M)-K_\ell)1\rangle
 \le C_0(M\eta)^{-a_0}+\mathbb P_\gamma(\ell-\eta<\tau\le\ell). \tag{5}
\]
On an early hit, (4) and strong Markov on the next \(\eta\) units apply, with the rest of the weight bounded by one. On a late hit, \(X_{\ell-\eta}\in D\) is either within distance \(a=\eta^{1/3}\) of \(C\) or the displacement in the next \(\eta\) exceeds \(a\). The Gaussian boundary-strip probability on the \(D\) side is \(O(a^{1/2})\): separate \(|X|\le\sqrt a\), of mass \(O(a^{d/2})\), and in the remainder an angular strip of width \(O(\sqrt a)\) at the Lipschitz spherical boundary, of surface measure \(O(\sqrt a)\). Stationarity, the OU representation, and the Brownian \(L^2\) maximal inequality give expected squared maximal displacement \(O(\eta)\), so its probability term is \(O(\eta/a^2)\). Consequently (5) is \(O(M^{-a_1})\), for some \(a_1>0\), uniformly over \(\ell\in[1,2]\).

The positive kernel of \(Q_\ell(M)-K_\ell\) has \(L^1(\gamma\otimes\gamma)\) norm (5) and \(L^{5/2}\) norm bounded by the free kernel in §2. Interpolation bounds its \(L^2\) (Hilbert–Schmidt) norm by \(C M^{-\epsilon_0}\), with \(\epsilon_0>0\). By the kernel ordering in (2),
\[
 \|P_{a,a+\ell}-K_\ell\|_{2\to2}\le C e^{-\epsilon_0 a}
 \qquad(a\ge0,\ 1\le\ell\le2). \tag{6}
\]

## 4. Spectral product and Tauberian step

Let \(\psi(x)=\mathbb E[\exp(-\int_{-\infty}^0 e^s{\bf1}_C(X_s)\,ds)\mid X_0=x]\), so \(e^{-1}\le\psi\le1\). Since \(dt=e^s ds\) in the Lamperti change of variables and \(C\) is conic, the Markov property gives
\[
 \mathbb E e^{-A_{e^s}}=\langle\psi,P_{0,s}1\rangle.\tag{7}
\]
Define \(v_0=\psi\) and \(v_n=e^{n\alpha}P_{0,n}^*\psi\) for integers \(n\ge1\). The time order is \(P_{0,n+1}=P_{0,n}P_{n,n+1}\). Thus
\[
 v_{n+1}=T v_n+E_n v_n,\qquad E_n=e^\alpha(P_{n,n+1}^*-K_1),\qquad
 \|E_n\|\le C e^{-\epsilon_0 n}.
\]
These are positive-kernel perturbations of the fixed positive \(T\). The product \(\prod_n(1+\|E_n\|)\) is finite, so \(v_n\) is uniformly bounded. Its top component \(\Pi v_n\) has exponentially small Cauchy tails since each increment is \(\Pi E_n v_n\). On the orthogonal complement geometric contraction \(\|T-\Pi\|<1\) and exponentially small forcing give exponential convergence to zero. Therefore \(v_n\to v_*\in\operatorname{ran}\Pi\) with an \(O(e^{-\epsilon_1n})\) error for some \(\epsilon_1>0\). The limit is nonnegative; its inner product with any nonzero nonnegative ground eigenfunction is at least its initial positive value, by kernel positivity and \(T\phi=\phi\). Thus \(c=\langle v_*,1\rangle\) is strictly positive and finite.

For arbitrary large \(s=n+r\) with \(0\le r<1\), propagate from \(n-1\) using the residual time \(1+r\in[1,2]\). By (6) and \(K_{1+r} v_*=e^{-\alpha(1+r)}v_*\),
\[
 e^{\alpha s}P_{0,s}^*\psi
   = e^{\alpha(1+r)}P_{n-1,s}^*v_{n-1}
   =v_*+O_{L^2}(e^{-\epsilon_2 n}) \tag{8}
\]
uniformly in \(r\). By scaling \(A_t\stackrel{\mathrm{law}}=t A_1\), (7)–(8) give the Laplace estimate of (1). Karamata's Laplace–Stieltjes Tauberian theorem at zero gives \(\mathbb P(A_1\le u)\sim c u^\alpha/\Gamma(1+\alpha)\); the strict version follows by bounding it below by the weak version at \((1-\delta)u\) and sending \(\delta\downarrow0\). Applying the same theorem to the closure of the complementary cone exchanges \(A_1\) and \(1-A_1\), since the conical boundary has zero Brownian occupation. This proves both endpoint statements.
