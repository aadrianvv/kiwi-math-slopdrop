# A recurrent Hilbert system with no nontrivial Hilbert-representable factor

**Results.** There is a nontrivial compact metrizable uniformly rigid \(\mathbb Z\)-system \(X\) with a dense forward orbit which is a factor of a uniformly rigid Hilbert-representable system, but every Hilbert-representable factor of \(X\) is a singleton. Equivalently, its pointed orbit algebra is a nonconstant closed translation-invariant unital \(C^*\)-subalgebra of the Hilbert function algebra with only constants in the Fourier–Stieltjes algebra. This answers Glasner–Weiss Problem 8.2 affirmatively and Problem 8.1(a) negatively. Separately, quotients of Hilbert-representable systems by compact groups of commuting automorphisms are Hilbert representable. This implies a negative answer to 8.1(b) and, with their Theorem 3.1, an affirmative answer to 8.1(c).

**Exact sources and conventions.** See [Glasner–Weiss, *On Hilbert dynamical systems*, ETDS 32 (2012), 629–642, Problems 8.1 and 8.2](https://arxiv.org/pdf/1005.0230#page=13), [definitions of a group extension, almost one-to-one extension, and recurrence](https://arxiv.org/pdf/1005.0230#page=2), [Definition 2.2: Hilbert versus Hilbert-representable](https://arxiv.org/pdf/1005.0230#page=5), and [Theorem 3.1](https://arxiv.org/pdf/1005.0230#page=7). A pointed system is Hilbert in their usage when all orbit functions of continuous observables belong to \(H(\mathbb Z)=\overline{B(\mathbb Z)}^{\|\cdot\|_\infty}\), where \(B(\mathbb Z)\) is the algebra of Fourier–Stieltjes transforms of finite complex measures. Hilbert representability requires a weak Hilbert embedding equivariant under a unitary. The extension alternatives were reiterated in [Glasner–Megrelishvili, Question 6.15 (2014)](https://www.math.tau.ac.il/~glasner/papers/GM290413.pdf#page=28). The general factor question in [Megrelishvili, Question 7.6 (2007)](https://u.math.biu.ac.il/~megereli/megrel_opit.pdf#page=11) is an immediate special consequence of the example. The [2008 Downarowicz example](https://www.impan.pl/shop/en/publication/transaction/download/product/87528) outside the Hilbert algebra, and Glasner–Weiss's own earlier recurrent examples in one of the two differences \(WAP\setminus H\), \(H\setminus B\), do not give the trivial-intersection algebra of Problem 8.2. A targeted search found no earlier proof of these conclusions.

## 1. An explicit rigid unitary with many scalar weak limits

Let \(\Omega=\{0,1\}^{\mathbb N}\), carrying independent coordinates \(\varepsilon_j\). Write \(m(j)=1+\nu_2(j)\) for one plus the exponent of \(2\) in \(j\), set \(c_m=1-2^{-m}\), and give \(\varepsilon_j\) the law with mean \((1-c_{m(j)})/2\). Thus \(c_m\uparrow1\), each index class \(m(j)=m\) is infinite, and \(\mathbb E(-1)^{\varepsilon_j}=c_{m(j)}\).

Put \(q_j=2^{j^2}\) and \(\theta=2\pi\sum_{j\ge1}\varepsilon_j/q_j\). On \(H=L^2(\Omega;\mathbb C)\) define \(Uu=e^{i\theta}u\); for the real-valued construction we can regard \(H\) as real with the real inner product. The ratios \(q_{j+1}/q_j\) are even and tend to infinity. The sum from digits after \(j\), multiplied by \(q_j\), is bounded by \(2q_j/q_{j+1}\to0\). Taking phases, multiplication by \(e^{i q_j\theta}\) therefore approaches the identity in operator norm, since every digit up through \(j\) contributes an integer multiple of \(2\pi\).

For \(d_j=q_j/2\), all digits before \(j\) still contribute integers in \(d_j\theta/(2\pi)\), digit \(j\) contributes \(\varepsilon_j/2\), and the later tail is uniformly small. Consequently on the subsequence \(m(j)=m\),
\[
   U^{d_j}\ \longrightarrow\ c_m I,\qquad
   U^{-d_j}\ \longrightarrow\ c_m I
   \quad\text{in the weak operator topology}.
\]
Indeed the two multipliers uniformly approximate \((-1)^{\varepsilon_j}\); for two test vectors depending on only finitely many initial coordinates, the sign is independent of their product for large \(j\), with mean \(c_m\). Density of such vectors and the uniform operator norm bound give the claimed limits for all test vectors.

Let \(Y=\overline{\{U^k1:k\in\mathbb Z\}}^{\,w}\), a compact metrizable subset of the weak unit ball of separable \(H\). It is uniformly rigid: \(U^{q_j}\to I\) in norm uniformly on the unit ball, thus uniformly in any compatible metric for the compact weak \(Y\). Given \(y\in Y\), the weak limits just proved show \(c_my\in Y\) for every \(m\).

## 2. A factor with nilpotent limits approaching the identity

Let \(a(t)=(t-1/2)_+\), and define
\[
   \pi(y)(k)=a\!\left(\operatorname{Re}\langle U^k y,1\rangle\right),\qquad k\in\mathbb Z.
\]
Its image \(X=\pi(Y)\subset[0,1/2]^{\mathbb Z}\) is compact metrizable, and \(\pi\) is a continuous factor map onto the shift \(Tx(k)=x(k+1)\). The point \(x_0=\pi(1)\) has a dense two-sided orbit. The uniform operator bound and the fact that \(a\) is 1-Lipschitz give
\[
   \sup_{x\in X}\sup_{k\in\mathbb Z}|(T^{q_j}x)(k)-x(k)|
   \le \|U^{q_j}-I\|\longrightarrow0.
\]
In particular \(X\) is uniformly rigid and \(x_0\) has a dense forward orbit, since each fixed negative translate is a limit of positive ones. Also \(X\) is a Hilbert system in the definition above: weakly continuous linear coordinates on \(Y\), after restriction to \(U^n1\), are Fourier–Stieltjes functions (push forward the finite measures \(h\,d\mathbb P\) or their conjugates under \(\theta\) modulo \(2\pi\)). The complex algebra of polynomials in such real coordinates is self-adjoint, includes constants and separates points, so Stone–Weierstrass gives uniform approximation of \(C(Y)\). Products and sums of coefficients remain in \(B(\mathbb Z)\). Pulling any function of \(C(X)\) back along \(\pi\) gives the assertion about \(H(\mathbb Z)\).

For each \(m\) define \(S_m\) on \(X\) by \(S_m\pi(y)=\pi(c_my)\). This definition is independent of the lift \(y\): for \(m(j)=m\), the pointwise limits of both \(T^{d_j}\pi(y)\) and \(T^{-d_j}\pi(y)\) are \(\pi(c_my)\). The map \(S_m\) is continuous because \(\pi\) is a compact-onto-Hausdorff quotient, and its scalar lift is weakly continuous. Since scalar multiplication preserves \(Y\), \(S_m^r\pi(y)=\pi(c_m^r y)\). When \(c_m^r\le1/2\), each coefficient of \(c_m^ry\) has real part at most \(1/2\). Hence \(S_m^r\) is identically the zero sequence \(\mathbf0\), which therefore belongs to \(X\) and is fixed by the shift. Yet \(S_mx\to x\) for each \(x\), since \(c_m\to1\) on any lift. Finally \(x_0(0)=1/2>0\), so \(X\) is nontrivial. It has no isolated points: the dense orbit would have to contain an isolated point, and uniform rigidity would make it periodic. Its finite orbit could not be dense in a nontrivial system with a fixed point.

## 3. No nontrivial Hilbert-representable factor

Let \(f:X\to E_w\) be the composition of any such factor with its weak Hilbert embedding, and let \(V\) implement the shift. Work over real Hilbert spaces by realification if necessary. Subtract the fixed vector \(f(\mathbf0)\) and write \(z_x=f(x)-f(\mathbf0)\). On the subsequence \(m(j)=m\), both \(V^{d_j}z_x\) and \(V^{-d_j}z_x\) converge weakly to \(z_{S_mx}\). Let \(E_0\) be the norm-closed linear span of the \(z_x\). On their algebraic span, taking these weak limits defines one linear map \(A_m:z_x\mapsto z_{S_mx}\), independent of the expression of a vector as a linear combination, and \(\|A_m\|\le1\) by weak lower semicontinuity of norm. For \(u,v\) in that span, orthogonality gives
\[
   \langle A_mu,v\rangle
   =\lim_j\langle V^{d_j}u,v\rangle
   =\lim_j\langle u,V^{-d_j}v\rangle
   =\langle u,A_mv\rangle .
\]
Hence its continuous extension to \(E_0\) is self-adjoint. Also \(A_m^r z_x=z_{S_m^r x}=0\) for the fixed \(r\) of §2 and all \(x\), so \(A_m^r=0\). A self-adjoint nilpotent operator is zero, by its norm-power identity or the spectral theorem. It follows that \(z_{S_mx}=0\) for every \(m,x\). Continuity, \(S_mx\to x\), and uniqueness of weak limits give \(z_x=0\) for all \(x\). Injectivity of the factor's Hilbert embedding now forces the factor to be a singleton.

In particular \(A(X,x_0)\cap B(\mathbb Z)=\mathbb C\) also directly. If \(b(n)=F(T^n x_0)\) belongs to \(B(\mathbb Z)\) for \(F\in C(X)\), its translates' pointwise orbit closure \(X_b\) is a factor of \(X\) by the observations \(F(T^k x)\). Every \(b\in B(\mathbb Z)\) has the form \(b(n)=\langle W^n v,h\rangle\) for a unitary \(W\) (e.g. use multiplication by the circle coordinate on \(L^2\) of the variation measure). Project \(v\) onto the closed span of \(\{W^k h:k\in\mathbb Z\}\), which commutes with \(W\) and leaves the coefficient unchanged. The translates of the linear test against \(h\) then separate the weak orbit closure of the projected \(v\), so that weak orbit closure is equivariantly homeomorphic to \(X_b\). Thus \(X_b\) is Hilbert representable and the singleton result forces \(b\) constant.

## 4. Compact group quotients and the other two alternatives

**Compact group quotient lemma.** Let \(Z\) be a compact Hilbert-representable dynamical system, and let a compact group \(K\) act jointly continuously on \(Z\) by automorphisms commuting with the given dynamics. Then \(Z/K\) is Hilbert representable.

Take an equivariant weak Hilbert embedding \(\phi\) of \(Z\) into a real Hilbert unit ball (rescale by the bound on its weakly compact image), with orthogonal action \(U\). For \(r\ge1\) define a vector in the Hilbert tensor power by its Riesz integral,
\[
    F_r(z)=\int_K\phi(kz)^{\otimes r}\,dk ,
\]
where \(dk\) is probability Haar. On elementary tensor tests this is the integral of a product of finitely many weak coordinates. These products are jointly continuous in \(k,z\) and their integrals are continuous in \(z\) by compactness of \(K\); density of finite tensors and the uniform bound by one give weak continuity against every tensor test. The scalar integrals define a bounded linear functional on tensor tests, hence the named vector by Riesz. Haar invariance gives constancy on \(K\)-orbits and commutation gives equivariance under \(U^{\otimes r}\).

If two orbits have all moments equal, their orbital probability integrals agree on every polynomial in finite weak coordinates, including constants. This algebra is uniformly dense in the real \(C(Z)\) by Stone–Weierstrass. Two disjoint compact orbits admit a continuous function zero on one and one on the other, contradicting equality of their integrals. Thus
\[
    zK\ \longmapsto\ \bigoplus_{r\ge1}2^{-r} F_r(z)
\]
is an injective weakly continuous equivariant map on the quotient; weak continuity of the sum follows from a uniform tail bound. It is an embedding by compactness. If complex Hilbert spaces are required, complexify the real representation. The lemma does not assume the compact group already acts linearly on the original Hilbert space.

In the definition of group extension used in the cited §1, the base is exactly such an orbit quotient for a compact subgroup of the homeomorphism centralizer (its action on the compact metrizable space is jointly continuous). Thus a group-factor of a Hilbert-representable system is itself Hilbert representable, so the example rules out both 8.1(a) and 8.1(b). For any metrizable recurrent-transitive Hilbert system, the intermediate group-factor of Theorem 3.1 is Hilbert representable by the lemma and still almost one-to-one onto the original system. This proves 8.1(c). This last deduction uses the established Glasner–Weiss structure theorem, not a claim that arbitrary factors preserve Hilbert representability.
