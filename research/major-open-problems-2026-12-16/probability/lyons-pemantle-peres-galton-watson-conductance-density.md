# Absolute continuity of the Galton–Watson conductance

Research manuscript. Independently checked internally; not externally refereed.

An independent finite-mean proof and regularity upgrade to the [earlier unit-bias absolute-continuity result](galton-watson-conductance-absolute-continuity.md), which was also [extended without an offspring moment assumption](galton-watson-conductance-no-moment.md). The new regularity conclusions here and the all-transient-bias companion belong to the same conductance package.

**Theorem.** Let \(T\) be the Galton–Watson tree of a nonconstant offspring law of finite mean \(m>1\). Give every edge unit resistance. Conditional on survival, the effective conductance \(C\) from the root to infinity, the resistance \(1/C\), and the escape probability parameter \(\gamma=C/(1+C)\) all have \(L^2\) Lebesgue densities. If the offspring law is bounded, all three densities are \(C^\infty\) on \(\mathbb R\). On extinction \(C=\gamma=0\); no assertion of unconditional absolute continuity is made when extinction has positive probability. A constant law \(N=b\ge2\) is the necessary deterministic exception and has \(C=b-1\).

This answers [Lyons–Pemantle–Peres (1997), §4, Question 4.1](https://rdlyons.pages.iu.edu/pdf/opentree7.pdf#page=14) for every nonconstant law in its supercritical no-extinction setting, and also under conditioning for laws with extinction. The original §4 explicitly sets \(p_0=0\) after (4.2); the literal question does not repeat nondeterminism, but the deterministic exception is elementary. The same problem is noted by [Aldous–Fill, §13.4](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch13.S4.html) and remains asked in the [October 2025 version on Lyons's page](https://rdlyons.pages.iu.edu/). Prior: [Perlin's 2001 MIT thesis, Chapter 1](https://hdl.handle.net/1721.1/8673) proved bounded density when offspring is bounded and always at least two, as explicitly credited by [Lyons–Peres, *Probability on Trees and Networks*, end of the conductance CDF discussion](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=605). This does not cover even the motivating laws with one or two children, nor unbounded offspring. The continuous Yule-type conductance result in [Curien–Le Gall, final Proposition 6](https://arxiv.org/pdf/1304.7190#page=16) is a different continuum model, as noted in their accompanying remark. Targeted searches for the exact problem and for the conductance/Furstenberg/Fourier mechanism did not locate a broader solution.

## 1. The recursive law is a Furstenberg measure

If extinction has probability \(q>0\), discard every finite descendant tree. Conditional on survival, the remaining tree is Galton–Watson with offspring \(N\) distributed as \(\operatorname{Bin}(D,1-q)\) conditioned to be positive, where \(D\) is original offspring. Indeed, independently mark each child subtree according to survival conditional on the original number of children; conditional on the surviving child identities, their subtrees are independent original trees conditioned to survive. Apply this recursively. The unconditional chance of a positive thinning is \(1-q\), so \(\mathbb EN=\mathbb ED=m\). If \(0<q<1\), any original offspring value \(d\ge2\) of positive probability gives positive probabilities of both one and two in the thinned law; if \(q=0\), no thinning is needed. Removing finite hanging trees does not change resistance to infinity: every finite-energy unit flow to infinity must be zero on such a hanging tree by conservation and induction inward from its leaves, and any flow on the remaining tree extends by zero. Work henceforth on the tree with no leaves.

The conductance is positive almost surely. The equal-splitting flow from the root has expected sum of squared edge currents at depth \(n\) equal to \((\mathbb E[1/N])^n\), by conditional independence of the next generation; this is summable since \(\mathbb P(N\ge2)>0\). It has finite energy almost surely, and the unit-flow characterization of resistance proves positivity. The conductance is finite since the root degree is finite. The series–parallel rule gives
\[
 C\stackrel d=\sum_{i=1}^N X_i,\qquad
 X\stackrel d=F\left(\sum_{i=1}^N X_i\right),\qquad
 F(u)=\frac{u}{1+u},\qquad X=\gamma,
\]
with \(N\) independent of iid \(X_i\) of law \(\mu\); \(X\in(0,1)\). The law \(\mu\) is not a point mass: if \(X=c>0\) almost surely then \(c=F(Nc)\) forces \(N\) constant.

Write \(S=\sum_{i=2}^N X_i\), using zero for an empty sum. Then \(S\) is independent of \(X_1\) and is nonconstant: on a positive probability event \(N=k\ge2\), its variance is \((k-1)\operatorname{Var}(X)>0\). The map \(x\mapsto F(x+s)\) is the projective action in the chart \([x:1]\) of the matrix
\[
 A_s=\begin{pmatrix}1&s\\1&1+s\end{pmatrix}\in\operatorname{SL}_2(\mathbb R).
\]
Thus \(\mu\), viewed on \(\mathbb P^1(\mathbb R)\), is stationary under the distribution of \(A_S\). This matrix law has a finite exponential moment in the log norm: \(\|A_S\|+\|A_S^{-1}\|\le C_0(1+S)\le C_0(1+N)\) for a fixed matrix norm. It is Zariski dense. Indeed, if \(s\ne s'\) lie in the support of \(S\), then \(A_s^{-1}A_{s'}\) is the upper unipotent \(U_{s'-s}\). Its powers force the Zariski closure of the generated group to contain the entire one-parameter \(U\) (a polynomial vanishing on all integer multiples of a nonzero parameter vanishes identically). It also contains \(A_s U A_s^{-1}\). The two Lie generators are \(E=\bigl(\begin{smallmatrix}0&1\\0&0\end{smallmatrix}\bigr)\) and \(A_sEA_s^{-1}=\bigl(\begin{smallmatrix}-1&1\\-1&1\end{smallmatrix}\bigr)\); together with their commutator they span \(\mathfrak{sl}_2(\mathbb R)\). A closed subgroup with full Lie algebra contains the identity component, and \(\operatorname{SL}_2(\mathbb R)\) is connected.

Apply [Jialun Li, *Fourier decay, Renewal theorem and Spectral gaps for random walks on split semisimple Lie groups*, Ann. Sci. Éc. Norm. Supér. (2022), Theorem 1.5](https://arxiv.org/pdf/1811.06484#page=4). Use a smooth amplitude equal to one on \([0,1]\) and supported in a slightly larger compact subinterval of the affine chart, and a smooth global real phase equal to the affine coordinate \(x\) on this support. Its derivative in projective angle is bounded away from zero there; its \(C^2\) norm and the amplitude's Hölder norm are fixed. Li's theorem therefore gives, for some \(\beta>0\),
\[
 |\widehat\mu(\xi)|\le C_1(1+|\xi|)^{-\beta},\qquad \xi\in\mathbb R.
 \tag{1}
\]
This use of the phase theorem, rather than just its circle Fourier coefficient corollary, is important because the next step adds variables in affine coordinates. No absolute continuity is assumed in this step.

## 2. First-branch decomposition and energy bootstrap

Put \(p_k=\mathbb P(N=k)\); \(p_1<1\). Follow the initial unary chain until its first split. With \(\ell\) unary vertices and then \(k\ge2\) children, the probability is \(p_1^\ell p_k\), and the \(k\) child laws at the split are independent copies of \(\mu\). Iterating \(F\) exactly \(\ell+1\) times gives the following identity of probability measures:
\[
 \mu=\sum_{\ell\ge0}\sum_{k\ge2}p_1^\ell p_k\,(F_\ell)_\#(\mu^{*k}),
 \qquad F_\ell(u)=\frac{u}{1+(\ell+1)u}.
 \tag{2}
\]
For \(p_1=0\) only the \(\ell=0\) term is present. Each \(\mu^{*k}\) has support in \([0,k]\), where
\[
 |F_\ell(u)-F_\ell(v)|
 \ge \frac{|u-v|}{[1+(\ell+1)k]^2}.
 \tag{3}
\]

For \(0<\eta<1\) use the Riesz-energy norm of a finite positive measure \(\sigma\),
\[
 \|\sigma\|_\eta^2
 =\iint |u-v|^{-\eta}\,d\sigma(u)d\sigma(v)
 =c_\eta\int_{\mathbb R}|\widehat\sigma(\xi)|^2|\xi|^{\eta-1}\,d\xi .
\]
The usual Fourier identity holds also with infinite energy, by regularization of the Riesz kernel. Its square root is subadditive by the weighted Fourier \(L^2\) triangle inequality. For countable positive mixtures use finite partial sums and Fatou on the pointwise convergent Fourier transforms. From (1), \(\|\mu\|_\eta<\infty\) at any \(0<\eta<\min(1,2\beta)\). If the norm is finite at some \(\eta\), and \(\eta\le\eta'<1\) with \(\eta'-\eta\le2\beta\), then
\[
 \sup_{k\ge2}\|\mu^{*k}\|_{\eta'}<\infty.
\]
Indeed for \(|\xi|\ge1\), use \(|\widehat\mu|^{2k}\le|\widehat\mu|^2 C_1^2(1+|\xi|)^{-2\beta}\), using \(|\widehat\mu|\le1\); for \(|\xi|<1\) use the integrable weight alone. By (3) the pushforward energy **norm** at exponent \(\eta'\) costs at most \([1+(\ell+1)k]^{\eta'}\). Its weighted sum in (2) is finite since
\[
 \sum_{\ell\ge0}\sum_{k\ge2}p_1^\ell p_k [1+(\ell+1)k]<\infty
\]
by the geometric series and the finite first offspring moment. Consequently \(\|\mu\|_{\eta'}<\infty\). Finite steps of size at most \(\beta\) now give finite energy at some \(\eta<1\) with \(\eta+2\beta\ge1\).

At this exponent the same Fourier bound gives \(\sup_{k\ge2}\|\widehat{\mu^{*k}}\|_{L^2(\mathbb R)}<\infty\), since \(-2\beta\le\eta-1\) at high frequencies. Plancherel gives densities \(g_k\) with uniformly bounded \(L^2\) norm. Under \(F_\ell\) this norm costs at most \(1+(\ell+1)k\), by the change-of-variables identity
\[
 \|(F_\ell)_\# g_k\|_2^2
 =\int_{0}^k \frac{|g_k(u)|^2}{F_\ell'(u)}\,du,\qquad
 F_\ell'(u)=[1+(\ell+1)u]^{-2}.
\]
The finite weighted sum just proved in (2) therefore gives an \(L^2\) density for \(X\). Both \(x\mapsto x/(1-x)=C\) and \(x\mapsto (1-x)/x=1/C\) on \(0<x<1\) have derivative of absolute value at least one. Their pushforward \(L^2\) bounds follow by the same density change of variables.

## 3. Bounded offspring: smoothness

Suppose \(N\le M\). If the density of \(\mu\) is in \(H^a(\mathbb R)\) for \(a\ge0\), then (1), using one of the two convolution factors exactly as above, gives uniformly bounded \(H^{a+\beta}\) norms for the densities of \(\mu^{*k}\), \(2\le k\le M\). We detail why the pushforwards in (2) preserve this regularity with at most polynomial cost in \(\ell\). Write \(b=\ell+1\). Multiply an input \(g\) by smooth cutoffs equal to one on \([0,M]\) and supported in \((-1/(2b),M+1)\), obtained by multiplying a fixed right cutoff by a fixed left cutoff rescaled by \(b\). Then push forward on that interval by \(F_\ell\) and extend by zero outside its image. This defines a linear operator agreeing with the desired pushforward for inputs supported on \([0,M]\). For smooth inputs each \(x\)-derivative of the output at \(x=F_\ell(u)\) is obtained by applying \(\big((1+bu)^2\partial_u\big)^j\) to \((1+bu)^2\) times the cutoff input. On the cutoff support \(1/2\le1+bu\le 1+b(M+1)\); the cutoff derivatives and all these coefficients are bounded by powers of \(b\), and \(dx=(1+bu)^{-2}du\). Thus the operator norm on each integer \(H^j\) is bounded by a polynomial in \(b\) depending only on \(j,M\), first on smooth inputs and then by density. Hilbert Sobolev interpolation gives the same type of bound at each nonnegative real order. The geometric weights \(p_1^\ell\) sum against every such polynomial, so (2) bootstraps \(H^a\) to \(H^{a+\beta}\). Start at \(H^0=L^2\). Sobolev embedding gives the \(C^\infty\) version of the density on \(\mathbb R\).

Here \(C\le M\), hence \(X\le M/(1+M)<1\). The two smooth density changes of variables give smooth densities for \(C\) and \(1/C\) on the positive half-line, and their zero extensions are smooth on all of \(\mathbb R\): \(C\) uses the already smooth zero-extended density of \(X\) through \(x=0\), whereas \(1/C\ge1/M\). No such global smoothness is asserted for arbitrary unbounded offspring.
