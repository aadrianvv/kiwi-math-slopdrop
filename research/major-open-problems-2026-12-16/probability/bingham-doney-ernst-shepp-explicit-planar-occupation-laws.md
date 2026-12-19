# Explicit convergent transforms and certified laws for Brownian angular occupation
Research draft for independent mathematical and priority review. One Bingham–Doney/Ernst–Shepp package. "Explicit" here means evaluated series, with known finite matrix entries and certified truncation/inversion; no elementary or single-special-function expression is claimed.

## 1. Statements and original scope
Let \(B\) be standard planar Brownian motion from zero and let \(C_1,\ldots,C_q\) be a partition into finitely many angular sectors, or finite unions of such sectors, with ray boundaries assigned arbitrarily. Write
\[
T_j=\int_0^1{\bf1}_{C_j}(B_t)\,dt.
\]
We give the joint entire transform of \((T_j)\) as an absolutely convergent, geometrically compressible series of finite matrix products. All matrix entries are finite sums of factorials, half-integer gamma values and endpoint trigonometric functions. We give an explicit error on every truncated transform, a separate convergent Stieltjes formula at every positive pair of parameters, and certified two-sided CDF brackets at every threshold for the occupation of any one sector union. In particular these give the first-quadrant law of Bingham–Doney (1988), the opposite-quadrants law of Ernst–Shepp (2017), and Ernst–Shepp §3, item 3 for general angular intervals. The joint four-quadrant law also follows. There is no numerical PDE, unspecified spectral datum, implicit pasting problem, or unevaluated multivariate integral in any formula.

For sources and scope: Bingham–Doney, [J. Appl. Probab. 25 (1988), 120–131](https://doi.org/10.2307/3214239), raised the explicit-law problem on p. 121 as quoted in the introduction of [Ernst–Shepp's author text](https://arxiv.org/pdf/1602.07605#page=1). Ernst–Shepp [J. Appl. Probab. 54 (2017), 337–342](https://doi.org/10.1017/jpr.2016.104), §§2.1, 2.3.2 and [§3, item 3](https://arxiv.org/pdf/1602.07605#page=8), seek \(E(\alpha+\lambda T)^{-1}\) for \(T=\operatorname{Leb}\{t\in[0,1]:B_t^{(1)}B_t^{(2)}>0\}\); their Helmholtz matching stops at equation (23), with an unknown transformed measure. Desbois [J. Phys. A 40 (2007), 2251–2262](https://doi.org/10.1088/1751-8113/40/10/002) supplies a moment-computation scheme, evaluates wedge moments through three and the quadrant fourth, and computes orthant second moments; Zhou's [2008 correction](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E6AC80BCCB1156BC891D14D92A772838/S0021900200005088a.pdf/div-class-title-correction-to-bingham-and-doney-1988-div.pdf) confirms the corrected third moment. [Meyre–Werner](https://doi.org/10.1007/BF01200504) and [Bass–Burdzy](https://digital.lib.washington.edu/researchworks/bitstream/1773/2192/1/paper56.pdf#page=1) give endpoint results, not the distribution functions. The sampling-to-moment identity itself is classical: [Aurzada–Döring–Pitters, Ann. Inst. H. Poincaré Probab. Statist. 62 (2026), 1622–1638, Introduction and Proposition 1](https://arxiv.org/pdf/2406.09886#page=2) give it and explicitly distinguish the open planar cone and hourglass questions. Our added step is analytic evaluation by stationary OU resolvents, including operator-norm truncation and stable inversion. Targeted searches for the two exact laws, Hermite and OU computation, the named papers, and more recent follow-ups did not identify this evaluation. This does not claim endpoint density equivalents, a beta form, or a stronger interpretation of "closed form."

## 2. Finite explicit matrix entries and all powers
Let \(b\) be any complex step function of angle, constant \(b_\nu\) on intervals with endpoints \(\theta_\nu\). Put \(X_b=\int_0^1b(\arg B_t)\,dt\) and \(L=\max_\nu |b_\nu|\). In particular \(\sum_j z_jT_j=X_b\) for the corresponding complex coefficients. The a.e. existence of the angle is enough: at deterministic \(t>0\) the Gaussian density charges neither the origin nor any ray, so the exceptional set of times is null a.s.

Write \(\gamma\) for the standard Gaussian probability on \(\mathbb R^2\), \(h_\ell(x)=\sqrt{\ell!}\sum_{a=0}^{\lfloor\ell/2\rfloor}(-1)^a x^{\ell-2a}/(2^aa!(\ell-2a)!)\) for its normalized one-dimensional probabilists' Hermites, and \(h_{\mathbf k}(x)=h_{k_1}(x_1)h_{k_2}(x_2)\). For \(M\ge0\), use all \(|\mathbf k|\le M\) and let \(e\) be the constant coordinate. Define
\[
Q_M(b)_{\mathbf k,\mathbf l}=\int h_{\mathbf k}h_{\mathbf l}b(\arg x)\,d\gamma(x),
\qquad (D_j)_{\mathbf k,\mathbf k}=\frac{2j}{2j+|\mathbf k|}.
\]
The first formula is evaluated as follows, not used as an integration prescription. Expand the two Hermite polynomials in each component and substitute for each \(x_1^p x_2^q\) the number
\[
\frac{2^{(p+q)/2}\Gamma(1+(p+q)/2)}{2\pi\,2^{p+q}i^q}
\sum_\nu b_\nu\sum_{a=0}^p\sum_{c=0}^q
\binom pa\binom qc(-1)^c
J_{p+q-2a-2c}(\theta_{\nu-1},\theta_\nu), \tag{1}
\]
where \(J_0(u,v)=v-u\) and \(J_m(u,v)=(e^{imv}-e^{imu})/(im)\) for \(m\ne0\). This is just the exact radial integral and the finite Laurent expansions of the two trigonometric powers. In the named quadrant cases the endpoints are multiples of \(\pi/2\). The dimension of \(Q_M\) is \((M+1)(M+2)/2\).

Starting at \(v_0=e\), compute \(v_n=D_nQ_M(b)v_{n-1}\) and \(m_{n,M}(b)=e^*v_n\). Then for all integers \(n\ge0\),
\[
\left|E X_b^n-m_{n,M}(b)\right|\ \le\ L^n\frac{n(n-1)}{M+1}, \tag{2}
\]
interpreted as zero at \(n=0,1\). This is a fixed-dimensional explicit recurrence for the first \(N\) powers, with no increase in matrix size from one power to the next.

For the proof use \(Y_s=e^{s/2}B_{e^{-s}}\), \(s\ge0\). Its covariance per coordinate is \(e^{-|s-t|/2}\), with standard margins and independent coordinates. The Gaussian conditional law at lag \(u\) is therefore \(e^{-u/2}x+\sqrt{1-e^{-u}}G\) with \(G\sim\gamma\), and the covariance also gives its Markov property. Change variables to express \(X_b=\int_0^\infty e^{-s}b(\arg Y_s)\,ds\). Order \(n\) integration times and let their successive gaps, starting at zero, be \(u_0,\ldots,u_{n-1}\). The factor \(n!e^{-\sum_i s_i}\) is exactly the product of exponential densities of rates \(n,n-1,\ldots,1\) in the gaps. Stationarity removes the first one; the following transitions are \(R_j=\int_0^\infty j e^{-ju}P_u\,du\) for \(j=n-1,\ldots,1\), where \(P_u\) is the conditional OU transition. With multiplication by \(b\) denoted \(Q\), this gives
\[
E X_b^n=\langle 1,Q R_{n-1}Q R_{n-2}\cdots Q R_1 Q 1\rangle. \tag{3}
\]
Here the complex \(L^2(\gamma)\) inner product is antilinear in its first argument. The order-statistics step is equivalently the negative logarithms of independent uniform observations, whose ordered exponential gaps have the same rates.

Each \(P_u\) is diagonal on the orthonormal Hermite basis with eigenvalue \(e^{-u|\mathbf k|/2}\) (immediate from its Gaussian conditional law and the Hermite generating function). Thus \(R_j\) is diagonal with entries \(2j/(2j+|\mathbf k|)\). With \(\Pi_M\) the degree projection, \(R_j^{[M]}=\Pi_M R_j\Pi_M\) and \(R_j\) are contractions and
\[
\|R_j-R_j^{[M]}\|=\frac{2j}{2j+M+1}\le\frac{2j}{M+1}.
\]
Replace the \(n-1\) resolvents in (3) and telescope. Every multiplication has norm at most \(L\), so the total error is at most \(L^n(2/(M+1))\sum_{j=1}^{n-1}j\), proving (2). In the compressed expression \(Q\) can be compressed between its neighboring projections, including the constant vectors at the ends. Since \(D_n e=e\), it coincides with \(m_{n,M}(b)\).

## 3. Entire and Stieltjes transforms, with uniform errors
The exact entire joint transform is \(E e^{X_b}=\sum_{n\ge0}E X_b^n/n!\). Its explicit approximant \(\sum_{n=0}^N m_{n,M}(b)/n!\) differs by at most
\[
e^L\frac{L^{N+1}}{(N+1)!}+\frac{L^2e^L}{M+1}. \tag{4}
\]
Uniformity over \(b\) with bounded coefficient norm gives locally uniform convergence on the whole space of complex transform arguments. If a single explicit series is preferred to two truncation indices, use the telescoping expansion \(EX_b^n=m_{n,1}(b)+\sum_{\ell\ge1}[m_{n,2^\ell}(b)-m_{n,2^{\ell-1}}(b)]\): (2) bounds the summand by \(O(L^n n^2 2^{-\ell})\), so the resulting double series is absolutely convergent.

For \(T\) occupation of a given sector union \(C\), set \(b_C=1-2{\bf1}_C\). For \(\alpha>0,\lambda\ge0\), put \(a=\alpha+\lambda/2\) and \(r=\lambda/(2\alpha+\lambda)\). Then
\[
E\frac{1}{\alpha+\lambda T}=\frac1a\sum_{n=0}^\infty r^n E(1-2T)^n. \tag{5}
\]
Replace the first \(N+1\) moments by \(m_{n,M}(b_C)\). The resulting explicit truncation error is at most
\[
\frac1a\left[\frac{r^{N+1}}{1-r}+\frac{2r^2}{(M+1)(1-r)^3}\right]. \tag{6}
\]
Indeed \(1-2T\in[-1,1]\), so (5) is a uniformly convergent scalar geometric expansion; (2) gives the second term in (6). The same statement with moduli applies to complex \(\lambda\) with \(\operatorname{Re}\lambda>-\alpha\). For opposite quadrants this directly evaluates Ernst–Shepp (3), by the same Brownian scaling identity used there. Odd powers in (5) vanish for opposite quadrants by reflection of one coordinate.

As elementary checks at order two, put \(Z=\int_0^1\operatorname{sgn}B_t^{(1)}\operatorname{sgn}B_t^{(2)}dt\). For a coordinate, signs at \(s<t\) have correlation \((2/\pi)\arcsin\sqrt{s/t}\), by the uniform angle of a standard Gaussian pair. Consequently \(EZ^2=(4/\pi^2)\int_0^1(\arcsin\sqrt u)^2du=1/2-2/\pi^2\). Thus the opposite-pair \(T=(1+Z)/2\) has \(ET^2=3/8-1/(2\pi^2)\). For the first quadrant \(T_Q=(1+\int_0^1\operatorname{sgn}B_t^{(1)}dt+\int_0^1\operatorname{sgn}B_t^{(2)}dt+Z)/4\); the three centered terms have zero cross-covariance by coordinate reflections, and the coordinate sign integrals have variance \(1/2\). This recovers \(ET_Q^2=5/32-1/(8\pi^2)\).

## 4. Certified CDF, avoiding unstable conversion of moments
Let \(0<\gamma(C)<1\) and \(K|T\sim\operatorname{Bin}(N,T)\). For \(b_z=1+(z-1){\bf1}_C\), its exact probability generating polynomial is
\[
G_N(z)=E z^K=E(1-T+zT)^N.
\]
Evaluate \(G_{N,M}(z)=m_{N,M}(b_z)\) from (1), (2). It too has degree at most \(N\), and (2) gives the uniform bound
\[
|G_N(z)-G_{N,M}(z)|\le \varepsilon_{N,M}:=N(N-1)/(M+1)\qquad (|z|=1).
\]
Obtain its coefficients by the discrete Fourier transform of its values at the \(N+1\) roots of unity. Let \(F_{N,M}(y)\) sum coefficients from zero to \(k=\lfloor Ny\rfloor\), using 0 for \(y<0\) and 1 for \(y\ge1\). For \(0\le y<1\), the difference from \(\Pr(K/N\le y)\) is at most
\[
E_{N,M}=\left(1+H_{\lfloor(N+1)/2\rfloor}\right)\varepsilon_{N,M}, \tag{7}
\]
where \(H_m=\sum_{j=1}^m1/j\). In fact the Fourier inversion uses the multiplier \(\sum_{j=0}^k z^{-j}\); at \(z=1\) its contribution divided by \(N+1\) is at most 1, and summing the other moduli uses \(\big|\sum_{j=0}^k e^{-2\pi i j\ell/(N+1)}\big|\le1/|\sin(\pi\ell/(N+1))|\). The lower bound \(2\min(\ell,N+1-\ell)/(N+1)\) on that sine gives (7). No exponentially large monomial-to-Bernstein coefficients are needed. All arithmetic in each approximant is finite; one may add certified roundoff intervals to the displayed truncation margins.

For each \(h>0\), conditional binomial Hoeffding yields the two bracket endpoints
\[
F_{N,M}(x-h)-E_{N,M}-e^{-2Nh^2}
\ \le\ \Pr(T\le x)\ \le\
F_{N,M}(x+h)+E_{N,M}+e^{-2Nh^2}. \tag{8}
\]
Here the left miss has \(T>x\) and \(K/N\le x-h\), and the right miss has \(T\le x\) and \(K/N>x+h\). The bracket can be clamped to \([0,1]\). For instance \(M=N^4\), \(h=N^{-1/4}\) give widths tending to zero (see below); forward transform bounds and inversion are thus fully certified. The joint law is already uniquely determined by the entire transform; if joint rectangular brackets are desired, evaluate \(E(\sum_j z_jT_j)^N\) on a product grid of \(N+1\) roots per coordinate and use multinomial sampling in place of binomial sampling. Each coordinate has the same Hoeffding error, so a union bound and the product of the geometric-sum bounds in (7) suffice.

For completeness \(T\) has a Lebesgue density, with an elementary quantitative CDF modulus in the interior. Set \(A_t=\int_0^t{\bf1}_C(B_u)du\) and choose \(V\) uniform on \([1,2]\), independent of the path. By Brownian scaling \(A_V/V\) has law \(T\). Almost surely \(0<A_t<t\) for every \(t>0\): both interiors are visited before every positive time since the germ event for each has probability at least its strictly positive angle fraction (test time \(t/2\)) and hence probability 1 by the Brownian zero-one law. At each such visit continuity guarantees positive occupation. The times on the boundary rays have measure zero by Fubini. Away from the rays the path is locally on one fixed side. On each component interval of those times, \(A_t/t\) is smooth with derivative \(-A_t/t^2\) on the outside and \((1-A_t/t)/t\) inside. These derivatives are nonzero and the intervals are countable. Conditional on the path, the law from uniform \(V\) is therefore absolutely continuous; averaging gives the claim.

Here is also a deterministic convergence modulus for (8) at any interior threshold. Suppose \(x\in[a,1-a]\), \(0<a\le1/2\), and \(0<\eta\le a/2\). Divide \([1,2]\) into \(m\) equal windows. If the starting position has distance from the finite set of full boundary lines exceeding the maximal displacement in that window, its side is constant there. If there are \(J\) such lines, the probability a window is bad is at most \(4J/\sqrt{\pi m}\): its starting position is a Gaussian at time \(\ge1\), independent of subsequent increments, and the expected maximum displacement is at most \(2\sqrt{2/m}\) by Doob. A good window contributes at most \(8\eta/a\) to time spent with \(|A_t/t-x|\le\eta\), since the ratio is monotone and has speed at least \(a/4\) on that band. Thus
\[
\Pr(|T-x|\le\eta)\le\frac{8m\eta}{a}+\frac{4J}{\sqrt{\pi m}}. \tag{9}
\]
Take \(m=\lceil\eta^{-2/3}\rceil\). The difference of the exact shifted binomial CDF values in (8) is at most \(\Pr(|T-x|\le2h)+2e^{-2Nh^2}\), so (7)–(9) bound the computed bracket width nonasymptotically. At \(x=0,1\) the CDF is exactly 0,1 by the positivity result.

An explicit density in \(L^1(0,1)\), if preferred, is the limit of polynomials \((N+1)\sum_{j=0}^N[z^j]G_{N,M}(z)\binom Nj x^j(1-x)^{N-j}\) with \(M=N^4\). For the exact coefficients this is the positive symmetric integral kernel \((N+1)\sum_j p_{Nj}(x)p_{Nj}(t)\) applied to the density, where \(p_{Nj}(x)=\binom Nj x^j(1-x)^{N-j}\). It integrates to one in each variable and approximates the identity on continuous functions uniformly: at fixed \(x\), choose \(j\sim\operatorname{Bin}(N,x)\) and then \(t\sim\operatorname{Beta}(j+1,N-j+1)\); the squared displacement from \(x\) is \(O(1/N)\) uniformly. Density of continuous functions and \(L^1\) contraction give \(L^1\) convergence. The explicit approximate coefficients add at most \(\sqrt{N+1}\varepsilon_{N,M}\) in \(L^1\), by Parseval on the unit circle and the \(L^1\) norm of each beta density. No absolute \(L^1\) rate for the density itself is asserted.