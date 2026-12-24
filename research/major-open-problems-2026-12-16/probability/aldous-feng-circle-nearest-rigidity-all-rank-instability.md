# Aldous–Feng circle maps: nearest fixed laws and weak Haar instability in every rank

Research proof, 19 December 2026.

[Aldous–Feng, *ALEA* 21 (2024), 1407–1416, §1](https://alea.impa.br/articles/v21/21-53.pdf#page=2) ask for full-support fixed laws and the behavior of iterating their sampling maps. The circle is the subject of [Aldous–Cruz–Feng, §8.1 (26 March 2024)](https://arxiv.org/pdf/2403.18153#page=24): they note the uniform fixed law and interpret the four simulated ranks at sample size four as its instability. We prove instability in the weak probability topology for **every** rank and sample size at least three. In a separate direction we classify all full-support nearest-rule fixed laws for every such sample size, with a sharp quantitative inequality that applies to all measures. The parallel two-sample circle classification is [already in this project](aldous-feng-circle-two-sample-fixed-laws.md); the original paper's Theorem 4.1 also already identifies the two rank fixed-point sets on every compact metric space when the sample size is two. The present results do not classify proper supports, arbitrary full-support farthest/middle ranks, or eventual iterate limits. A targeted search did not locate either result in the primary literature.

Let \(\mathbb T=\mathbb R/\mathbb Z\) with shorter-arc distance \(d\) and Haar probability \(m\). At the state \(x\), sample \(k\) independent points of law \(\mu\), jump to the \(j\)-th nearest, and order tied indices uniformly. Denote the transition by \(P^{j,k}_\mu\) and its unique stationary law by \(\pi_{j,k}(\mu)\), as in the source's Theorem 2.1. Chord distance gives exactly the same maps.

**Theorem A (global nearest rigidity).** For \(k\ge3\), \(m\) is the only full-support fixed probability of \(\pi_{1,k}\). No density or atomlessness is required. In fact, for independent \(X_0,\dots,X_{k-1}\) of any law \(\mu\), there is \(c_k>0\) such that
\[
 \frac1{2k}-\mathbb E\min_{1\le i<k}d(X_0,X_i)\ \ge\ c_k W_1(\mu,m)^2. \tag{1}
\]
The power two cannot be decreased, even for smooth everywhere positive densities. If additionally \(\mu\ge b\,m\) with \(b>0\), its left side is at most \((2kb)^{-1}\|\mu P_\mu^{1,k}-\mu\|_{\rm TV}\), with total variation the mass of the absolute signed measure. A half-turn-invariant full-support law fixed by \(\pi_{k,k}\) is also necessarily \(m\).

**Theorem B (all-rank instability).** For every \(k\ge3\) and \(1\le j\le k\), \(m\) is a weakly unstable fixed point of \(\pi_{j,k}\). More precisely there are \(n\ge1\) and \(\varepsilon_0>0\), depending on the rule, and positive smooth densities \(f_T\to1\) in every \(C^s\), such that
\[
 \left|\int e^{-2\pi inx}\,d\pi_{j,k}^{\,T}(f_Tm)(x)\right|\ \ge\ \varepsilon_0
\]
for all sufficiently large integers \(T\). The precise multiplier on a nonconstant Fourier mode is (6) below. Every mode is expanding for the nearest rank; the farthest rank expands every even mode and contracts every odd one; each intermediate rank has both expanding and contracting modes. No individual nonconstant Fourier mode is neutral when \(k\ge3\), although the multipliers tend to one.

## 1. Nearest-neighbor energy on the circle

Represent an arbitrary \(\mu\) by an increasing quantile lift \(Q:\mathbb R\to\mathbb R\), \(Q(u+1)=Q(u)+1\). This is obtained by the usual generalized quantile on a half-open representative circle, with arbitrary consistent definitions at integer arguments. Thus \(Q(U)\bmod1\) has law \(\mu\) for uniform \(U\), and \(g(u)=Q(u)-u\) is bounded and periodic. The same representation includes jumps and flat portions. Given a tagged uniform \(U\), let \(a\) be the first clockwise index gap to the other \(k-1\) independent uniforms and \(b\) the first counterclockwise index gap. These depend on the independent relative positions modulo one, so they are independent of \(U\), and have joint density
\[
 (k-1)(k-2)(1-a-b)^{k-3}\quad (a,b>0,\quad a+b<1).
\]
This follows from the minimum and maximum of \(k-1\) uniforms on \([0,1]\). Monotonicity of \(Q\) shows that the physical nearest distance is
\(\min\{Q(U+a)-Q(U),\,Q(U)-Q(U-b)\}\): the first point in each circular order minimizes its directed arc length, and the shorter-arc distance minimizes over the two directions. Duplicates cause no exception because a directed gap of zero already gives distance zero. The two physical gaps have means \(a,b\) by periodicity of \(g\).

Write the conditional gap deficit as
\[
 e(a,b)=\min(a,b)-
       \int_0^1\min\{Q(u+a)-Q(u),Q(u)-Q(u-b)\}\,du\ \ge0.               \tag{2}
\]
The inequality follows by taking the smaller of the two gap means. Under \(m\), one has \(\mathbb P(\min_i d(X_0,X_i)>v)=(1-2v)^{k-1}\) for \(0\le v\le1/2\); hence the left side in (1), denoted by \(D_k(\mu)\), is exactly the integral of \(e(a,b)\) against the displayed density.

At \(a=b\) the two means coincide and
\[
 e(a,a)=\tfrac12\|g(\cdot+a)+g(\cdot-a)-2g\|_{L^1(m)}.
\]
Moreover \(e(a,b)\) is 2-Lipschitz in \(b\) at fixed \(a\). Indeed the first minimum's change is at most \(|b-b'|\), and the second's change is at most the integral of \(|Q(u-b)-Q(u-b')|\), also \(|b-b'|\) by monotonicity and the means. For \(a\in(0,1/4)\) take \(a\le b\le a+e(a,a)/4\); here \(e(a,b)\ge e(a,a)/2\), and \(e(a,a)\le a\) gives \(a+b\le9/16\). The density in this strip is bounded below by a positive \(k\)-dependent constant. Consequently
\[
 D_k(\mu)\ge c_k'\int_0^{1/4}e(a,a)^2\,da.                              \tag{3}
\]

Let \(A\) be convolution with the uniform probability on \([-1/4,1/4]\) on \(\mathbb T\). By the second-difference expression and Cauchy–Schwarz, \(\|g-Ag\|_1\le4\int_0^{1/4}e(a,a)\,da\le C_k\sqrt{D_k(\mu)}\). The third convolution power has a continuous density strictly positive everywhere: on the real line the sum of three uniforms has positive density in \((-3/4,3/4)\), including the compact interval \([-1/2,1/2]\), which represents the circle. Thus for \(\bar g=\int g\,dm\) and some constant \(\eta>0\), \(\|A^3(g-\bar g)\|_1\le(1-\eta)\|g-\bar g\|_1\). The telescoping identity gives \(\|g-A^3g\|_1\le3\|g-Ag\|_1\). Combining yields \(\|g-\bar g\|_1\le C_k'\sqrt{D_k(\mu)}\). Coupling \(Q(U)\bmod1\) with \((U+\bar g)\bmod1\) now proves (1).

For sharpness let \(Q_\epsilon(u)=u+\epsilon\sin(2\pi u)\) for small nonzero \(\epsilon\). It is a smooth increasing circle lift. The two shifted gaps in (2) differ from \(a,b\) by at most \(2|\epsilon|\) each. If \(|a-b|>4|\epsilon|\), their order is fixed, so \(e(a,b)=0\), and everywhere \(e(a,b)\le 2|\epsilon|\). The gap density is bounded, so \(D_k(\mu_\epsilon)=O_k(\epsilon^2)\). The periodic Lipschitz test with \(\varphi'(u)=\sin(2\pi u)\) and Taylor expansion gives \(\int\varphi\,d(\mu_\epsilon-m)=\epsilon/2+O(\epsilon^2)\). It follows that \(W_1(\mu_\epsilon,m)\gtrsim|\epsilon|\).

## 2. The fixed-point consequence, including atoms

For a deterministic candidate \(y\), let \(p_\mu(y)\) be its probability of winning the nearest choice against \(k-1\) independent \(\mu\) competitors when the current point has law \(\mu\), including fair tie-breaking among indices. Exchangeability gives
\[
 \mu P_\mu^{1,k}(dy)=k p_\mu(y)\,\mu(dy).
\]
For \(m\)-almost every \(y\), there is zero probability that its distance from the current point equals that of any competitor: each fixed current-competitor pair has at most two such \(y\), so use Fubini. At each such \(y\), dominated convergence proves continuity of \(p_\mu\) at \(y\), because the nearest-choice indicator or fractional tie weight is locally constant at \(y\) on every strict comparison. If \(\mu\) is stationary and has full support, the identity \(kp_\mu=1\) holds on a dense set, hence at all these continuity points. On the other hand, testing with an independent Haar candidate, its distance to each fixed current point is uniform on \([0,1/2]\), and ties with the finite competitor distances have probability zero. Therefore
\[
 \int kp_\mu(y)\,dm(y)=2k\,\mathbb E\min_{1\le i<k}d(X_0,X_i)
                     =1-2kD_k(\mu).                                  \tag{4}
\]
Stationarity of a full-support law implies \(D_k(\mu)=0\), so (1) gives \(\mu=m\); Haar is stationary by rotation equivariance and uniqueness. If \(\mu\ge b m\), bounding the absolute integral of \(1-kp_\mu\) by its \(L^1(\mu)\) norm divided by \(b\) proves the stated residual estimate. For the half-turn assertion, changing the current point to its antipode reverses every distance order, because \(d(x+1/2,y)=1/2-d(x,y)\). Hence the farthest and nearest one-step outputs starting from a half-turn-invariant \(\mu\) coincide, including ties. This proves Theorem A.

## 3. Exact stationary-map derivative

Fix \(j,k\) and put
\[
 K(u)=k\binom{k-1}{j-1}u^{j-1}(1-u)^{k-j},\qquad
 a_n=\int_0^1 K(u)\cos(\pi n u)\,du .
\]
In this section write \(f\) for the candidate density and \(w\) for the current density, both relative to \(m\). For positive continuous \(f\), ties have probability zero, and conditional binomial ranking gives the output density
\[
 (\mathcal P_f w)(y)
    =f(y)\int_{-1/2}^{1/2} w(y+t)\,
      K\!\left(\int_{-|t|}^{|t|} f(y+t+z)\,dz\right)\,dt.                \tag{5}
\]
Take the real Sobolev space \(H^1(\mathbb T)\); it embeds into continuous functions and is an algebra. Translation is an isometry, and the affine arc integral has operator norm at most \(2|t|\) on this space. Since \(K\) is a polynomial, (5) depends analytically on \(f\) in bounded-operator norm on \(H^1\). Near \(f=1\) in the affine mean-one space all \(f\) are positive. Each \(\mathcal P_f\) preserves the integral, so acts on the closed mean-zero space. At \(f=1\) it is convolution with \(K(2|t|)\), whose multipliers there are \(a_n\). We have \(|a_n|<1\) for \(n\ne0\) since \(K\) is positive in \((0,1)\) and has integral one; also \(a_n\to0\). Thus \(I-\mathcal P_f\) is invertible on mean-zero \(H^1\) for \(f\) near \(1\) by operator-norm continuity. Its stationary density is
\(1+(I-\mathcal P_f)^{-1}(\mathcal P_f1-1)\), which is positive near \(1\), has mass one, and equals the source's unique stationary law. This gives an analytic map in an actual neighborhood of \(1\), not merely a formal kernel derivative.

On \(e_n(y)=e^{2\pi i n y}\), the variation of (5) from its leading \(f(y)\) is \(e_n\). Variation from the arc integral gives the multiplier
\[
 \int_{-1/2}^{1/2}K'(2|t|)e^{2\pi i n t}
                   \frac{\sin(2\pi n|t|)}{\pi n}\,dt
   =\frac{1}{2\pi n}\int_0^1 K'(u)\sin(2\pi n u)\,du=-a_{2n}.
\]
The endpoints in the integration by parts vanish. Variation in \(w\) multiplies mode \(n\) by \(a_n\). Differentiating stationarity yields the exact multiplier
\[
                 L_n=\frac{1-a_{2n}}{1-a_n}>0\qquad(n\ne0).           \tag{6}
\]

## 4. Sign classes and actual weak instability

First, there is some \(L_n>1\) for every \(j\) when \(k\ge3\). Otherwise \(a_n\le a_{2n}\) and \(a_n\to0\) would give \(a_n\le0\) for all \(n\ge1\). The polynomial's cosine series \(K(u)=1+2\sum_{n\ge1}a_n\cos(\pi n u)\) is absolutely convergent (two integrations give \(O(n^{-2})\)); it is valid at both endpoints. For \(j=1\), \(K(0)=k>1\) contradicts all coefficients being nonpositive. For \(j=k\), \((K(0)+K(1))/2=k/2>1\) contradicts all even coefficients being nonpositive. For \(1<j<k\), \(K(0)=K(1)=0\) forces the sum of the odd coefficients to vanish; nonpositivity makes each zero. The inequalities \(a_n\le a_{2n}\le0\) then force all coefficients to vanish by repeatedly doubling odd indices, contrary to \(K(0)=0\).

For further sign information, in the nearest case \(K(u)=k(1-u)^{k-1}\), \(K''>0\) on \((0,1)\), and \(K'(1)=K(1)=0\) when \(k\ge3\). Its representation by tents gives
\[
 a_n=\int_0^1 K''(v)\frac{1-\cos(\pi n v)}{(\pi n)^2}\,dv.
\]
The integrand of \(a_n-a_{2n}\) after a common denominator is \(K''(v)(1-\cos(\pi n v))^2/[2(\pi n)^2]\); hence \(a_n>a_{2n}>0\). The farthest polynomial is the reflection of this one, so its coefficients are the nearest coefficients multiplied by \((-1)^n\); its exact sign claims follow. For an interior rank, if there were no \(L_n<1\), the reversed dyadic inequalities would give \(a_n\ge0\), contradicting \(K(0)=0\).

For completeness no neutral Fourier modes are hidden by these arguments. Put \(d=k-1\ge2\) and \(b=k-j\). Repeated integration by parts expresses \(a_n-a_{2n}\) as a rational polynomial in \(x=(\pi n)^{-2}\), its coefficient at \(x^r\) being
\[
 (-1)^{r-1}\left((-1)^n K^{(2r-1)}(1)-K^{(2r-1)}(0)
                -2^{-2r}[K^{(2r-1)}(1)-K^{(2r-1)}(0)]\right).
\]
For \(d\) odd and \(n\) odd, the \(d\)-th derivative is a nonzero constant and gives a nonzero coefficient. For \(d\) odd and \(n\) even, use derivative \(d-2\): referring to the two leading terms \(c(u^d-bu^{d-1})\) shows its endpoint difference is \(c(d-1)!(d/2-b)\ne0\). For \(d\) even, use derivative \(d-1\). Its two endpoint values are \(c(d-1)!(-b)\) and \(c(d-1)!(d-b)\). The coefficient is nonzero for even \(n\) by the nonzero endpoint difference, and for odd \(n\) because \(2b-d\) is an integer whereas \(d/2^d\in(0,1)\). Hence in every case the rational polynomial is nonzero, and transcendence of \(\pi\) gives \(a_n\ne a_{2n}\). (For the two-sample rules only, even \(n\) are neutral; odd \(n\) expand for nearest and contract for farthest by (6).)

Finally this is a nonlinear weak-topology instability, not just a derivative observation. On real mean-zero \(H^1\), the derivative \(L\) is diagonal with the positive multipliers (6), and its norm \(r>1\) is attained at a finite Fourier frequency since \(L_n\to1\). Take a real normalized cosine \(\phi\) of such a frequency. The analytic translated map \(F\) on mean-zero densities satisfies \(\|F(u)-Lu\|\le M\|u\|^2\) on a small ball. Starting at \(u_0=\epsilon\phi\), while \(\epsilon r^t\le\delta\), induction and the geometric sum give
\[
 \|u_t-\epsilon r^t\phi\|
 \le 4M\epsilon^2\sum_{h<t}r^{t-1-h}r^{2h}
 \le C\epsilon^2r^{2t}.
\]
The induction uses \(\|u_h\|\le2\epsilon r^h\), verified by choosing \(\delta>0\) with \(C\delta<1\) and the doubled ball within the analytic neighborhood. Choose \(\epsilon=\delta r^{-T}\). At time \(T\) the initial density's perturbation has become \(\delta\phi+O_{H^1}(\delta^2)\). For sufficiently small fixed \(\delta\) its corresponding Fourier coefficient is bounded away from zero independently of \(T\), while the initial smooth densities tend to \(1\) in every \(C^s\). This proves Theorem B.