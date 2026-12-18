# Sharp endpoint regularity for rotation-invariant weighted even-plane Radon transforms

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending. The positive result is an exterior support theorem for compactly supported L¹ functions; the counterexample is smooth, radial and annihilated pointwise. No odd-dimensional-plane threshold is claimed.

## 1. Statements and prior

Fix integers \(1\le k\) and \(d>2k\). Write an affine \(2k\)-plane \(P=L+p\), \(p\in L^\perp\), and use Euclidean \(2k\)-volume on \(P\). A weight on the incidence manifold \(\{(x,P):x\in P\}\) is rotation invariant here if it depends only on \((|x|,|p|)\). All regularity classes refer to the actual weight on that smooth incidence manifold. For hyperplanes this convention is exactly the even-in-both-variables convention of (1.3)–(1.4) of Goncharov–Novikov, with variables \((|x-p|,x\cdot\theta)\).

**Theorem A (endpoint).** Suppose \(W>0\) is rotation invariant and locally \(C^{k-1,1}\). Let \(f\in L^1(\mathbb R^d)\) have compact support. If
\[
 {\cal R}_W f(P)=\int_P W(x,P)f(x)\,d\sigma_P(x)=0
 \quad\text{for almost every }P\text{ with }|p|>s_0
\]
for some \(s_0\ge0\), then \(f=0\) almost everywhere on \(\{|x|>s_0\}\). In particular, the transform is injective on compactly supported \(L^1\).

**Theorem B (sharpness).** For every such \(k,d\) and every \(\varepsilon>0\), there are a nonzero real radial \(f\in C_c^\infty(\mathbb R^d)\) and a strictly positive rotation-invariant \(W\) such that \(W=1\) when \(|x|\ge1\), \(\|W-1\|_\infty<\varepsilon\), and
\[
 W\in\bigcap_{0<\alpha<1} C^{k-1,\alpha},\qquad {\cal R}_W f(P)=0\quad\text{for every }P.
\]
It is the *same* \(W\) for all \(\alpha<1\). We choose \(\|W-1\|_\infty<1/2\) as well. Consequently the locally Lipschitz \((k-1)\)-st derivative in Theorem A cannot be replaced by any smaller Hölder exponent, even for weights uniformly arbitrarily close to one and smooth radial input.

[Quinto (1983), The invertibility of rotation invariant Radon transforms, J. Math. Anal. Appl. 91, 510–522](https://www.sciencedirect.com/science/article/pii/0022247X83901658) established smooth positive injectivity by spherical harmonic/Volterra reduction. The C¹ result in dimensions two and three is explicitly recalled by [Goncharov–Novikov, Rotation invariant weighted Radon transforms with non-trivial kernels, J. Geom. Anal. 28 (2018), 3807–3828](https://arxiv.org/pdf/1709.09954), p. 2. The latter paper proves strictly positive continuous counterexamples for 2-planes in every ambient dimension \(d\ge3\) and explicitly anticipates extending rotation-invariant nonuniqueness to arbitrary plane dimensions \(1\le n<d\). Its separate [ray result](https://arxiv.org/abs/1711.06163) concerns lines, not the even-integral orders here. We use the classical harmonic reduction and the Goncharov–Novikov/Boman idea of canceling an unweighted transform by a normalized radial correction. The endpoint lower regularity, the one weight simultaneously below that endpoint, and the positive-weight examples for each even plane dimension \(\ge4\) are the scope here. No assertion of novelty is made for continuous nonuniqueness on 2-planes itself, or for nonrotation-invariant weights.

## 2. Near-diagonal estimates give the support theorem

First take \(d=2k+1\). For \(s>0,\theta\in S^{d-1}\), the plane is \(H(\theta,s)=\{x:x\cdot\theta=s\}\). Take \(R>s_0\) outside the support and any \(s_0<a<R\). For a spherical harmonic \(Y_\ell\) of degree \(\ell\) set
\[
 a_\ell(r)=\int_{S^{d-1}} f(r\omega)\overline{Y_\ell(\omega)}\,d\omega,\qquad a<r<R .
\]
It is integrable there by polar Fubini. Let \(Z_\ell\) denote the real zonal Gegenbauer polynomial normalized by \(Z_\ell(1)=1\). Spherical harmonic averaging of the data as a function of the normal gives, for almost every \(s\in(a,R)\),
\[
 0=F_\ell(s)=\int_s^R (r-s)^{k-1}K_\ell(r,s)a_\ell(r)\,dr,\qquad
 K_\ell(r,s)=r(r+s)^{k-1}\mathfrak w(r,s)Z_\ell(s/r).
 \tag{1}
\]
An inessential fixed positive sphere-area factor has been divided out. Indeed polar coordinates in \(H(\theta,s)\) give \(r(r^2-s^2)^{(d-3)/2}dr\); the remaining angular measure is that of the normalized subsphere \(\omega\cdot\theta=s/r\). The subsphere operator is symmetric (the measure on pairs \((\omega,\theta)\) at this angle has identical uniform marginals), and acts on \(Y_\ell\) by \(Z_\ell(s/r)\) by Funk–Hecke. We use the profile
\[
 \mathfrak w(r,s)=W\bigl(se_d+\sqrt{r^2-s^2}e_1,H(e_d,s)\bigr).
\]
Its diagonal is positive, so \(K_\ell(r,r)\) has a strictly positive minimum on \([a,R]\).

Uniformly over \(a\le s<r\le R\), differentiation in \(s\) with \(r\) fixed gives, for \(1\le j\le k\),
\[
 |\partial_s^j K_\ell(r,s)|\le C\bigl(1+(r-s)^{1/2-j}\bigr).
 \tag{2}
\]
Up to order \(k-1\) these are ordinary derivatives away from the diagonal; order \(k\) is weak. To see this, the \(h\)-th derivative of the only potentially singular path coordinate, \(\sqrt{r^2-s^2}=\sqrt{r+s}\sqrt{r-s}\), is \(O((r-s)^{1/2-h})\) for \(h\ge1\). In any chain-rule term each singular path factor contributes one half minus its derivative order. If there is a singular factor, the aggregate exponent is at least \(1/2-j\). All derivatives of the remaining smooth factors are bounded because \(a>0\). On the fixed-normal chart with coordinates \((x\cdot e_d,x-(x\cdot e_d)e_d)\), the weight is locally \(C^{k-1,1}\), with uniformly bounded weak derivatives of order \(k\) on the relevant compact set. One can justify the chain rule and (2) by mollifying this chart function on a slightly larger compact set; the same estimates hold uniformly for the mollifications, and convergence in distributions at fixed \(r\), locally away from the diagonal, gives the bound. This does not require choosing a \(d\)-dimensional almost-everywhere derivative representative along a measure-zero curve.

For fixed \(r\), extend \((r-s)^{k-1}K_\ell(r,s)\) by zero for \(s>r\). Its derivatives below order \(k-1\) have zero left trace at \(r\). At order \(k-1\) the only nonzero left trace is
\[
 (-1)^{k-1}(k-1)!K_\ell(r,r).
\]
In fact a term with \(\nu\ge1\) weight/kernel derivatives in this trace is \(O((r-s)^{1/2})\) by (2). In its \(k\)-th derivative on \(s<r\), only terms with \(\nu\ge1\) survive and each is bounded by a constant times \((r-s)^{-1/2}\), since its polynomial factor has degree \(\nu-1\). This gives the \(k\)-th distribution derivative of the extended kernel as this integrable weak derivative plus the negative of the displayed trace times \(\delta_r\). These statements hold also when \(k=1\). Uniform integrability of the remainder and \(a_\ell\in L^1(a,R)\) permit Fubini with test derivatives in (1). We obtain for a.e. \(s\),
\[
 |a_\ell(s)|\le C_\ell\int_s^R (r-s)^{-1/2}|a_\ell(r)|\,dr . \tag{3}
\]
On a terminal interval of length \(\eta\), integrating (3) bounds its integral of \(|a_\ell|\) by \(2C_\ell\sqrt\eta\) times itself. Choose \(\eta\) small enough that this factor is less than one, then propagate back interval by interval to \(a\), using the already established vanishing to the right. All coefficients vanish. Use a countable full set of spherical harmonics, and their density in the continuous functions on the sphere, to conclude that \(f=0\) a.e. outside radius \(a\). Let \(a\downarrow s_0\).

Now when \(d>2k+1\), every plane \(P\) of positive distance from the origin belongs to exactly one linear \((2k+1)\)-plane \(E=\operatorname{span}P=L\oplus\mathbb Rp\) through the origin. The inverse correspondence is \((E,\theta,s)\mapsto H_E(\theta,s)\), where \(\theta\in S(E),s>0\); this is a smooth diffeomorphism onto the noncentral affine plane bundle. Both its smooth measure class and the usual affine-plane measure class have positive densities in local charts, so the zero data property disintegrates for almost every Haar \(E\) to almost every \((\theta,s)\) there. For any fixed \(a>s_0\), the restriction of \(f\mathbf1_{\{|x|>a\}}\) to a.e. \(E\) is integrable: polar Fubini on \([a,R]\), with the averaged unit direction in \(E\) uniform on \(S^{d-1}\), and the two radial powers comparable on this annulus. The restriction of the rotation-invariant weight to the incidence submanifold for \(E\) retains the hypotheses, and when \(s>a\) the truncation changes no data. Apply the hyperplane case within \(E\), then polar Fubini back on the ambient annulus. A countable \(a\downarrow s_0\) proves Theorem A.

## 3. One oscillatory primitive gives all subendpoint counterexamples

Let \(\chi\) be a fixed smooth cutoff zero near \(t=0\) and one on a left neighborhood of \(1\). For \(0\le t<1\), put
\[
 \tau=1-t,\quad A(t)=e^{-\tau^{-2}},\quad
 \varphi(t)=L e^{1/\tau},\quad B(t)=\varphi'(t)=Le^{1/\tau}\tau^{-2},
 \quad \Psi(t)=\chi(t)A(t)\sin\varphi(t),
\]
where \(L\ge1\) will be large. Extend \(\Psi\) by zero for \(t\ge1\) and \(t\le0\). All derivatives tend to zero at \(1\), since every fixed derivative has at most exponential \(e^{C/\tau}\) growth times inverse powers of \(\tau\) before multiplication by \(A\). Set \(g=\Psi^{(k)}\) and \(f(x)=g(|x|^2)\); these are real, smooth, compactly supported and nonzero. For \(0\le u<1\) define
\[
 G(u)=\int_u^1(t-u)^{k-1}g(t)\,dt=(-1)^k(k-1)!\Psi(u),\qquad
 H(u)=\int_u^1(t-u)^{k-1}g(t)^2\,dt.
 \tag{4}
\]
The identity is integration by parts \(k\) times. \(H(u)>0\) for every \(u<1\): otherwise \(\Psi\) would be polynomial of degree \(<k\) on \((u,1)\), hence zero there by flatness at 1, contrary to its oscillations.

Use squared distances \(u=|p|^2\), \(t=|x|^2\), so \(0\le u\le t\), and set
\[
 \widetilde W(u,t)=1-\frac{G(u)g(t)}{H(u)}\quad (u<1),\qquad
 \widetilde W(u,t)=1\quad (u\ge1),\qquad
 W(x,P)=\widetilde W(|p|^2,|x|^2).
 \tag{5}
\]
It equals 1 for \(t\ge1\) as well because \(g(t)=0\). Polar integration in a \(2k\)-plane produces a fixed positive factor times \((t-u)^{k-1}dt\). Thus for \(u<1\) the transform equals this factor times \(G(u)-G(u)H(u)/H(u)=0\); for \(u\ge1\) it vanishes by support. Positivity and the endpoint-sharp regularity follow from the next estimates.

Fix \(\tau_0>0\) small depending on \(k\), with \(\chi=1\) for \(1-\tau_0\le t<1\). Constants below are uniform for sufficiently large \(L\). On this interval, for \(0\le j\le2k\),
\[
 |\Psi^{(j)}(t)|\le C_j A(t)B(t)^j,\qquad
 g(t)=A(t)B(t)^k\left(\sin(\varphi(t)+k\pi/2)+O_k(\tau^{-3}/B(t))\right).
 \tag{6}
\]
Indeed \(A^{(j)}=O_j(A\tau^{-3j})\) and \(B^{(j)}=O_j(B\tau^{-2j})\). In differentiating \(\Psi\), the leading term places every derivative on the linearized sine phase; each missing factor \(B\) in every other term costs at most another \(\tau^{-3}\). The ratio \(\tau^{-3}/B(t)\) is bounded by a constant times \(L^{-1}\), uniformly. Also
\[
 (\log(AB^j))'(t)=-2\tau^{-3}+j(\tau^{-2}+2\tau^{-1})\le-c\tau^{-3}\quad(0\le j\le2k),
 \tag{7}
\]
after shrinking \(\tau_0\).

For \(u\ge1-\tau_0\), now write \(\tau=1-u\), \(\ell=\tau^3\), \(M=A(u)B(u)^k\). We claim
\[
 c M^2\ell^k\le H(u)\le C M^2\ell^k,\qquad
 |H^{(j)}(u)|\le C H(u)\tau^{-3j},\qquad
 |(1/H)^{(j)}(u)|\le C H(u)^{-1}\tau^{-3j}\quad(0\le j\le k).
 \tag{8}
\]
For the upper bound (7) gives \(A(t)B(t)^k\le M e^{-c(t-u)/\ell}\) for \(t\ge u\). For the lower bound restrict to \(t\in[u+\ell,u+2\ell]\): \(A(t)B(t)^k\asymp M\) and \(B(t)\asymp B(u)\) because their log derivatives times \(\ell\) are bounded there. The phase interval has length \(\gtrsim B(u)\ell=Le^{1/\tau}\tau\), uniformly as large as desired by increasing \(L\). Changing variables to phase and integrating the square, the leading sine in (6) has squared integral \(\gtrsim\ell\), whereas the uniform \(O(L^{-1})\) error can be absorbed, e.g. by the triangle inequality in \(L^2\). The factor \((t-u)^{k-1}\) is comparable to \(\ell^{k-1}\) on this interval. To bound the first \(k-1\) derivatives of \(H\), differentiate (4), obtaining constant multiples of the same integral with powers \(k-1-j\), whose upper bounds are \(CM^2\ell^{k-j}\). The \(k\)-th derivative is a constant multiple of \(g(u)^2\). This proves the middle estimate and differentiating \(H(1/H)=1\) inductively gives the last one.

Combine (6)–(8) with \(G\) from (4) and \(\tau^{-3}\le CB(u)\). For every \(a,b\ge0\) with \(a+b=j\le k\), uniformly on \(t\ge u\ge1-\tau_0,\ u<1\),
\[
 \left|\partial_u^a\partial_t^b\bigl(\widetilde W(u,t)-1\bigr)\right|
 \le C_j \tau^{-3k}B(u)^{j-k}.
 \tag{9}
\]
For example use \(|g^{(b)}(t)|\le C A(u)B(u)^{k+b}\) from (7), and \(|G^{(i)}(u)|\le C A(u)B(u)^i\); the denominator contributes \(M^{-2}\tau^{-3k}\) and its logarithmic derivative costs are at most additional \(B(u)\)'s. Integration on a single fixed subinterval of \([1-3\tau_0/4,1-\tau_0/2]\) instead gives \(H(u)\ge cL^{2k}\) on \(0\le u\le1-\tau_0\); the distance \(t-u\) is bounded from zero there and the same phase average works. On that strip \(|G|\le C, \sup_{t\ge0}|g(t)|\le CL^k\). Together with (9) at \(j=0\) this proves \(\|\widetilde W-1\|_\infty\le CL^{-k}\) on the incident wedge, hence the claimed positivity and closeness.

It remains to check the simultaneous Hölder classes at \(u=1\), the only possible singularity. For a derivative of order \(k-1\), (9) bounds its amplitude by \(C \tau^{-3k}B(u)^{-1}\), smaller than every positive power of \(\tau\) as \(\tau\downarrow0\), and its gradient by \(C\tau^{-3k}\). All lower-order derivatives have the same flatness. For two points in the wedge near \(u=1\) let \(h\) be their Euclidean distance. If both \(u<1\) and \(h<\tau_{\min}/2\), then along the line segment \(\tau\) is comparable to \(\tau_{\min}\). Bound the difference by the minimum of twice an amplitude bound \(C_N \tau_{\min}^N\) and \(C\tau_{\min}^{-3k}h\). Their weighted geometric mean is at most \(C_{\alpha,N}h^\alpha\) for \(N(1-\alpha)\ge3k\alpha\). Otherwise \(\tau_{\max}\le3h\) whenever both are below 1, and the flat amplitude suffices. The same bound follows if one point is at \(u\ge1\), by using distance to the interface. Away from this neighborhood the formula is smooth with bounded derivatives on the compact region where the correction is nonzero. Thus the jets of order \(\le k-1\) extend flatly across the interface and the highest jets are \(\alpha\)-Hölder for every fixed \(\alpha<1\). More directly on the incidence manifold, compose with the smooth pair \((|p|^2,|x|^2)\), use the above flat estimates and difference quotients to get the actual derivatives across \(u=1\), and use the Hölder bound and smooth composition for their modulus. For \(u<1\) the formula itself extends smoothly locally off the incident wedge, including at \(t=u\). This proves Theorem B.