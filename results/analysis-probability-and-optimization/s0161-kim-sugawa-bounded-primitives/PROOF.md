# When a half-plane derivative range forces bounded primitives

Let \(\Omega\) be a domain in the right half-plane, \(a\in\Omega\), and \(p:\mathbb D\to\Omega\) a universal covering with \(p(0)=a\). Let \(\mu\) be the Herglotz measure of the positive harmonic function \(\operatorname{Re}p\) on the covering disk.

**Theorem.** Every analytic \(f\) with \(f'(\mathbb D)\subset\Omega\) and \(f'(0)=a\) is bounded if and only if any of the following equivalent geometric/covering conditions holds:
\[
\begin{split}
 &\sup_{\eta\in\partial\mathbb D}\int_{\partial\mathbb D}
       \log\frac{2}{|\eta-\xi|}\,d\mu(\xi)<\infty;\\
 &\sup_{\gamma}\int_0^\infty e^{-t}\operatorname{Re}\gamma(t)\,dt<\infty;\\
 &\text{the single function }z\longmapsto\int_0^z p(w)\,dw\text{ is bounded}.
\end{split}
\tag{1}
\]
Here \(\gamma\) ranges over projections of the unit-speed hyperbolic rays in the universal cover starting over \(a\), with curvature \(-1\) normalization (for simply connected \(\Omega\), these are precisely its geodesic rays from \(a\)). The order-\(1\) condition actually gives uniformly bounded radial variation of \(f\), uniformly over \(f'(0)=a\), and gives boundedness also at every other fixed starting value \(f'(0)\in\Omega\). In particular the finiteness test is independent of \(a\).

This answers the question first asked for normalized analytic functions in [Kim–Sugawa (2006), §6, p. 406](https://projecteuclid.org/journals/michigan-mathematical-journal/volume-54/issue-2/A-conformal-invariant-for-non-vanishing-analytic-functions-and-its/10.1307/mmj/1156345602.pdf#page=14), and as stated for general analytic functions in [Kim–Sugawa (2008), §3, printed p. 278](https://ftp5.gwdg.de/pub/EMIS/journals/AASF/Vol33/vol33pp273-279.pdf#page=6). Their Theorem 1 concerns the different property \(M\), with \(W(\Omega)<2\); their Theorem B gives that strict width condition as sufficient for boundedness, and §3 points out that it is not necessary. The example below gives an **unbounded** domain of width exactly \(2\) on the bounded-primitive side of the distinction. The nearby [MacGregor–Rønning (1995)](https://doi.org/10.1090/S0002-9947-1995-1277126-9) concerns the logarithmic derivative; [MacGregor–Sterner (1998), §§1–2](https://dlibra.umcs.lublin.pl/Content/30432/PDF/czas4050_52_1_1998_13.pdf#page=2) gives sufficient geometric conditions for more general image ranges and fractional derivatives. The half-plane criterion below also works at fractional orders. Targeted searches did not locate the equivalence (1) or the composition bound in §2.

## 1. A positive-real-part radial criterion

For \(0<\alpha\le1\) and analytic \(q:\mathbb D\to\mathbf H\), put
\[
 M_\alpha(q)=\sup_{|\eta|=1}\int_0^1(1-r)^{\alpha-1}\operatorname{Re}q(r\eta)\,dr.
\]
Use the Herglotz representation
\[
 q(z)=i\operatorname{Im}q(0)+\int_{|\xi|=1}
       \frac{\xi+z}{\xi-z}\,d\mu_q(\xi).
\]
At \(d=|\xi-\eta|\) the radial weighted integral of the Poisson kernel
\((1-r^2)/|\xi-r\eta|^2\) is comparable, with constants depending only on \(\alpha\), to
\[
 L_\alpha(d)=
 \begin{cases}
 1+d^{\alpha-1},&0<\alpha<1,\\
 1+\log_+(1/d),&\alpha=1.
 \end{cases}
\]
Indeed \(r\le1/2\) gives a bounded positive contribution. For \(r\ge1/2\) use \(|\xi-r\eta|^2=(1-r)^2+r d^2\) and integrate \(s^\alpha/(s^2+d^2)\), \(s=1-r\). This gives the stated power or logarithm, with \(+\infty\) at \(d=0\). Tonelli gives \(M_\alpha(q)\asymp_\alpha\sup_\eta\int L_\alpha(|\xi-\eta|)\,d\mu_q\). At order \(1\) this finiteness is exactly the first condition of (1), the harmless bounded part being controlled by the finite mass of \(\mu_q\).

The absolute Herglotz kernel is bounded by \(2/|\xi-z|\); its radial weighted integral is also at most \(C_\alpha L_\alpha(d)\), by integrating \(s^{\alpha-1}/\sqrt{s^2+d^2}\). This last bound still holds with \(z=rR\eta\), uniformly in \(0\le R\le1\): use \(rR\le1/2\) separately, and otherwise \(1-rR\ge1-r\) and \(rR d^2\ge d^2/2\) in the squared denominator. Therefore
\[
 \sup_{|z|\le1}\int_0^1(1-r)^{\alpha-1}|q(rz)|\,dr
 \le C_\alpha\bigl(|\operatorname{Im}q(0)|+M_\alpha(q)\bigr).
 \tag{2}
\]
In particular this controls the imaginary part of an order-\(1\) radial primitive without any assumption about boundary values.

Equivalently, \(\mathcal I_\alpha q(z)=\Gamma(\alpha)^{-1}\int_0^1(1-r)^{\alpha-1}q(rz)\,dr\) is bounded exactly when \(M_\alpha(q)<\infty\). The forward direction is Fatou on the positive real part of \(\mathcal I_\alpha q(R\eta)\) as \(R\uparrow1\), and the reverse is (2). At \(\alpha=1\), the ordinary primitive is \(z\mathcal I_1q(z)\), with equivalent boundedness. For \(0<\alpha<1\) the coefficient multiplier \(\Gamma(n+1)/\Gamma(n+\alpha+1)\) is precisely the inverse for the MacGregor–Sterner fractional derivative (their integer-part index is then zero).

## 2. The lag-block comparison under arbitrary subordination

Let \(\omega:\mathbb D\to\mathbb D\) be analytic, fix \(|\eta|=1\), and write \(r(t)=\tanh(t/2)\), \(w(t)=\omega(r(t)\eta)\). In curvature \(-1\) hyperbolic distance, \(w(t)\) is \(1\)-Lipschitz by Schwarz–Pick. Put \(s(t)=d_{\mathbb D}(0,w(t))\) and \(\ell(t)=t-s(t)\). The lag \(\ell\) is nondecreasing and bounded below by \(-s(0)\). We will compare \(\{t:j\le\ell(t)<j+1\}\) to **one spoke per block**, not to a different optimizing direction at every radius.

First truncate to a finite time interval, and in each nonempty block take its final time \(t_b\) (or its endpoint by continuity), with base distance \(S=s(t_b)\) and direction \(\zeta=w(t_b)/|w(t_b)|\) if nonzero. At any earlier time \(t\) of that block,
\[
 d_{\mathbb D}(w(t),w(t_b))\le t_b-t\le S-s(t)+1,\qquad S\ge s(t)-1.
\]
For base distances \(s=s(t),S\ge1\), the hyperbolic cosine law gives
\[
 2\sinh s\,\sinh S\,\sin^2(\theta/2)
   =\cosh d_{\mathbb D}(w(t),w(t_b))-\cosh(S-s)
   \le C e^{|S-s|},
\]
where \(\theta\) is the angle between the directions. Hence \(\sin^2(\theta/2)\le C e^{-2s}\). Also \(0\le t-j-s<1\). A second use of the cosine law shows that \(w(t)\) and \(r(t-j)\zeta\) have hyperbolic distance bounded by an absolute constant. If \(s<1\) the last conclusion is immediate because both comparison radii have bounded base distance; if \(S<1\) then \(s\le S+1<2\) and the same argument applies, including \(w(t_b)=0\) with arbitrary \(\zeta\). No monotonicity of \(s\) is needed.

The positive harmonic function \(u=\operatorname{Re}p\) therefore satisfies \(u(w(t))\le C u(r(t-j)\zeta)\) by Harnack. Moreover \((1-r(t))^{\alpha-1}r'(t)\asymp_\alpha e^{-\alpha t}\) for \(t\ge0\). The contribution from the \(j\)-th block is consequently bounded by \(C_\alpha e^{-\alpha j}M_\alpha(p)\), by setting \(v=t-j\ge0\) and integrating along the fixed spoke \(\zeta\). Summing the geometric bound from \(j=-\lceil s(0)\rceil\), and removing the truncation, gives
\[
 M_\alpha(p\circ\omega)
 \le C_\alpha e^{\alpha d_{\mathbb D}(0,\omega(0))}\,M_\alpha(p).
 \tag{3}
\]

Every derivative with image in \(\Omega\) is \(p\circ\omega\) for a holomorphic lift \(\omega\) by the covering property. If the derivative at zero is \(a\), choose \(\omega(0)=0\); for any other fixed initial value choose a fixed lift of that value. Then (2)–(3) give the claimed uniform radial-variation bound at order \(1\), and also the analogous fractional conclusion. Necessity follows by taking the derivative (or fractional derivative) to be \(p\) itself. Formula (1) in geodesic terms follows because \(p\) is a local hyperbolic isometry and \(dr/dt\asymp e^{-t}\); the criterion is independent of the chosen universal covering at \(a\), whose alternatives differ by a rotation. In fractional order the corresponding exact test is \(\sup_\eta\int|\xi-\eta|^{\alpha-1}\,d\mu<\infty\), or the same geodesic formula with \(e^{-\alpha t}\). This is the half-plane subclass, not a claim about arbitrary fractional-derivative ranges.

## 3. An unbounded domain of critical circular width

Set \(r_n=1-e^{-n}\), \(a_n=n^{-3}/\sum_{j\ge1}j^{-3}\), and
\[
 p(z)=\sum_{n\ge1}a_n\frac{1+r_n z}{1-r_n z}.
\]
The sums converge locally normally. Each term preserves the sign of the imaginary part; each derivative \(2r_n/(1-r_n z)^2\) has strictly positive imaginary part on the upper half-disk and strictly negative on the lower. Integrating \(p'\) on a segment in one half-disk proves injectivity within that half-disk. The signs of \(p\)'s imaginary part and its strict increase on the real interval together prove univalence on the whole disk. Put \(\Omega=p(\mathbb D)\). Since the real parts of the summands are maximized on every centered circle at the positive real point, one has \(M_1(p)=\int_0^1 p(r)\,dr<\infty\): the integral of the \(n\)-th unweighted summand is \(2n/r_n-1\).

To compute the critical width let \(\delta=1-r\), \(m=\lfloor\log(1/\delta)\rfloor\), and \(A_m=\sum_{n>m}a_n\asymp m^{-2}\). The contributions \(n\le m\) are \(O(\delta^{-1}m^{-3})\) in \(p(r)\) and \(O(\delta^{-2}m^{-3})\) in \(p'(r)\), by the bounds \(C e^n,C e^{2n}\) and summing the exponential series with \(a_n\). For any fixed \(q\ge1\), the next \(q\) terms are negligible on the same leading scales. On \(n>m+q\), \(1-r r_n=\delta[1+O(e^{1-q})]\) and \(r_n,r r_n\to1\) uniformly as \(m\to\infty\). Letting first \(m\) and then \(q\) tend to infinity gives \(p(r)\sim2\delta^{-1}A_m\) and \(p'(r)\sim2\delta^{-2}A_m\). The domain is unbounded, but \(M_1(p)<\infty\), and
\[
 W(\Omega)\ \ge\ \lim_{r\uparrow1}\frac{(1-r^2)|p'(r)|}{|p(r)|}=2.
\]
Here univalence gives the density pullback, and \(W(\Omega)\le W(\mathbf H)=2\) by monotonicity in Sugawa's curvature \(-4\) convention. Thus even at critical width an unbounded derivative-image domain can force bounded primitives.
## Reviewed companion from the December campaign

GROUP under K0131, with substantial scope upgrade. Both source dossier and returned editorial review expressly call it one package. The all-alpha arbitrary hyperbolic domain test is stronger than K0131's ordinary all-domain and positive half-plane fractional result; retain as companion and lead scope enhancement, not separate rank. Proof checked: Herglotz normalized positive-real kernel derivatives have uniformly summable variations by near/far split, lag blocks terminal direction geodesic bound, beta coefficient formula and moving endpoint weight. At each inner scale fixed u, Cayley Z=x λ b has controlled all finite derivatives and bounded positive real normalized part. Cutoff on large b' costs bounded time; repeated integration by parts on remaining part, with last recursion a pure derivative at k=m, avoids duration loss. Outer u integration gives δ^α and geometric summation over lag. Cover lifting and inverse gamma multiplier give exact universal test. Cite MacGregor–Sterner 1998 coefficients and Kim–Sugawa ordinary subordination (previous K0131). No exact public catalogue match. See [macgregor-sterner-fractional-subordination-all-orders](supporting/macgregor-sterner-fractional-subordination-all-orders.md).
