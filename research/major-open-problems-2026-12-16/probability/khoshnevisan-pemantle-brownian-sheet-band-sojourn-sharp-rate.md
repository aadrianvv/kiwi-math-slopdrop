# Sharp numerical rate and log-log correction for small band sojourn of Brownian sheets
Research draft for independent mathematical and priority review. This addresses the sharp-rate and limiting-constant clauses of Khoshnevisan's Open Problem 4; it does not claim a finite-dimensional Feynman–Kac formula. It is separate from the positive-sojourn pressure problem (Open Problem 3).

## 1. Statement and priority
Let \(B\) be the standard scalar \(d\)-parameter Brownian sheet on \([0,1]^d\), \(d\ge2\), with covariance \(\prod_i\min(s_i,t_i)\). Let \(F\) be any interval containing zero in its interior, with at least one finite endpoint, and \(c=\operatorname{dist}(0,\partial F)>0\). Put \(S_F=\int_{[0,1]^d}{\bf1}_{F}(B_t)\,dt\) and \(m=d-1,\ r=\log(1/\epsilon)\). Then
\[
 -\log\Pr(S_F<\epsilon)
 =\frac{c^2}{2(2m)!\,\epsilon}
   \left[r+m\log r+O_{d,F}(1)\right]^{2m},\qquad \epsilon\downarrow0. \tag{1}
\]
The same result holds for \(S_F\le\epsilon\) and regardless of inclusion of the interval endpoints in \(F\). In the original two-parameter examples \(F=[-1,1]\) and \(F=(-\infty,1)\), the exact rate is \(r^2/(4\epsilon)\), with second term \(r\log r/(2\epsilon)\) and remainder \(O(r/\epsilon)\). This constant is numerical, not the unevaluated persistence pressure from the positive-sojourn question.

**Sources.** [Khoshnevisan–Pemantle, Period. Math. Hung. 41 (2000), 187–194, Theorem 1.4 and Theorem 2.2](https://www2.math.upenn.edu/~pemantle/papers/davar-published.pdf#page=2) give the published bounds between exponential scales \(r/\epsilon\) and \(r^3/\epsilon\) for the stated band and half-line. Their Theorem 2.2 allows moving bands; substituting its scaling function \(\varphi(s)=s^{-1/2}\) reproduces these bounds for this fixed band, not the constant. [Khoshnevisan, Swiss Probability Seminar, June 30, 2001, PDF p. 9](https://www.math.utah.edu/~davar/transparencies/SPS.pdf#page=9) prints the sharper order \(r^2/\epsilon\) up to constants in the unit-band slide and expressly lists the sharp rate and existence of a limiting constant as Open Problem 4 (then asks separately for a Feynman–Kac formula). We credit the order in those slides. Targeted searches for KP follow-ups, exact band/half-line sojourn, and Brownian sheet Gaussian variational and small-deviation work found no exact prior for (1). Supremum and positive-sojourn literature concerns different events.

## 2. Deterministic lower bound on Cameron–Martin energy
The sheet Cameron–Martin functions are
\[
 f(t)=\int_{[0,t_1]\times\cdots\times[0,t_d]} h(v)\,dv,\qquad
 \|f\|_{\mathcal H}^2=\int_{[0,1]^d}|h|^2\,dv.
\]
We first bound the energy of a coordinatewise nondecreasing such function with failure volume \(|\{f<a\}|\le\epsilon\), where \(a>0\). This will apply also to arbitrary Cameron–Martin shifts by replacing \(h\) with \(|h|\), which preserves the norm and dominates the pointwise absolute value of the original shift.

Parametrize the first \(m\) coordinates as \(p=(e^{-x_1},\ldots,e^{-x_m})\), \(x\ge0\). The entirely failed columns with \(f(p,1)<a\) have physical cross-section mass \(b=\int_{\rm bad}e^{-\sum_i x_i}dx\). At every other column let \(\tau(x)=\inf\{t:f(p,t)\ge a\}\), where \(0<\tau\le1\) and \(f(p,\tau)=a\) by continuity and the zero initial face. The remaining failure volume is exactly \(\int_{\rm good}e^{-\sum_i x_i}\tau(x)\,dx\), by monotonicity and the use of strict threshold. In particular it is at most \(\epsilon-b\). Here \(b>0\) by uniform continuity and the zero face, and \(b<\epsilon\) since the good columns have positive physical measure and positive \(\tau\). All sets, frontiers and displayed integrals are measurable.

Put \(u=\log(1/b)\) and \(R_b=u+(m-1)\log u\), valid for \(r\) large. The bad subset of the simplex \(\{x\ge0:\sum x_i\le R_b\}\) has logarithmic-coordinate volume at most \(b e^{R_b}=u^{m-1}\), by the defining weighted mass \(b\). Thus the good part \(D\) of the simplex has volume at least \((R_b-C_d)^m/m!\) for large \(r\).

To test the frontier, let \(V=\int_D B_{(p,\tau(x))}\,dx\). For \(x,x+z\) both in \(D\), write \(v(x)=e^{-\sum_i x_i}\tau(x)\), extended by zero off \(D\). The covariance of those two frontier values is exactly
\[
 e^{-\|z\|_1/2}\min\big(v(x)e^{-\sum_i z_i/2},\ v(x+z)e^{\sum_i z_i/2}\big). \tag{2}
\]
In fact the first \(m\) covariance factors are \(e^{-\sum_i\max(x_i,x_i+z_i)}\) and the last is \(\min(\tau(x),\tau(x+z))\). Now integrate (2) in \(x\) and bound the integral of the minimum by the lesser of the two integrals. Since \(\int v\le\epsilon-b\),
\[
 \operatorname{Var}V\le (\epsilon-b)K_d,\qquad
 K_d=\int_{\mathbb R^m}\exp\left(-\tfrac12\left[\|z\|_1+\left|\sum_i z_i\right|\right]\right)dz
     =\binom{2m}{m}. \tag{3}
\]
The last value is the convolution of \(m+1\) copies of \(e^{-|z|/2}\) at zero, evaluated by its Fourier transform \((1/4+\xi^2)^{-1}\) and the beta integral; both integrals are finite. The test only uses points in a bounded simplex, so \(V\) is a continuous linear functional on path space. The RKHS Cauchy–Schwarz bound \(|V(f)|\le \|f\|_{\mathcal H}\sqrt{\operatorname{Var}V}\), and \(V(f)=a|D|\), yield
\[
 \frac12\|f\|_{\mathcal H}^2\ge
 \frac{a^2}{2(2m)!\,\epsilon}
 \left(\frac{R_b-C_d}{(1-b/\epsilon)^{1/(2m)}}\right)^{2m}. \tag{4}
\]
This retains the cost of the wholly failed columns, essential for the next order.

Set \(x_0=b/\epsilon\in(0,1)\). Then \(R_b\ge r+(m-1)\log r+\log(1/x_0)\), and \(R_b-C_d\ge r/2\) for large \(r\). Since \((1-x_0)^{-1/(2m)}\ge1+x_0/(2m)\), the bracket in (4) is at least
\[
 r+(m-1)\log r-C_d+\log(1/x_0)+rx_0/(4m)
 \ \ge\ r+m\log r-C'_d.
\tag{5}
\]
The last bound follows by minimizing \(\log(1/x)+rx/(4m)\) on \(0<x<1\). This proves the claimed uniform deterministic barrier cost, without assuming that the optimal frontier is itself a product hyperbola.

## 3. From deterministic energy to the probability upper bound
Write \(\eta=1/r,\ \delta=\sqrt{\epsilon}\), and let \(G=\{w:\sup_{\prod t_i\le\delta}|w_t|\le\eta\}\). For small \(\epsilon\), \(P(G)\ge1/2\). Indeed the sheet canonical squared metric on the whole unit cube is at most \(C_d\|s-t\|_\infty\), while on this hyperbolic region the point variances are at most \(\delta\). The diameter is therefore \(O(\sqrt\delta)\), and the usual Dudley entropy estimate over this set gives \(E\sup|B_t|\le C_d\sqrt{\delta\log(2/\delta)}=o(\eta)\). This is also obtained by integrating the unit cube's metric covering number \(O_d(\rho^{-2d})\) only up to the restricted diameter.

Suppose \(w\) has \(S_F(w)\le\epsilon\), \(w_0\in G\), and \(w-w_0=g\in\mathcal H\). Replace the mixed derivative of \(g\) by its absolute value to get a nonnegative coordinatewise nondecreasing \(f\) with \(f\ge|g|\) and \(\|f\|_{\mathcal H}=\|g\|_{\mathcal H}\). Put \(a=c-\eta>0\). On \(\{\prod t_i\le\delta\}\), \(f(t)<a\) implies \(|w_t|<c\), hence \(w_t\in F\). The failure volume of \(f\) in this region is thus at most \(\epsilon\). There can be no failure outside the region: from such a point \(t\), shrink one coordinate to get a point \(t'\le t\) of product \(\delta/2\); the whole lower rectangle \([0,t']\) would fail by monotonicity, have product at most \(\delta\), and have volume \(\delta/2>\epsilon\). Hence (4)–(5) apply to the entire failure set. This argument uses a deterministic shift from a typical background, not any assumption that a conditioned sheet sample itself is monotone.

Consequently \(\{S_F\le\epsilon\}\) is separated from \(G\) in Cameron–Martin distance by at least the square root of twice the right-hand rate in (4) with (5). By the Gaussian isoperimetric inequality for Cameron–Martin enlargements, for \(\mu(G)\ge1/2\) its probability is at most \(\bar\Phi\) of this distance (use any strictly smaller enlargement and then pass to the limit). As \(a^2=c^2(1-O_F(1/r))\), this proves the lower bound on the logarithmic rate in (1), with a bounded error in the square bracket. The occupation and modulus events are Borel on the continuous path space.

## 4. Matching corrected covariance potential
Let \(q=e^{-R}\), \(D_R=\{x\ge0:\sum x_i\le R\}\) and \(t(x)=(e^{-x_1},\ldots,e^{-x_m},e^{-(R-\sum x_i)})\), so \(\prod_i t_i(x)=q\). On this complete contour the covariance is \(q k(x-y)\), with
\[
 k(z)=e^{-\|z\|_*},\qquad \|z\|_*=\tfrac12\big(\|z\|_1+|\sum_i z_i|\big),\qquad \int k=K_d.
\]
Let \(\Delta(x)=\operatorname{dist}_*(x,D_R^c)\). Define \(p_R(x)=1+C_d e^{-\Delta(x)/2}\) on \(D_R\), where \(C_d\) is a sufficiently large fixed constant. Uniformly for \(R\ge1\),
\[
 \int_{D_R} k(x-y)p_R(y)\,dy\ge K_d\quad(x\in D_R),\qquad
 \int_{D_R} (p_R-1)\,dy=O_d(R^{m-1}).\tag{6}
\]
Indeed the missing kernel mass outside \(D_R\) is at most \(C e^{-\Delta(x)/2}\), by integrating \(k\) outside that norm-radius. Inside the intersection of \(D_R\) with the norm unit ball about \(x\), the kernel is at least \(e^{-1}\) and \(e^{-\Delta(y)/2}\ge e^{-1/2}e^{-\Delta(x)/2}\). The intersection's volume has a strictly positive dimension-dependent lower bound: shrink the entire simplex about \(x\) by factor \(1/(C R)\) to fit in the ball while staying in the simplex, taking \(C\) to exceed the norm diameter of \(D_1\) and one. This proves the first assertion. The second follows by integrating the polyhedral boundary strip bound \(|\{\Delta\le u\}|\le C_d R^{m-1}u\): each facet strip has this bound, also valid for large \(u\) by the total volume.

Take the covariance potential
\[
 f_q(t)=\frac{1}{qK_d}\int_{D_R}\mathbb E[B_t B_{t(x)}]p_R(x)\,dx .
\]
It is nondecreasing coordinatewise, is in the RKHS, and by (6) is at least one on the contour, hence on \(\{\prod t_i\ge q\}\) (reduce one coordinate to reach the contour). Its norm satisfies
\[
 \|f_q\|_{\mathcal H}^2
 =\frac{\iint_{D_R^2}k(x-y)p_R(x)p_R(y)\,dx\,dy}{qK_d^2}
 \le\frac{R^m/m!+O_d(R^{m-1})}{qK_d}. \tag{7}
\]
For the bound expand \(p_R=1+(p_R-1)\); the baseline integral is at most \(K_d|D_R|\), and the other terms are bounded using \(\int k=K_d\), boundedness of \(p_R-1\), and its integral in (6). In dimension two one can alternatively correct the unweighted contour exactly by adding an atom of unit mass at each endpoint before dividing the charge by \(2q\), giving energy \((R+2)/(2q)\).

Choose \(R\) so that \(|\{\prod t_i<q\}|=q\sum_{j=0}^m R^j/j!=(1-1/r)\epsilon\). Then \(R=r+m\log r+O_d(1)\). An open sup-norm ball \(U=\{\|w\|_\infty<\eta\}\) translated by \((c+2\eta) f_q\), or its negative if the nearer endpoint is negative, is contained in \(\{S_F<\epsilon\}\). Indeed outside the deterministic product cutoff the shifted path lies beyond the selected endpoint. The Cameron–Martin formula and symmetry of \(U\) give \(P(U+g)\ge P(U)e^{-\|g\|^2/2}\) for the chosen shift \(g\) (average the two opposite linear exponents, or apply Jensen on the symmetric ball).

For the needed elementary lower bound on \(P(U)\), project the white noise generating the sheet onto functions constant on cells of the regular \(n\)-mesh. The projected sheet is multilinear interpolation of the grid values and independent of the residual. Each residual point variance is \(O_d(1/n)\), since only the cells cut by a face of the anchored rectangle contribute; its canonical metric is at most that of the original sheet by orthogonal projection. Entropy thus bounds its expected supremum in modulus by \(C_d\sqrt{\log(2+n)/n}\). Choose \(n=\lceil C_d\eta^{-4}\rceil\); the independent residual has sup norm below \(\eta/2\) with probability at least \(1/2\) for small \(\eta\). The projected sheet has sup norm below \(\eta/2\) if every independent cell increment has magnitude below \(\eta/(2n^d)\), because its coefficients for the increments are fractions in \([0,1]\). Each such increment has variance \(n^{-d}\), so this event costs at most \(C_d n^d\log(n/\eta)\) in negative log probability. Hence \(-\log P(U)=O_d(r^{4d}\log(2+r))\), negligible relative to \(r^{2m-1}/\epsilon\). Finally (7), the relation for \(q\), \(\eta=1/r\), and \(K_d(m!)^2=(2m)!\) give the upper bound on the logarithmic rate in (1). Endpoint conventions for \(F\) do not matter because the sheet spends zero Lebesgue volume at any fixed real level a.s. by Fubini, and all constructed shifts used strict probability inclusions.