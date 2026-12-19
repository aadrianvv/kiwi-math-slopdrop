# The stable-walk LIS exponent converges to the ultra-fat exponent

Let \(\beta_\alpha\) denote the deterministic ordinary LIS exponent of the real symmetric \(\alpha\)-stable walk, for \(0<\alpha\le1\), from the [fixed-index companion](stable-walk-lis-fixed-index-exponent.md). Let \(U_N\) denote the length of the LIS of the fair Pemantle–Peres ultra-fat walk on \(N\) positions. Equivalently, give the \(N-1\) gaps independent continuous iid priorities and fair signs; for two positions their order is decided by the sign of the highest-priority gap between them. The [earlier ultra-fat theorem, P5f–P5g](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5f-ultra-fat-tails.md) proves \(\mathbb E U_N\asymp N^{\beta_{\rm UF}}\) for its deterministic exponent, and \(\|U_N\|_2=O(N^{\beta_{\rm UF}})\). We use that theorem, not a new computation of its exponent. Then
\[
  \boxed{\quad \lim_{\alpha\downarrow0}\beta_\alpha=\beta_{\rm UF},
       \qquad
       |\beta_\alpha-\beta_{\rm UF}|
        \le C\,\frac{\log\log(1/\alpha)}{\log(1/\alpha)}
        \quad\text{for all sufficiently small }\alpha .\quad}
\]
In particular the fixed-size correspondence alone is not being used to interchange the two limits. This proves an exponent-level version of the endpoint suggested in [Mendonça, *A numerical investigation into the scaling behavior of the longest increasing subsequences of the symmetric ultra-fat tailed random walk*, Fig. 2 and its discussion, pp. 2–3](https://arxiv.org/pdf/2006.00366#page=2): the ultra-fat point is placed at \(\alpha=0\) with an explicit caveat. It is not a leading-constant or limiting-distribution comparison. [Pemantle–Peres, §6](https://arxiv.org/pdf/1602.02207#page=9) used small-index dominant jumps to obtain a lower exponent from a greedy recursion, not the interchange or comparison to the actual optimal ultra-fat exponent. Targeted searches did not locate the exponent convergence.

## 1. Three elementary stable estimates uniform as the index tends to zero

Normalize the stable law to characteristic function \(e^{-|u|^\alpha}\), and write \(p_t\) for the corresponding time-\(t\) density. There are absolute bounds, for \(0<\alpha\le1/4\),
\[
             \mathbb E|S_1|^{-2\alpha}\le C_-,\qquad
             \mathbb E|S_1|^{\alpha/2}\le C_+ .                   \tag{1}
\]
Indeed for \(0<q<1\) the Fourier identity for \(|x|^{-q}\), initially damped by \(e^{-\varepsilon t}\) in the integral of \(t^{q-1}\cos(tx)\), gives
\[
 \mathbb E|S_1|^{-q}
 =\frac{\Gamma(q/\alpha)}
        {\alpha\Gamma(q)\cos(\pi q/2)} .
\]
For justification, the damped kernel is \(\Gamma(q)\operatorname{Re}(\varepsilon-ix)^{-q}\), nonnegative and at most \(\Gamma(q)|x|^{-q}\); the latter is integrable against the fixed stable density, bounded near zero by Fourier inversion. Fubini with damping, followed by dominated convergence in \(x\) and monotone convergence in the now-positive integral containing \(e^{-t^\alpha}\), proves the formula. Similarly the identity
\[
 |x|^q=\frac{q}{\Gamma(1-q)\cos(\pi q/2)}
                     \int_0^\infty (1-\cos(tx))t^{-1-q}\,dt
\]
for \(0<q<1\) gives \(\mathbb E|S_1|^q=\Gamma(1-q/\alpha)/[\Gamma(1-q)\cos(\pi q/2)]\) for \(q<\alpha\); use Tonelli and substitute \(t^\alpha\). Taking the indicated \(q\)'s gives (1). The density is symmetric unimodal since it is a centered Gaussian scale mixture (mix by the positive \(\alpha/2\)-stable subordinator). Thus from any start the probability for an interval of length \(2R\) at step \(j\ge1\) is at most \(\min(1,C_-R^{2\alpha}/j^2)\). The mean number of visits through any horizon, including the start, is at most \(C(1+R^\alpha)\).

For every fixed \(a>0\), uniformly for all sufficiently small \(\alpha\) depending on \(a\),
\[
               p_1(x)\asymp_a \alpha |x|^{-1-\alpha}
                    \quad\text{if } |x|^\alpha\ge a .           \tag{2}
\]
A direct proof, avoiding estimates whose constants deteriorate with the index, is to rotate the Fourier integral for \(x>0\) into the negative imaginary axis, using the branch \(z^\alpha\) in the fourth quadrant. The large arc vanishes because \(\operatorname{Re} z^\alpha\ge |z|^\alpha\cos(\pi\alpha/2)\) and \(|e^{-ixz}|\le1\); the small arc also vanishes. After changing variables and setting \(y=x^{-\alpha}\),
\[
 \frac{x p_1(x)}{\alpha y}
  =\frac1\pi\int_0^\infty e^{-s}
       e^{-ys^\alpha\cos(\pi\alpha/2)}
       \frac{\sin(ys^\alpha\sin(\pi\alpha/2))}{\alpha y}\,ds .
\]
At \(y=0\) use the continuous extension. For each \(s>0\) the integrand converges uniformly for \(0\le y\le a^{-1}\) to \((\pi/2)e^{-s-y}\) before the \(1/\pi\) factor, and its modulus is bounded by \(C e^{-s}(1+s)\). Indeed \(|\sin u|\le |u|\) and \(\sin(\pi\alpha/2)/\alpha\le\pi/2\). Hence the ratio converges uniformly to \(e^{-y}/2\) on this compact range. Reflection proves (2) also for negative \(x\).

## 2. A lower product bound uniform for all small indices

Let \(b_N(\alpha)=\mathbb E L_N\), \(\ell_n=\log(2+n)\). We prove for absolute \(c>0\) and \(\alpha_0>0\) that
\[
          b_{nm}(\alpha)\ge c\,b_n(\alpha)b_m(\alpha)/\ell_n^2
             \qquad (n,m\ge1,\ 0<\alpha\le\alpha_0).             \tag{3}
\]
Reuse the block notation \(Y_j=m^{-1/\alpha}S_{jm}\) of the fixed-index theorem. Choose a fixed \(a>0\) so small that \(C_-a^2\le1/4\), and put \(B=a^{1/\alpha}\). Call a coarse start \(j\) good when \(|Y_{j+1}-Y_j|\ge B\). The good indicators are iid, and the bad probability is at most \(1/4\) by (1).

Take \(l=\lfloor\epsilon m\rfloor\) with absolute \(\epsilon>0\) small. Initially suppose \(m\ge2/\epsilon\). For any block the event that the first \(l\) positions have ordinary score at least \(b_l(\alpha)/2\) has absolute positive probability by the stopping tail and Paley–Zygmund in §1 of the companion. By Lévy's maximal inequality and the positive moment bound (1), the unconditioned probability of leaving the band \([-B m^{1/\alpha}/4,B m^{1/\alpha}/4]\) by step \(l\) is at most \(2C_+4^{\alpha/2}(\epsilon/a)^{1/2}\). Thus choose \(\epsilon\) fixed so that the intersection of range confinement and the rich prefix has an absolute positive probability. Also \(b_l(\alpha)\ge c_\epsilon b_m(\alpha)\) by time partition and subadditivity.

Conditional on a normalized block endpoint \(x\) with \(|x|\ge B\), the prefix density relative to the unconditional prefix distribution is \(p_t(x-z)/p_1(x)\), where \(t=1-l/m\ge1/2\) and \(z=S_l/m^{1/\alpha}\) is its normalized displacement. On the confinement event \(|z|\le B/4\), so \(3|x|/4\le|x-z|\le 5|x|/4\), and \(|x-z|^\alpha/t\ge a/2\). Apply (2) at \(a/2\) and scale \(p_t\) to find \(p_t(x-z)\asymp_a\alpha t |x-z|^{-1-\alpha}\); the denominator is \(\asymp_a\alpha |x|^{-1-\alpha}\). Therefore every good block supplies a confined local subsequence of length at least \(c b_m(\alpha)\) with probability at least another absolute \(c>0\), even after conditioning on **all** coarse endpoints. Bad blocks need never supply anything.

Put \(r_n=\lceil C_1\ell_n\rceil\) with \(C_1\) sufficiently large. Except with probability \(O(n^{-4})\), there is no run of \(r_n\) consecutive bad steps among the \(n\) coarse starts. Set \(w=(4r_n+4)B\). The expectation estimate after (1) for any interval of length \(2w\) is at most \(C(1+w^\alpha)\le C'\ell_n\), since \(B^\alpha=a\) and \(0<\alpha\le1/4\). Repeated Markov restarts at batches of twice this bound, then union over at most \(n\) earliest visits as in the companion, give the following simultaneously outside \(O(n^{-4})\) probability: every interval of length \(w\) contains at most \(C''\ell_n^2\) coarse positions. This estimate is uniform even though the spatial range in unit stable coordinates need not be uniformly tight as \(\alpha\to0\).

On these two good events, take an optimal coarse ordinary chain and discard terms at the last \(r_n\) coarse indices. Greedily thin it to increase by at least \(w\), losing at most \(C''\ell_n^2\) per retained term. Move each retained index \(j\) rightward to the next good start (including \(j\) itself if good). This moves it by fewer than \(r_n\) indices and changes its value by at most \(r_n B\), since every step before that good start was bad. New time order is nondecreasing by construction and is strict because the new values increase by at least \(w-2r_nB>B\). Thus the confined local successes of the selected blocks concatenate: their normalized values stay within \(B/4\) of their shifted starts. This entire selection uses only coarse endpoints.

By Erdős–Szekeres and sign symmetry \(b_n(\alpha)\ge\sqrt n\) uniformly. Hence the exceptional probabilities and \(r_n\) discarded positions leave at least \(b_n(\alpha)/2\) in expectation before thinning, for all sufficiently large \(n\) uniformly in \(\alpha\). Taking conditional expectations of the assembled local scores proves (3). For the finitely bounded values of \(n\) or \(m\) excluded here use \(b_{nm}\ge\max(b_n,b_m)\), \(b_j\le j\), and shrink the absolute constant. In particular iteration of (3) at any fixed \(n\ge2\) as in the companion gives
\[
            \beta_\alpha\ge\frac{\log(c\,b_n(\alpha)/\ell_n^2)}
                                  {\log n}.                    \tag{4}
\]

## 3. A common Poisson comparison for the upper bound and the finite-scale lower input

Let \((t,y,\sigma)\) be Poisson points on \([0,1]\times(0,\infty)\), with intensity \(dt\,dy\) and independent fair signs. For \(\alpha<1\), using jumps \(\sigma y^{-1/\alpha}\) gives a symmetric stable process: the magnitude intensity is \(\alpha x^{-1-\alpha}dx\), and the sum of small absolute jumps is finite almost surely. Its deterministic normalization factor depends on \(\alpha\), but does not affect an ordinary increasing subsequence. Sample its path at times \(i/(nm)\), \(0\le i<nm\), to realize the law of \(L_{nm}\) up to this positive spatial scaling. Use a cutoff \(Y=8n\ell_n\) and let \(K\) be the number of jumps with \(y\le Y\). They give \(K+1\) consecutive time intervals, with the ultra-fat order of \(U_{K+1}\) given by their ordered priorities (larger priority means smaller \(y\)). Indeed conditional on \(K\), ordering times leaves iid uniform \((0,Y)\) marks with independent signs.

Let \(E\) be the event that each of the \(n\) open time bins of width \(1/n\) contains a cutoff jump, and that every cutoff jump dominates in absolute magnitude the sum of all jumps with larger \(y\) on \([0,1]\). The first failure probability is \(\le n e^{-Y/n}\). For the second, the factorial moment formula and Markov's inequality give
\[
 \Pr(\text{domination fails})
 \le \mathbb E\sum_{y\le Y}\sum_{z>y}(y/z)^{1/\alpha}
 =\int_0^Y\int_y^\infty (y/z)^{1/\alpha}\,dz\,dy
 =\frac{\alpha Y^2}{2(1-\alpha)} .                              \tag{5}
\]
This bound compares to the whole process, not only to other retained cutoff jumps.

For the upper bound on \(E\), any increasing fine-grid chain meeting \(q\) coarse bins meets at least \(q/2\) with one parity of their index. Choose one witness time in each such bin. Between every two chosen witnesses there is a whole intervening bin, hence a cutoff jump. Their comparison is exactly that of the ultra-fat ordered intervals in the truncated process: the jump of lowest \(y\) between them has its sign preserved by the total smaller-magnitude contribution. The corresponding interval indices are distinct. Thus \(q\le 2U_{K+1}\), simultaneously for all \(m\ge1\) (all deterministic grid points miss jump times almost surely). Without \(E\) use \(q\le n\). Let \(A_n=2U_{K+1}\) on \(E\) and \(A_n=n\) otherwise. Any fine chain is bounded by \(A_n\) times the largest of the \(n\) local block scores of size \(m\). By the geometric stopping tail in the companion and a union bound, the \(L^2\) norm of the latter maximum is at most \(C\ell_n b_m(\alpha)\). Cauchy–Schwarz yields
\[
 b_{nm}(\alpha)\le C\ell_n \|A_n\|_2\, b_m(\alpha),\qquad
 \|A_n\|_2\le 2\|U_{K+1}\|_2+n\sqrt{\Pr(E^c)}.                  \tag{6}
\]
No independence between the cutoff proxy and the fine scores is asserted. Conditional on \(K\), the ultra-fat second-moment bound gives \(\|U_{K+1}\|_2\le C(1+Y)^{\beta_{\rm UF}}\) after averaging over Poisson \(K\), since \(0<\beta_{\rm UF}<1\) and \(\mathbb E(K+1)^2=O((1+Y)^2)\). Iterating (6) at fixed \(n\) bounds \(\beta_\alpha\) above by \(\log(C\ell_n\|A_n\|_2)/\log n\).

For the matching finite-scale lower input use the same event \(E\) and just the \(n\) grid points \(i/n\), \(0\le i<n\). The lowest-\(y\) jumps of the individual gaps are iid priorities (before transformation, exponential variables of common rate \(1/n\)) with iid fair signs. Their induced order on the \(n\) points is unconditionally a size-\(n\) ultra-fat model. On \(E\) each such lowest-\(y\) jump is below cutoff and every pair comparison in the actual stable samples agrees with this model. Thus
\[
                  b_n(\alpha)\ge \mathbb E U_n - n\Pr(E^c).     \tag{7}
\]

## 4. The two limits

For sufficiently small \(\alpha\), choose the integer \(n=\lfloor\alpha^{-1/10}\rfloor\ge2\) in (4), (6), and (7). For each fixed \(\alpha\) this \(n\) is held fixed in the iteration over \(m\). Equations (5) and the bin bound give \(\Pr(E^c)=O(n^{-7})\), using \(\alpha n^2\ell_n^2\le n^{-8}\ell_n^2\). Hence (7) gives \(b_n(\alpha)\gtrsim n^{\beta_{\rm UF}}\); (6) gives \(\|A_n\|_2\lesssim (n\ell_n)^{\beta_{\rm UF}}\). Insert these in the lower and upper exponent bounds to get
\[
 \beta_{\rm UF}-\frac{2\log\ell_n+C}{\log n}
 \ \le\ \beta_\alpha\ \le\
 \beta_{\rm UF}+\frac{(1+\beta_{\rm UF})\log\ell_n+C}{\log n}.
\]
This proves the claimed quantitative endpoint without requiring that stable and ultra-fat comparisons agree when the sample size tends to infinity at any fixed \(\alpha>0\).
