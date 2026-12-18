# Exact duration tails for the prescribed distance strategies in noiseless wedge tug-of-war

Consider the fixed-length noiseless game of [DeBlassie–Smits, SPA 123 (2013), Theorem 1.1 and §§2–3](https://www.sciencedirect.com/science/article/pii/S0304414913001816). Fix the strategies of that theorem: Player I maximizes distance to the boundary, Player II minimizes it, with the upper-side axis tie. Work in any angle \(0<\eta<\pi\) and put \(s=\sin(\eta/2)\), \(\alpha=1/(2s)\). Let \(x>0\) be the axial starting coordinate in units of the step length, and define the positive finite constant
\[
 M=M(s,x)=\lim_{k\to\infty}k^{1/s}\prod_{j=0}^{k-1}\frac{m_j}{m_j+1},
 \qquad m_j=\lceil s(x+j)\rceil.
\]
Then, for the duration \(\tau\) in turns,
\[
 \boxed{\displaystyle \Pr_x(\tau>t)\sim M\,\mathbb E Z_s^\alpha\,t^{-\alpha}},
 \qquad
 \mathbb E e^{-\theta Z_s}
 =\left[\frac{s\sqrt{2\theta}}{\sinh(s\sqrt{2\theta})}\right]^{1+1/s}.
 \tag{1}
\]
The law \(Z_s\) is strictly positive and has an exponential moment; the expression at \(\theta=0\) means its limit 1. In particular for the original missing case \(\eta=\pi/3\),
\[
 \boxed{\displaystyle
 \Pr_x(\tau>t)\sim\frac{\lceil x/2\rceil\,\lceil(x+1)/2\rceil}{t}.}
 \tag{2}
\]
For a nonaxial start the coefficient is the axial coefficient for the single reachable axial point, multiplied by the probability of reaching it before termination. These are the **prescribed** distance strategies, not an optimal minimax result.

Proposed proof; not externally refereed. The branch decomposition, ceiling lengths and advancement probabilities are from DeBlassie–Smits §3, especially (3.3) and Lemmas 3.2–3.3. Their published result addresses the mean strictly away from \(\pi/3\) and explicitly leaves equality open. The [companion](deblassie-smits-noiseless-distance-strategy-critical-mean.md) obtains equality and its clock-truncated mean directly from the exact advancement product. Here the addition is the pointwise clock-tail equivalent with a conditional duration law, not another proof of the branch geometry.

## 1. Final branch and conditional duration

Set the step length to one. From axial point \(x+j\), a branch lasts until a symmetric walk started at 0 hits \(-1\) (advance to the next branch) or \(m_j\) (hit or cross the wedge boundary). With \(P_k\) the probability of reaching branch \(k\) and \(p_k\) the probability of terminating there,
\[
 P_k=\prod_{j<k}\frac{m_j}{m_j+1},\qquad p_k=\frac{P_k}{m_k+1}.
\]
Since \(m_j=sj+O_x(1)\), the summable error \(\log(m_j/(m_j+1))=-1/(sj)+O_x(j^{-2})\) for \(j\ge1\) and harmonic sum minus logarithm convergence give \(P_k\sim M k^{-1/s}\) with \(0<M<\infty\). Thus \(p_k\sim (M/s)k^{-1-1/s}\), and termination is almost sure. Conditional on termination on branch \(k\), durations of the earlier branches are independent successful walk exit times and the last duration is independent with the opposite endpoint conditioning. This follows by restarting the independent coin sequence at each branch entry, or by pre-sampling one independent finite-interval walk per branch and then conditioning each of their exit sides.

Translate one such walk to start at 1 in \([0,m+1]\). For \(q>0\) let \(\cosh\kappa=e^q\). The conditional Laplace transforms \(A_m(q)\), \(B_m(q)\) of its absorption time given exit at 0 or \(m+1\), respectively, are
\[
 A_m(q)=\frac{m+1}{m}\frac{\sinh(\kappa m)}{\sinh(\kappa(m+1))},\qquad
 B_m(q)=(m+1)\frac{\sinh\kappa}{\sinh(\kappa(m+1))}.
 \tag{3}
\]
Indeed the two defective transforms before conditioning solve \(h(i)=e^{-q}[h(i-1)+h(i+1)]/2\) with respective boundary data \((1,0)\), \((0,1)\), and the endpoint probabilities are \(m/(m+1)\), \(1/(m+1)\). For \(q=-a<0\), replace the hyperbolic sines by sines with \(\cos\kappa=e^{-a}\), provided \(\kappa(m+1)<\pi\). That condition gives \(e^a\cos(\pi/(m+1))<1\) for the spectral radius of the killed transition times \(e^a\), from the elementary discrete sine eigenvectors of the path matrix (for \(m=1\) the matrix is zero). Thus the exponential moments are finite in this range and the same recurrence is valid for them.

Let \(Z_k\) be the law of \(\tau/k^2\) conditional on termination on branch \(k\ge1\). Take \(q=\theta/k^2\) in (3), fixed \(\theta>0\), and \(z_k=k\kappa\to z=\sqrt{2\theta}\). We have
\[
 \log A_m(q)=-\int_m^{m+1}\big[\kappa\coth(\kappa u)-1/u\big]\,du.
\]
Writing the integrand as \(k^{-1}[z_k\coth(z_k u/k)-k/u]\), the bracket is a continuous function of \(u/k\) after its removable value zero at the origin. The arguments \((m_j+v)/k\) converge uniformly to \(s j/k\) for \(j<k\), \(0\le v\le1\). The Riemann sum gives
\[
 \prod_{j<k} A_{m_j}(\theta/k^2)
 \longrightarrow
 \exp\left[-\int_0^1\big(z\coth(zsu)-1/(su)\big)\,du\right]
 = \left[\frac{sz}{\sinh(sz)}\right]^{1/s}.
\]
The final factor \(B_{m_k}(\theta/k^2)\) tends to \(sz/\sinh(sz)\).

There is a \(\theta_0>0\) with \(\sup_{k\ge1}\mathbb E e^{\theta_0 Z_k}<\infty\). In the sine version of (3) take \(q=-\theta_0/k^2\), so \(\kappa=O(\sqrt{\theta_0}/k)\). As \(m_j+1\le C_x k\) for \(j\le k\), choose \(\theta_0\) small so that \(\kappa(m_j+1)<\pi/4\) throughout. The successful log factors are now integrals of \(1/u-\kappa\cot(\kappa u)\), bounded by \(C\kappa^2u\) pointwise. Summing over \(j<k\) is uniformly bounded since \(\sum_{j<k}(m_j+1)=O_x(k^2)\). The last sine ratio is bounded by \(\kappa(m_k+1)/\sin(\kappa(m_k+1))\). This proves the exponential moment claim and tightness; the just-computed Laplace transform identifies every subsequential limit, hence \(Z_k\Rightarrow Z_s\). The limit has an exponential moment by Fatou and has no atom at zero because its transform tends to zero as \(\theta\to\infty\).

## 2. Mixing the branch scales

The duration conditional on the fixed branch \(k=0\) has an exponential moment by (3), and its weighted tail contributes \(o(t^{-\alpha})\). For the rest put \(n=\sqrt t\). Define on \([k/n,(k+1)/n)\), \(k\ge1\), the step function
\[
 n^{1+1/s}p_k\,\Pr\{Z_k>(n/k)^2\},
\]
and set it to zero on \((0,1/n)\). Its integral is \(t^\alpha\sum_{k\ge1}p_k\Pr\{Z_k>t/k^2\}\). At almost every \(y>0\) its limit is \((M/s)y^{-1-1/s}\Pr(Z_s>y^{-2})\): the thresholds converge to \(y^{-2}\), and the exceptional atoms of \(Z_s\) give at most countably many \(y\). Also \(p_k\le C k^{-1-1/s}\), and the uniform exponential bound dominates the step function by
\[
 C\, y^{-1-1/s}e^{-\theta_0/y^2},
\]
because \(k/n\le y\le2k/n\) on its \(k\)-th cell. This is integrable at zero and infinity, quantitatively excluding both very small and very large branch indices relative to \(\sqrt t\). Thus the limit integral is, by the substitution \(z=y^{-2}\),
\[
 \frac{M}{s}\int_0^\infty y^{-1-1/s}\Pr(Z_s>y^{-2})\,dy
 =\frac{M}{2s}\int_0^\infty z^{\alpha-1}\Pr(Z_s>z)\,dz
 =M\,\mathbb E Z_s^\alpha .
\]
This proves (1) with a strictly positive finite coefficient.

At \(s=1/2\), let \(a_0=\lceil x/2\rceil\), \(a_1=\lceil(x+1)/2\rceil\). The even and odd branch products telescope separately and give \(P_{2j}=a_0a_1/[(a_0+j)(a_1+j)]\), so \(M=4a_0a_1\). Expansion of the transform at zero gives \(\mathbb E Z_s=(s^2+s)/3=1/4\) at \(s=1/2\). Since \(\alpha=1\), this gives (2).

For a nonaxial starting point, the original §3 first gives a finite-interval walk to the boundary or to a deterministic axial point. This prelude has an exponential tail, and the probability \(p>0\) of reaching that point is positive by a finite all-I run. Conditional on that event, future coins are fresh. The same coefficient is therefore multiplied by \(p\): for each fixed \(0<\delta<1\), lower-bound by \(p\) times the axial tail at \(t\), upper-bound by \(p\) times that tail at \((1-\delta)t\) plus the exponential prelude tail at \(\delta t\), and then let \(\delta\downarrow0\).

A focused search for the named distance strategies, wedge duration and the exact critical tail found the original strict mean result and unrelated continuum cone tails, not the equivalent (1).
