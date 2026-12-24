# Entry mergers and mean episode durations at exceptional critical Erdős–Rényi levels

Let \(G_n(t)\), \(t\in\mathbb R\), be stationary dynamical Erdős–Rényi with independent rate-one refresh to Bernoulli \(1/n\) at each edge, and let \(L_n(t)\) be its largest component order. Take an integer threshold \(k=k_n\) with
\[
 A=k/n^{2/3}\longrightarrow\infty,\qquad A=o(n^{1/12}),\qquad s=n^2/k^2,\quad r=A^3 .
\]
This includes the exceptional levels \(k\sim\beta n^{2/3}(\log n)^{1/3}\) for every fixed \(\beta>0\). Let \(\Lambda_n\) be the stationary intensity per time unit of upcrossings into \(\{L_n\ge k\}\) from its complement, and take stationary **entry Palm** probability at such an upcrossing, i.e. weight paths by the number of upcrossings and shift the chosen upcrossing to time zero. If \(i\ge j\) are the two component sizes just before their merger creates the upcrossing, and \(D_n\) is the time to the next exit, then
\[
 \begin{split}
 \Lambda_n &\sim \frac{2}{3\sqrt{2\pi}}\,n^{1/3}A^{1/2}e^{-A^3/8},\\
 \left(\frac{k-i}{s},\frac{j}{s}\right)
   &\ \Rightarrow\ 
  \frac{3}{4\sqrt{2\pi}}
   e^{3x/8-y/2} y^{-3/2}{\bf1}_{\{0<x<y\}}\,dx\,dy,\\
 \mathbb E^\uparrow D_n &\sim 2n^{-1/3}A^{-2}.
 \end{split}
 \tag{1}
\]
The same bivariate law describes the two splitting sizes at a stationary Palm downcrossing by reversibility. In any fixed time interval of duration \(\Delta\), the expected total number of changes of the exceptional indicator is \(2\Delta\Lambda_n\).

**Scope and priority.** The second question of [Roberts–Şengül (2018), preprint §1.1, pp. 2–3](https://arxiv.org/pdf/1610.06000#page=2) asks what the exceptional-time set looks like and explicitly considers the number of changes of its indicator. They obtain divergence in distribution in a range via Jonasson–Steif; the result here addresses stationary entry intensity, the local geometry of the threshold-crossing merger, and mean contiguous episode length, not that set's Hausdorff limit. [Bhamidi–Budhiraja–Ray (2026), §1](https://arxiv.org/pdf/2612.07606#page=3) identify persistence and clustering as issues their sharp dynamical maximum does not settle. [Fernley–Kolesnik–Roberts (2026)](https://arxiv.org/abs/2612.13603) study the largest size and inter-size Hausdorff limsup. We use [Roberts (2018), Theorems 1(b), 2(b) and Proposition 4](https://arxiv.org/pdf/1610.05485#page=2) for the static large-component estimates. The duration in (1) is the mean of a whole uninterrupted episode **from its entrance** under the entry Palm law. It is not the longest episode, its limiting duration distribution, or the length of the time-size-biased episode containing a uniformly sampled exceptional instant.

## 1. Entry count and reduction to a static pair

Let \(N_i\) be the number of size-\(i\) components at a stationary time and \(m=n-i\). A genuine upcrossing adds one cross edge between two distinct components of sizes \(i\ge j\), with \(i<k,\ j<k,\ i+j\ge k\), and no other component already of size \(\ge k\). Each of the \(ij\) absent cross edges flips open at rate \(1/n\). For \(i>j\), the expected number of pairs of such components, before the condition on the other components, is
\[
             \mathbb E_n N_i\,\mathbb E_{m,1/n}N_j .
 \tag{2}
\]
Indeed sum over a size-\(i\) component's vertex set; conditional on it being a component the graph on its complement is still an independent \(G(m,1/n)\). When \(i=j\), use \(N_i(N_i-1)/2\) for unordered pairs, so (2) is multiplied by \(1/2\). Conditional on the specified two sets both being components, the graph outside the two is also fresh, and the extra condition that it contain no component of size \(\ge k\) has probability \(1-o(1)\) uniformly over all pairs. It is bounded below by \(1-\Pr_{n,1/n}(L_n\ge k)\) by vertex-monotone coupling. Hence the intensity measure on entry pair statistics is computed, up to multiplicative \(1+o(1)\) for any nonnegative test, by summing \(ij/n\) times (2) with the equal-size factor. If \(Z\) is a uniform vertex's component size in \(G(m,1/n)\), then \(j\mathbb E_{m,1/n}N_j=m\Pr(Z=j)\).

For \(i\in[k/2,k]\), Roberts's Proposition 4 gives uniformly, writing \(u=i/n^{2/3}\),
\[
 \mathbb E_n N_i=(1+o(1))\frac{\sqrt i}{\sqrt{8\pi}\,n}e^{-u^3/8}.
 \tag{3}
\]
The source error here is \(O(i^4/n^3+n^{2/3}/i+n^{-1/10})=o(1)\). We first discard \(i\le0.9k\) (the merge condition already forces \(i\ge k/2\)). Put \(v=(k-i)/n^{2/3}\), so both \(u,v\) are comparable to \(A\). For the fresh \(m\)-vertex graph, the parameter of Roberts's Theorem 2(b) is \(\lambda'=-i m^{1/3}/n\) and its normalized threshold is \(a'=(k-i)/m^{2/3}\). Its exponent \(G_{\lambda'}(a')=a'(a'-2\lambda')^2/8\) is
\[
 G_{\lambda'}(a')=\frac18 v(v+2u)^2+O(A^4 n^{-1/3}).
\]
The prefactor in the rooted tail is \(O(n^{-1/3}A^{-1/2})\), since \(G_{\lambda'}'(a')\asymp A^2\); the relative errors are \(o(1)\) in our range and the additive error is exponentially small in \(n^{1/4}\). Summing over all possible partner sizes \(j\) just takes a rooted tail bound:
\[
 \sum_{j\ge k-i} \frac{ij}{n}\mathbb E_n N_i\,\mathbb E_{m,1/n}N_j
       =\frac{im}{n}\mathbb E_n N_i\,\Pr_{m,1/n}(Z\ge k-i).
\]
The sum of exponents for the two factors is at least \((1/8+c)r+o(1)\) on this far range for an absolute \(c>0\), because \(u^3+v(v+2u)^2=(u+v)^3+uv(u+v)\) and \(u+v=A\). The entire far sum is \(O(n^{1/3}A^2e^{-(1/8+c)r})\) plus the negligible additive errors, hence \(o(n^{1/3}A^{1/2}e^{-r/8})\). This handles the equal-size boundary (which always has \(i=j<k\), and when \(i>0.9k\) is also covered by the large-partner bound below). There is no factor two in the strictly ordered-pair contribution.

## 2. Tight weighted pair summation and the inner limit

For \(i>0.9k\), let \(q=k-i\ge1\). Exploration of \(Z\) is stochastically dominated by the total progeny \(T\) of a Poisson Galton–Watson process with mean \(\mu_i=-m\log(1-1/n)\). One can realize each binomial candidate bit as the indicator of a nonzero independent Poisson variable of mean \(-\log(1-1/n)\), using at most \(m\) per processed vertex. For large \(n\), \(\mu_i<1\). The Borel mass formula \( \Pr(T=z)=e^{-\mu_i z}(\mu_i z)^{z-1}/z! \) and Stirling give
\[
                   \Pr(T=z)\le C z^{-3/2} e^{-c_* z/s},\qquad c_*>3/8 .
 \tag{4}
\]
For example one may take \(c_*=0.39\) for all large \(n\), since \(s(\mu_i-1-\log\mu_i)\ge0.9^2/2-o(1)\) and \(\mu_i\to1\) uniformly. Meanwhile (3) and \(k^3-(k-q)^3\le3k^2q\) give
\[
  \frac{im}{n}\mathbb E_n N_i
      \le C A^{3/2}e^{-r/8}\exp(3q/(8s)).
 \tag{5}
\]
The basic normalized rate scale is \(A^{3/2}\sqrt s\,e^{-r/8}=n^{1/3}A^{1/2}e^{-r/8}\). To bound entries with \(j/s\ge M\), use (4) for \(Z\ge\max(q,Ms)\), then sum (5) over \(q\) and exchange the nonnegative sums. Since \(\sum_{q\le z} e^{3q/(8s)}\le z e^{3z/(8s)}\), the normalized bound is
\[
  \frac C{\sqrt s}\sum_{z\ge Ms} z^{-1/2}\exp(-(c_*-3/8)z/s),
\]
which tends to zero as \(M\to\infty\) uniformly in the limit. The event \(q/s\ge M\) is included in this tail by \(j\ge q\). Next, both \(j/s\le\delta\) entries and the \(q/s\le\delta\) boundary are bounded by summing \(q\le\delta s\) and dropping the partner-size restriction other than \(Z\ge q\). Since \(\sum_{z\ge q}z^{-3/2}\le C q^{-1/2}\), this is at most \(C\sqrt{\delta}\) on the normalized scale. These bounds use stochastic domination only for tails, not for individual point probabilities.

For \(q/s\) in a fixed compact interval, the finite measures \(\sqrt s\,\Pr(Z/s\in dy)\) restricted away from \(y=0\) converge uniformly in the following sequential sense:
\[
                    \sqrt s\,\Pr(Z/s\in dy)\ \longrightarrow\
             \frac1{\sqrt{2\pi}} y^{-3/2} e^{-y/2}\,dy .
 \tag{6}
\]
Here \(i=k-O(s)=k(1-O(1/r))\), and the dominating Borel law has this limit by Stirling and (4), for tails starting at any fixed positive threshold, even if the threshold converges to that value. A matching lower on such tails follows from tree components alone. Indeed for any \(z/s\) in a compact subset of \((0,\infty)\), the probability that the uniform vertex sits in a tree of size \(z\) equals
\[
 \binom{m-1}{z-1} z^{z-2}n^{-(z-1)}
     (1-1/n)^{z(m-z)+\binom z2-(z-1)} .
\]
Divide this by the Borel mass at mean \(m/n\). The log ratio is
\[
 \sum_{\ell=1}^{z-1}\log(1-\ell/m)
 +\left(z(m-z)+\binom z2-(z-1)\right)\log(1-1/n)+mz/n
 = O\!\left(\frac{i z^2}{n^2}+\frac{z^3}{n^2}+\frac zn\right)=o(1),
\]
uniformly on the compact range. Both Borel means have \(s(\mu-1-\log\mu)\to1/2\), so tree sums over any such compact interval after multiplication by \(\sqrt s\) converge to its limiting integral. Exhausting the upper tail by compact intervals matches the Borel upper bound. This proves tail convergence at every positive point and hence (6), without assuming arbitrary stochastic domination bounds single-point masses.

Also, for \(x=q/s\) in a fixed compact interval,
\[
 \frac{im}{n}\mathbb E_n N_i
 = (1+o(1))\,\frac{A^{3/2}}{\sqrt{8\pi}}\,
        e^{-r/8} e^{3x/8} .
 \tag{7}
\]
This is (3) and the uniform expansion \((k-q)^3/n^2=r-3x+O(1/r)\). For compactly supported continuous tests away from the zero boundaries, combine (6) and (7), keeping \(j\ge q\), to perform a Riemann sum in \(x\) of spacing \(1/s\). There is no ambiguity on \(y=x\), since the limiting measure in (6) has no atom there, even along a moving positive threshold. More explicitly the inner limit for any convergent \(x_n\) in the compact follows from (6) and continuity of the test; compactness gives uniform error. The constraints \(j\le i\) and \(j<k\) hold automatically on the retained compact \(j/s\) ranges since \(k/s=r\to\infty\). Dividing the entry intensity measure by \(n^{1/3}A^{1/2}e^{-r/8}\), its weak limit on the full quadrant, by the two discarded-tail estimates and §1, is
\[
     \frac{1}{4\pi} e^{3x/8-y/2}y^{-3/2}{\bf1}_{\{0<x<y\}}\,dx\,dy .
 \tag{8}
\]
The integral of the part after \(1/(4\pi)\) is
\[
 \frac83\int_0^\infty y^{-3/2}(e^{-y/8}-e^{-y/2})\,dy
        =\frac{8\sqrt\pi}{3\sqrt2}.
\]
Thus (8) gives the intensity and its Palm normalization in (1), including the exact constants. Under stationarity its reversibility partner deletes the edge that split this unique threshold-exceeding component; it gives the same sorted split law at downcrossings and equal intensity of the two kinds of changes.

## 3. Episode mean from the stationary entry formula

At each finite \(n\) the finite-state graph process is stationary irreducible, so each indicator-one interval has finite endpoints almost surely in both time directions (for the allowed \(k\) at large \(n\) the indicator is nonconstant). The entry point process is simple and stationary. A time belongs to the exceptional set if and only if it belongs to a unique half-open interval starting with an entry and ending at its next exit, up to deterministic-time null endpoint events. The stationary Palm formula, or Fubini applied to this disjoint time coverage, yields
\[
 \Pr(L_n(0)\ge k)=\Lambda_n\int_0^\infty \Pr^\uparrow(D_n>u)\,du
                 =\Lambda_n\,\mathbb E^\uparrow D_n .
\]
No renewal independence of different episodes is used. Roberts's Theorem 1(b), at \(\lambda=0\), gives \(\Pr(L_n(0)\ge k)\sim [4/(3\sqrt{2\pi})] A^{-3/2}e^{-r/8}\). Dividing by the first line of (1) proves the stated mean. All statements are about stationary intensities and their Palm laws, including levels likely not to be reached in a unit window. For rate-\(c\) refresh the intensities simply multiply by \(c\) and durations divide by \(c\).
