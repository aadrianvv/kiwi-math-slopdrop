# Sharp power envelope for centered-walk LIS under a moment assumption

Let \(S_0=0,S_j=X_1+\cdots+X_j\) for iid real \(X_i\), and let \(L_N\) be the longest weakly increasing subsequence of \(S_0,\dots,S_{N-1}\), as in [Angel–Balka–Peres](https://arxiv.org/abs/1407.2860). Write \(b_N=\mathbb E L_N\).

**Moment bound.** If \(\mathbb EX_1=0\), \(X_1\) is nondegenerate, and \(\mathbb E|X_1|^q<\infty\) for some \(1<q\le2\), then
\[
 b_N\le C_{X,q}N^{1/q}\log^3(2+N),\qquad
 \limsup_N\frac{\log L_N}{\log N}\le 1/q \quad\text{a.s.}          \tag{1}
\]
The power \(1/q\) is optimal over this class for every such \(q\): for \(1<q<2\) a centered skip-free-to-the-right law with negative tail of order \(x^{-q}(\log x)^{-2}\) has finite \(q\)-th moment and both logarithmic exponents equal to \(1/q\).

**Attraction laws.** If a centered law is in the domain of attraction of the normal distribution, including infinite variance, then both logarithmic exponents exist and equal \(1/2\). The same holds for any symmetric nondegenerate law having every moment of order \(q<2\), with no attraction hypothesis. If a centered law is in the domain of attraction of a spectrally negative \(\alpha\)-stable law for \(1<\alpha<2\), both logarithmic exponents exist and equal \(1/\alpha\). For the exact symmetric \(\alpha\)-stable walk with \(1<\alpha<2\), \(b_N\le C_\alpha N^{1/\alpha}\log^3(2+N)\). Together with symmetry, the upper and lower logarithmic exponents in this symmetric range squeeze to \(1/2\) as \(\alpha\uparrow2\); we do not prove existence of a single ordinary exponent at each fixed symmetric \(1<\alpha<2\).

**Positioning.** [Angel–Balka–Peres, Theorem 1 and §5](https://arxiv.org/pdf/1407.2860v3#page=17) treat centered finite positive variance. The [main centered-walk result (P5a)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5a-centered-walks.md) improves that finite-variance bound, and we specifically use its Gaussian monotone-unit-bin upper estimate. Thus (1) at \(q=2\) is only a weaker consequence in a known scope. [P5c](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5c-oscillating-exponents.md) treats oscillations in *logarithmic factors* at fixed power \(1/2\) for finite-variance singular laws; nothing here determines those factors in the infinite-variance setting. [Pemantle–Peres §6](https://arxiv.org/pdf/1602.02207#page=9) instead obtain lower powers for small symmetric stable indices, and [Mendonça §3](https://arxiv.org/pdf/1610.02709#page=5) gives empirical estimates for real heavy-tailed walks. The added claims here are the sharp moment-to-power envelope below order two, the normal-attraction extension, and the exact asymmetric stable-attraction conclusion. Targeted searches did not locate these scopes. These statements complement rather than replace the separate fixed symmetric index-at-most-one and ultra-fat endpoint results.

## 1. A Brownian unit-cell count

For standard Brownian motion \(W\) let \(A_M\) be the maximum number of the consecutive closed unit cells \([j,j+1]\), \(0\le j<M\), in which one may choose one witness each, so that the values at the witnesses are nondecreasing. At shared endpoints both cells may use the same time. For every fixed \(p\ge1\),
\[
                 \|A_M\|_p\le C_p\sqrt M\log^2(2+M).             \tag{2}
\]
Here is the exact comparison with [the established main-project Gaussian unit-bin upper bound](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/supporting/sharpwalk/upper.md). Outside \(O(M^{-3})\) probability, on every cell the displacement from its left endpoint is at most \(R=C\sqrt{\log(2+M)}\), by reflection and the union bound. Subsequence witnesses can then be moved left to their cell starts, with every pair in the resulting time order violating nondecrease by at most \(2R\). In the integer parts of these Gaussian samples a downward difference is at most \(2R+1\). Retain a largest residue class modulo an integer strictly larger than \(2R+1\) and of order \(1+R\). Equal residues and the downward-error bound force that class of integer parts to be nondecreasing. Its mean maximum length is \(O(\sqrt M\log^{3/2}(2+M))\) by the cited unit-bin bound, and the exceptional event contributes \(O(M^{-2})\). This proves the \(p=1\) version of (2).

To get other \(p\), stop at the first whole-cell prefix at which its count reaches \(u=\lceil2\mathbb E A_M\rceil\). Prefix-optimum events are measurable at the last cell endpoint (one can use compactness of the closed witness cells and continuity). The count increases by at most one per cell. The remaining-cell count is bounded in law by a fresh size-\(M\) count, by independent increments and translation invariance, and the full count is bounded by the sum of prefix and remaining counts. Thus \(\Pr(A_M\ge j u)\le2^{-j}\) by iteration, which implies (2). The same argument for ordinary walk prefixes gives the geometric tail in units of \(1+b_N\); ties cause no difficulty.

## 2. Brownian time change with a heavy observation clock

Use the randomized two-barrier Skorokhod embedding (the [Breiman–Hall construction in Obłój, §3.4](https://arxiv.org/pdf/math/0401114#page=14), also used in the existing centered-walk project for bounded increment laws). For clarity, write \(\mu_\pm(da)=\Pr(\pm X_1\in da)\) restricted to \(a>0\), and \(m_+=\mathbb E(X_1)_+=\mathbb E(X_1)_-\in(0,\infty)\). Draw a pair \((a,b)\) with subprobability law \((a+b)\mu_+(da)\mu_-(db)/m_+\); the remaining probability is \(\Pr(X_1=0)\) and corresponds to duration zero. Otherwise observe Brownian motion at its first exit from \((-b,a)\) relative to its last observation. The upper exit has probability \(b/(a+b)\), which verifies exactly the required \(\mu_+\); the lower exit similarly gives \(\mu_-\). Refresh the pair independently each time. The observation spacings \(\tau_i\ge0\) are iid by the strong Markov property. Write \(T_j=\sum_{i\le j}\tau_i\), so the observed positions are \(W(T_j)\).

Put \(s=q/2>1/2\). Conditionally on the two barriers, Doob's \(L^q\) inequality for the Brownian martingale stopped at its exit and the Burkholder–Davis–Gundy inequality give
\[
 \mathbb E \tau_i^s\le C_q\,\mathbb E\sup_{t\le\tau_i}|W(t)-W(0)|^q
                  \le C'_q\,\mathbb E|X_1|^q.
\]
Indeed each conditional stopped martingale is bounded and closed by its exit value; apply the inequalities first through bounded times and then pass to the limit. Integrate over barriers; the zero-duration choice contributes zero. As \(s\le1\), \(\mathbb ET_N^s\le N\mathbb E\tau_1^s\).

There is a fixed positive probability of an observation spacing \(>1\) for a nondegenerate centered law. An interval of Brownian time of length at most one can contain only a consecutive run of observations whose intervening spacings are all \(\le1\). By independence and a union bound, outside \(O_X(N^{-3})\) probability all such runs contain at most \(C_X\log(2+N)\) observations. This includes any repeated zero-time observations. Taking one witness per occupied unit cell yields the pathwise bound \(L_N\le C_X\log(2+N) A_{\lfloor T_N\rfloor+1}\) on this spacing event. We bound its expectation without assuming independence between \(W\) and \(T_N\).

Let \(M=\lceil N^{1/s}\rceil\) and split the clock into \(T_N\le M\) and dyadic bands \(2^jM<T_N\le2^{j+1}M\), \(j\ge0\). On the latter its probability is at most \(C_{X,q}2^{-js}\) by Markov. Choose \(p>1\) so large that \(s(1-1/p)>1/2\). For a band, Hölder and (2) give the contribution bound
\[
 C_{X,q,p}\sqrt M\,2^{j/2}\big(\log(2+M)+j\big)^2\,2^{-js(1-1/p)} .
\]
This series converges, uniformly after division by \(\sqrt M\log^2(2+M)\). The first band uses (2) directly. Adding the spacing exceptional contribution at most \(O(N^{-2})\) proves the mean in (1). Markov on dyadic \(N\) applied with an arbitrarily small extra power and Borel–Cantelli, followed by monotonicity between dyadics, proves the almost-sure exponent upper bound.

For an exact symmetric stable walk one can reach the endpoint power \(1/\alpha\) *with* the displayed logarithm, rather than take moments \(q\uparrow\alpha\). Take an independent positive-stable subordinator of index \(\alpha/2\) as the clock with its scale chosen so \(W(T_1)\) has characteristic function \(e^{-|u|^\alpha}\), and sample at its integer times. Its spacings are iid as above, and \(T_N\stackrel{\rm law}=N^{2/\alpha}T_1\). Since \(\alpha/2>1/2\), \(T_1\) has a moment of some order \(r>1/2\) (integrate its Laplace transform against \(s^{-1-r}\) using the formula for positive fractional moments). Independence of this clock and \(W\) allows (2) to be averaged directly, giving \(\mathbb E A_{\lfloor T_N\rfloor+1}\le C_\alpha N^{1/\alpha}\log^2(2+N)\). The same spacing loss gives the asserted stable mean upper bound.

## 3. Ladder lower bound, exact attraction powers and sharpness

A useful general lower estimate requires only \(\liminf_{j\to\infty}\Pr(S_j>0)\ge\rho>0\). With \(T_+=\inf\{j\ge1:S_j>0\}\) the strict first ascending ladder time, [Sparre Andersen–Spitzer's fluctuation identity](https://doi.org/10.1090/S0002-9947-1956-0079851-X) for the running maximum at zero gives
\[
       \sum_{j\ge0} z^j\Pr(T_+>j)
       = \exp\left(\sum_{j\ge1}\frac{z^j}{j}\Pr(S_j\le0)\right),
                    \qquad 0<z<1 .
\]
The strict passage and weak complementary inequality allow atoms without modification. For any \(0<\epsilon<\rho\) its right side is at most \(C_\epsilon(1-z)^{-(1-\rho+\epsilon)}\). Taking \(z=1-1/j\) and using monotonicity of the survival probabilities gives \(\Pr(T_+>j)\le C_\epsilon j^{-\rho+\epsilon}\). Successive strict ladder waiting times are iid. The first \(k=\lfloor c_\epsilon N^{\rho-\epsilon}\rfloor\) fit within \(N-1\) with probability bounded below: by the tail estimate the probability any exceeds \(N-1\) is \(O(c_\epsilon)\), and by summing the same tail up to \(N-1\) and using Markov the probability that the truncated sum exceeds the horizon is \(O(c_\epsilon)\) as well. Choose \(c_\epsilon\) small. Their successive record heights give an increasing chain. This proves \(\liminf\log b_N/\log N\ge\rho\). For the almost-sure lower bound, on \(N=2^j\) use \(2^{\lfloor\sqrt j\rfloor}\) consecutive blocks of equal size. Their scores are independent and each reaches its stated lower bound with probability bounded below. All failing has summable probability, block size is \(N^{1-o(1)}\), and monotonicity fills between dyadic sizes. Let \(\epsilon\downarrow0\).

For centered Gaussian attraction, the classical [Feller domain-of-attraction theorem, XVII.5.2–3](https://www2.math.uu.se/~svantejs/papers/sjN12.pdf#page=26) gives convergence to a centered normal under deterministic positive scaling without further centering, since the increments have mean zero. It also gives slowly varying \(H(x)=\mathbb E[X_1^2{\bf1}_{|X_1|\le x}]\). This implies every moment \(q<2\): on each dyadic band \([x,2x)\), \(\mathbb E[|X_1|^q; x\le|X_1|<2x]\le x^{q-2}H(2x)\), a summable dyadic bound by slow variation. Thus \(\rho=1/2\) gives the ladder lower, and use (1) with \(q\uparrow2\) for the upper. In the symmetric almost-second-moment class without attraction, use Erdős–Szekeres and sign symmetry to obtain \(b_N\ge\sqrt N\) (allow weak order to handle ties), then the geometric prefix tail and independent blocks give the almost-sure \(1/2\) lower in the same manner.

For attraction to a spectrally negative stable law of index \(1<\alpha<2\), the same domain-of-attraction theorem gives all moments \(q<\alpha\) and convergence without a location shift when the increment mean is zero, after division by the stable scale. Its positivity parameter is \(\rho=1/\alpha\). To see this explicitly, normalize the limiting characteristic exponent to \(-|t|^\alpha[1+i\,\operatorname{sgn}(t)\tan(\pi\alpha/2)]\); put \(c=-\tan(\pi\alpha/2)>0\). The sine-integral formula for the sign (use exponential damping first) gives
\[
 \Pr(Y>0)-\tfrac12
 =\frac{1}{\pi}\int_0^\infty e^{-t^\alpha}\sin(c t^\alpha)\frac{dt}{t}
 =\frac{\arctan c}{\pi\alpha}
 =\frac1\alpha-\frac12 .
\]
For the middle equality substitute \(t^\alpha\) and differentiate the elementary exponential sine integral with respect to \(c\); the positive-order strict continuity ensures no atom at zero. Thus the original walk's positivity converges to \(1/\alpha\); combine the ladder lower and (1) for \(q\uparrow\alpha\).

Finally fix \(1<q<2\). Choose a positive integer \(Y\) with \(\Pr(Y\ge m)\asymp m^{-q}(\log m)^{-2}\), regularly varying with this exact power and log factor (take this formula with a fixed constant for all sufficiently large \(m\)). Put \(X=1\) with probability \(\mathbb E Y/(1+\mathbb E Y)\), and \(X=-Y\) otherwise. Then \(\mathbb EX=0\) and \(\mathbb E|X|^q<\infty\) by tail summation. The positive tail is bounded and the negative tail is regularly varying; Feller's tail-balance theorem gives attraction to the spectrally negative \(q\)-stable law. This law attains the upper exponent \(1/q\) by the preceding argument. Alternatively its integer increments are skip-free upwards, so first visits of all positive levels up to the maximum give an increasing chain of the stable scale, which has exponent \(1/q\). For \(q=2\) simple symmetric walk already supplies sharpness. No optimal logarithmic factor in (1) is asserted.
