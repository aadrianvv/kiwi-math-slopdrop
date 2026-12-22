# Fixed geometric step drops cannot attain the anytime Cramér–Rao MSE constant

Proposed proof, 18 December 2026; independently checked by a second internal reader. [Pasupathy–Honnappa–Hunter (2019), Algorithm 1 and Question 2, p. 309](https://pubsonline.informs.org/doi/pdf/10.1287/stsy.2019.0046#page=3) propose shrinking a constant stochastic-approximation step by a fixed factor \(\beta\) at adaptive stopping times, and ask whether a \(\beta\) achieves the Cramér–Rao lower bound. Their preceding derivation uses mean squared error. For the raw iterates at all deterministic sample counts, the answer is negative already on the one-dimensional Gaussian quadratic. The loss in the best anytime constant is of order \((1-\beta)^2\) as \(\beta\uparrow1\); this is a statistical-constant obstruction, not a rate obstruction.

## 1. Model and theorem

For the objective \(f_\theta(x)=(x-\theta)^2/2\) and fixed \(\sigma>0\), the oracle at iteration \(k+1\) returns \(x-Z_{k+1}\) at \(x=X_k\), where \(Z_i\) are independent \(N(\theta,\sigma^2)\). This is within the scalar strongly convex, smooth, additive-noise setting of the original problem. Observing the oracle output and \(X_k\) is equivalent to observing \(Z_{k+1}\). The information benchmark in MSE is \(\sigma^2/k\), attained by the sample mean.

Fix \(h_0^*>0\) and \(\beta\in(0,1)\). Allow every predictable schedule for the raw recursion
\[
 X_{k+1}=(1-h_k)X_k+h_k Z_{k+1},\qquad
 h_k\in\{h_0^*\beta^j:j\ge0\},\quad h_{k+1}\le h_k .
 \tag{1}
\]
The start can be any deterministic \(X_0\); independent algorithmic randomization is allowed. Predictable means that \(h_k\) may use the first \(k\) observations and the algorithm's independent random seed, but not \(Z_{k+1}\). Thus this includes arbitrary observation-adapted shrink times of Algorithm 1, even allowing skipped grid levels.

**Theorem.** There is an absolute \(c>0\) such that for every nondegenerate compact interval \(I\subset\mathbb R\), every rule (1) satisfies
\[
 \limsup_{k\to\infty}\frac{k}{|I|}\int_I
       \mathbb E_\theta (X_k-\theta)^2\,d\theta
 \ \ge\ \sigma^2[1+c(1-\beta)^2].
 \tag{2}
\]
In particular, no such rule is pointwise MSE-efficient at every \(\theta\) of any interval; in fact the set where \(k\mathbb E_\theta (X_k-\theta)^2\to\sigma^2\) is meagre. Conversely a deterministic schedule on the same grid satisfies, for all fixed \(\theta\),
\[
 \limsup_{k\to\infty}\frac{k}{\sigma^2}\mathbb E_\theta(X_k-\theta)^2
 \ \le\ 1+\bigl((1-\beta)/\beta\bigr)^2 .
 \tag{3}
\]
No statements about special stopped output times, averaging, or distributional convergence without control of second moments are made.

## 2. Posterior error and an energy that survives adaptive shrink times

Give \(\Theta\) the uniform prior on \(I\), independent of the random seed. Let \(\mathcal F_k\) contain the first \(k\) observations and the seed, and let \(M_k\) and \(V_k\) be the conditional mean and variance of \(\Theta\). Write \(D_k=X_k-M_k\) and \(a_k=V_k/(\sigma^2+V_k)\). Set \(\xi_{k+1}=Z_{k+1}-M_k\). Conditional on \(\mathcal F_k\), this innovation is centered with variance \(\sigma^2+V_k\). The posterior increment \(\Delta M_k=M_{k+1}-M_k\) is centered and
\[
 \mathbb E[\Delta M_k\,\xi_{k+1}\mid\mathcal F_k]
 =\mathbb E[(\Theta-M_k)\xi_{k+1}\mid\mathcal F_k]=V_k .
\]
The first equality is the tower property with the \(\mathcal F_{k+1}\)-measurable innovation; the second uses the independent next oracle noise. Thus \(\Delta M_k=a_k\xi_{k+1}+U_{k+1}\) with centered \(U_{k+1}\) conditionally orthogonal to \(\xi_{k+1}\). By (1),
\[
 \mathbb E[D_{k+1}^2\mid\mathcal F_k]
 \ge (1-h_k)^2D_k^2+\sigma^2(h_k-a_k)^2 .
 \tag{4}
\]

Fix a positive real block scale \(m\) and put \(v_k=\max(h_k,1/m)\) on that block. This is nonincreasing along every path even when its change uses \(Z_{k+1}\), so \(D_{k+1}^2/v_{k+1}\ge D_{k+1}^2/v_k\) pathwise. Using (4) and \(h_k/v_k\le1\) gives
\[
 \mathbb E[D_{k+1}^2/v_{k+1}]
 \ge \mathbb E[D_k^2/v_k]-2\mathbb E D_k^2
         +\sigma^2\,\mathbb E[(h_k-a_k)^2/v_k].
 \tag{5}
\]
This truncated inverse-step energy is the key: a large adaptive step cannot hide its noise input through faster contraction. For integers \(u\le w\) in the block, telescope and use \(1/v_{w+1}\le m\):
\[
 m\mathbb E D_{w+1}^2+2\sum_{k=u}^w\mathbb E D_k^2
 \ge \sigma^2\sum_{k=u}^w\mathbb E[(h_k-a_k)^2/v_k].
 \tag{6}
\]

The Gaussian likelihood gives the posterior \(N(\overline Z_k,\sigma^2/k)\) truncated to \(I\). Almost surely the true parameter is in the interior and \(\overline Z_k\to\Theta\), so its standardized truncation endpoints tend to \(-\infty,+\infty\). Dominated integration of the normal first and second moments yields \(kV_k\to\sigma^2\) and \(ka_k\to1\) almost surely. Moreover \(k\mathbb E V_k\le\sigma^2\) by comparing the posterior estimator to the sample mean, and Fatou gives \(k\mathbb E V_k\to\sigma^2\). The exact Bayes risk decomposition is \(\mathbb E(X_k-\Theta)^2=\mathbb E D_k^2+\mathbb E V_k\).

## 3. Geometric holes and pointwise consequences

Put \(r=1-\beta\) and \(t_j=(h_0^*\beta^j)^{-1}\). First let \(\beta\ge1/2\). For a large \(j_0\), take \(m=t_{j_0}\) and stop at \(t_{j_1}\), the first grid time at least \(2m\), so \(2m\le t_{j_1}\le4m\). Each interval
\[
 [\,t_j(1+r/4),\ t_{j+1}(1-r/4)\,],\qquad j_0\le j<j_1 ,
\]
has length \((3-\beta)/4\) of its grid gap. There are at least \(m/3\) integer observation counts in their union for all sufficiently large \(m\), since the number of gaps here depends only on the fixed \(\beta\). For each such \(k\), every allowed \(h\) has \(|kh-1|\ge r/4\): either \(h\ge 1/t_j\) or \(h\le 1/t_{j+1}\). On the event \(|ka_k-1|\le r/8\), whose probability tends to one uniformly over the tail of integer counts, it follows that \(|h_k-a_k|\ge r/(8k)\). If \(h_k\le2/m\), then \(v_k\le2/m\) and \(k\le4m\), so \((h_k-a_k)^2/v_k\ge r^2/(2048m)\). If \(h_k>2/m\), then \(a_k\le (1+r/8)/m\le(17/32)h_k\) and \(v_k=h_k\), giving the same lower bound. Therefore the right side of (6) for \(u=\lceil m\rceil,\ w=\lfloor t_{j_1}\rfloor\) is at least \(c_0\sigma^2r^2\) for an absolute \(c_0>0\) and large \(m\). When \(\beta<1/2\), simply take \(m=t_{j_0}\) and the block to \(2m\); for \(5m/4\le k\le3m/2\) every allowed \(h\) has \(|kh-1|\ge1/4\). The same estimates give a positive absolute lower bound and hence the bound with \(r^2\).

The left side of (6) is at most a universal constant times \(\max_{u\le k\le w+1} k\mathbb E D_k^2\), since \(m/(w+1)\le1\) and the harmonic sum extends across a factor of at most four. Such blocks go to infinity. Together with the posterior variance limit this proves (2); the constant is independent of the length or location of \(I\), of the initial grid level, and of the stopping rule. In fact the same block proof applies if a procedure was told a horizon and defined through the block's end: it forces some bad count in the block, not necessarily its last count.

To turn the local integrated gap into a pointwise obstruction, fix the algorithm and put \(r_k(\theta)=k\mathbb E_\theta(X_k-\theta)^2\). These are continuous functions of \(\theta\): the finite history has Gaussian product density, the update rule is a fixed measurable function of that history and independent randomness, and the bounded steps give a finite-\(k\) upper bound \(C_k(1+|X_0|+\sum_{i\le k}|Z_i|)\) on \(|X_k|\). This is dominated in the density integral on every compact parameter set. For any \(0<d<c\sigma^2(1-\beta)^2\), each closed set
\[
 F_\ell=\bigcap_{k\ge\ell}\{\theta:r_k(\theta)\le\sigma^2+d\}
\]
has empty interior by (2) on a compact subinterval of any supposed interior. Their union is meagre and contains every point of pointwise MSE efficiency. Thus the obstruction cannot be evaded by moving bad parameter sets so as to obtain efficiency at every point of an interval.

## 4. Matching order and a general grid criterion

For all large \(k\), take the smallest grid element at least \(1/(k+1)\). This is a deterministic nonincreasing schedule with \(1/(k+1)\le h_k<1/[\beta(k+1)]\). Its transitions eventually skip no level because the ratios of successive benchmark steps tend to one; any finite prefix needed to join the rule has no effect on the assertion. For deterministic steps, writing \(d_k=\mathbb E_\theta(X_k-\theta)^2/\sigma^2-1/k\), direct expansion gives
\[
 d_{k+1}=(1-h_k)^2d_k+(1+1/k)(h_k-1/(k+1))^2 .
\]
Eventually \(h_k\le1\), so
\[
 (k+1)^2|d_{k+1}|\le k^2|d_k|+(1+1/k)((1-\beta)/\beta)^2.
\]
Summing proves (3). Thus the fixed-ratio excess constant is quadratic in \(1-\beta\) up to absolute factors near one.

More generally, allow arbitrary nonincreasing jumps in a deterministic set of levels \(g_0>g_1>\cdots\downarrow0\). Anytime raw MSE efficiency throughout an interval is possible in this scalar experiment **if and only if** \(g_{j+1}/g_j\to1\). For necessity, a subsequence with \(g_{j+1}/g_j\le\rho<1\) has separated count windows \([(1+\delta)m,(1+2\delta)m]\) for \(m=1/g_j,\ \delta=(1-\rho)/8\): levels at least \(g_j\) give \(kh\ge1+\delta\), and levels at most \(g_{j+1}\) give \(kh\le(1+2\delta)\rho\le1-\delta\). Apply (6) across \([m,2m]\), paying the same constants with a gap depending on \(\rho\). For sufficiency, the deterministic ceiling schedule has \((k+1)h_k\to1\). The last display's increment is then \(o(1)\), giving \(k|d_k|\to0\). This sufficiency allows skipping levels for general grids.

## 5. Prior and scope

[Yousefian–Nedić–Shanbhag (2011/2012)](https://doi.org/10.1016/j.automatica.2011.09.043) develop cascading adaptive steplength rules and convergence theory; [Pasupathy’s 2023 presentation](https://ww2.amstat.org/meetings/jsm/2023/onlineprogram/abstract.cfm?sid=1623&tid=1623-p1) discusses stationarity-based adaptive convergence and rates. [Ge–Kakade–Kidambi–Netrapalli (2019), Theorems 4 and 15](https://arxiv.org/pdf/1904.12838#page=7) prove a condition-number-dependent anytime limsup bound on expected last-iterate loss for different quadratic instances. The present theorem concerns the exact information constant on a scalar condition-number-one Gaussian family, with arbitrary predictable shrink decisions and a matching dependence on the fixed ratio. It addresses Question 2 in the mean-squared-error interpretation developed immediately before that question, not asymptotic distribution alone, averaged output, a horizon-only guarantee, or the other questions in the note.
