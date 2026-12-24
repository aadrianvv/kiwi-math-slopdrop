# Sharp worst-case posterior gap concentration over all bounded-rate supports

Research manuscript. This is an **absolute-error** result for [Aldous's Bayesian graph Laplacian question (i)](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), in a uniform class. There is no regularity, girth, expansion or lower-rate assumption. Concentration around a mean must be distinguished from approximation to the true gap.

## 1. Experiment and quantifiers

Fix $A>0$ and $\beta\ge0$. For each $n$, let $\mathcal G_n(A)$ consist of deterministic simple connected graphs on $n$ vertices with **known support** and true rates $0<a_e\le A$ on the edges; nonedges stay zero and receive no samples. For arbitrary $t=t_n>0$, on each edge independently take
$$
 N_e\sim\mathrm{Pois}(t a_e),\qquad
 W_e\mid\mathcal N\sim\mathrm{Gamma}(N_e+1,\mathrm{rate}\ p),\qquad
 p=t+\beta,\qquad\mathcal N=(N_e)_e ,
 \tag{1}
$$
with conditional independence of the weights. The normalized flat posterior at positive times has $\beta=0$; the proper Exp(1) prior has $\beta=1$. As noted in [the base manuscript](PROOF.md), the printed density factor on the problem page is not normalized; no claim about a coupling between these two conventions or across times is needed here.

Write $L_w=\sum_e w_e b_e b_e^*$ for the positive unnormalized Laplacian on counting measure, with $b_e=\mathbf1_i-\mathbf1_j$ for either orientation of $e=ij$. Set
$$
 X=\lambda_2(L_W),\qquad g(\mathcal N)=\mathbb E[X\mid\mathcal N],\qquad
 b=\frac{1+tA}{p},\quad
 v=\frac{1+2tA}{p^2},\quad v_{\rm post}=\frac{1+tA}{p^2}.
$$
Here $v$ is the variance of one unconditional weight at the maximal rate $A$, and $v_{\rm post}$ its expected conditional variance. All unconditioned expectations include both counts and posterior draws.

**Theorem.** For **every** sequence $t_n>0$,
$$
 \frac{\sup_{G\in\mathcal G_n(A)}\operatorname{Var}_G X}{n v}
       \longrightarrow1,\qquad
 \frac{\sup_{G\in\mathcal G_n(A)}\mathbb E_G\operatorname{Var}_G(X\mid\mathcal N)}
          {n v_{\rm post}}
       \longrightarrow1 .
 \tag{2}
$$
In particular the following three conditions are equivalent:
* $t_n/n\to\infty$;
* for every $\epsilon>0$, $\sup_G\mathbb P_G(|X-\mathbb E_G X|>\epsilon)\to0$;
* for every $\epsilon,\delta>0$,
$$
 \sup_G\mathbb P_{G,\mathcal N}\Big(
   \mathbb P_G(|X-g(\mathcal N)|>\epsilon\mid\mathcal N)>\delta\Big)\to0.
 \tag{3}
$$

The same criterion holds for the corresponding vanishing worst-case mean squared errors. When the criterion fails, a specific family of supports below defeats even an arbitrary count-measurable choice of center in (3). This includes bounded observation times and sequences tending to zero in either convention. The criterion is **not** necessary for each particular graph sequence, nor does it address relative concentration.

## 2. Two elementary variance inequalities

For a gamma variable $Z$ of shape $k>0$ and rate $p$, with density $f$, and a Lipschitz function $h$,
$$
 \operatorname{Var}(h(Z))\le \frac1p\mathbb E[Z|h'(Z)|^2].
 \tag{4}
$$
In the independent-pair formula for the variance integrate over $x<y$ and bound $(h(y)-h(x))^2$ by $(y-x)\int_x^y |h'(s)|^2\,ds$. The coefficient of $|h'(s)|^2$ after interchanging integrals is
$$
 \int_{x<s<y}(y-x)f(x)f(y)\,dx\,dy
   =\int_s^\infty(y-k/p)f(y)\,dy=s f(s)/p,
$$
by differentiating $s f(s)$. Likewise for $Z\sim\mathrm{Pois}(\mu)$ one has
$$
 \operatorname{Var}(h(Z))\le\mu\,\mathbb E[(h(Z+1)-h(Z))^2].
 \tag{5}
$$
In the analogous sum, the coefficient of the squared difference at integer $k$ is $\sum_{j>k}(j-\mu)\mathbb P(Z=j)=\mu\mathbb P(Z=k)$. Both bounds tensorize for independent inputs by the ordinary product variance inequality, obtained by conditioning on the coordinates successively and applying Jensen. These are standard weighted Poincaré inequalities; the short proofs specify the constants.

Let $f_W$ be a measurable real unit minimizing vector of the Laplacian form on the orthogonal complement of the constants. For example take the first nonzero projection of a coordinate basis vector onto the minimizing eigenspace and normalize. Put $r_e=|b_e^* f_W|^2$. Increasing one weight by $z\ge0$ changes $X$ by an amount between zero and $zr_e$, by testing with the original vector. Each coordinate function is Lipschitz since $r_e\le2$, and at every point of two-sided differentiability its partial derivative equals $r_e$ by the same test in both directions. The conditional product laws have densities, so the derivative identity holds almost surely, without an assumption on eigenvalue simplicity. By (4),
$$
 \mathbb E\operatorname{Var}(X\mid\mathcal N)
       \le p^{-1}\mathbb E\sum_e W_e r_e^2 .
 \tag{6}
$$

For (5) applied to the count function $g$, adding one to $N_e$ can be coupled by adding an independent rate-$p$ exponential to $W_e$ and leaving the other draws unchanged. Thus
$$
 0\le g(\mathcal N+\mathbf1_e)-g(\mathcal N)
       \le p^{-1}\mathbb E[r_e\mid\mathcal N].
$$
Jensen and the product Poisson inequality give
$$
 \operatorname{Var}(g(\mathcal N))
   \le \frac{t}{p^2}\mathbb E\sum_e a_e r_e^2
   \le \frac{tA}{p^2}(n+3).
 \tag{7}
$$
Indeed for every real unit vector $f\perp\mathbf1$,
$\sum_{i<j}(f_i-f_j)^4=n\sum_i f_i^4+3\le n+3$ by expansion. All variance computations are integrable by the linear trace bound. The calculation uses the minimum on the fixed mean-zero space, not a differentiability claim for an arbitrary ordered eigenvalue at a tie.

## 3. Sharp weighted upper bound

Set $Y_e=W_e/b$, $R=\max_e Y_e$, and $D=\max_i\sum_{e\ni i}Y_e$. Uniformly in true rates, times and supports,
$$
 \mathbb E R=O(\log n),\qquad
 \mathbb E D\le n+O(\sqrt{n\log n}).
 \tag{8}
$$
To verify this, write $m_*=1+tA$. The gamma mixture gives for $0\le s\le1/2$
$$
 \log\mathbb E e^{sY_e}
   =-\log(1-s/m_*)+t a_e\,\frac{s/m_*}{1-s/m_*}
   \le s+C s^2 .
$$
The linear coefficient is at most one and the quadratic remainder is uniformly bounded since $1+t a_e\le m_*$. For $R$ use the exponential moment at $1/2$ and at most $n^2$ edges. For $D$ sum independent log mgfs along each row, then bound the expected maximum by $n+Cns+(\log n)/s$ and choose $s=\sqrt{(\log n)/n}$ for large $n$.

Deterministically for **every** real unit vector $f$, writing $Y_{ij}=0$ on nonedges,
$$
 \begin{split}
 \sum_{i<j}Y_{ij}(f_i-f_j)^4
 &\le D\sum_i |f_i|^4
      +4\sum_i |f_i|^3\sum_j Y_{ij}|f_j|
      +6R\sum_{i<j} f_i^2 f_j^2\\
 &\le D+4\sqrt{RD}+3R .
 \end{split}
$$
Here $\sum_i |f_i|^3\le1$ and each row has squared Euclidean norm at most $RD$. This estimate allows $f$ to depend on every weight. By Cauchy–Schwarz and (8), (6) is at most
$$
 \frac bp\big(n+O(\sqrt{n\log n})\big)
     =v_{\rm post}\big(n+O(\sqrt{n\log n})\big).
 \tag{9}
$$
Adding (7) by the law of total variance gives the corresponding upper bound $v(n+O(\sqrt{n\log n}))$. This proves both upper estimates of (2) with uniform remainders.

## 4. One exceptional vertex in a clique

Fix $0<\theta<1$. Let the support consist of a clique on $n-1$ vertices and a further vertex $x$ adjacent to $m=\lfloor\theta(n-1)\rfloor$ of them, forming a set $S$. Let $R_0$ be the remaining $\ell=n-1-m$ clique vertices. Use true rate $A$ on all present edges. For sufficiently large $n$ the graph is connected and $m,\ell>0$. The unit-weight gap is $m$, with unit eigenvector
$$
 f_x=\sqrt{\ell/(\ell+1)},\quad
 f_i=0\ (i\in S),\quad
 f_i=-1/\sqrt{\ell(\ell+1)}\ (i\in R_0).
$$
Direct substitution gives the eigenvalue and orthogonality to constants. The third eigenvalue is at least $n-1$ by adding positive edge forms to the disjoint clique and isolated vertex. Thus the unit gap is simple and separated.

Let $L_0$ denote this unit Laplacian, $\Delta=L_W-bL_0$, and $Q=\langle f,L_W f\rangle$. We claim, uniformly in all $t>0$,
$$
 \|X-Q\|_{L^2}=O_\theta(\sqrt v),\qquad
 \left\|X-\left(bm+\sum_{i\in S}(W_{xi}-b)\right)\right\|_{L^2}
       =O_\theta(\sqrt v).
 \tag{10}
$$

Write $\xi_e=W_e-b$. The centered weights are independent with variance $v$ and uniformly bounded standardized sixth moments. Indeed for $j\ge2$ their $j$th cumulants are
$$
 \frac{(j-1)!+j!\,tA}{p^j}
$$
by the log mgf. Dividing by $v^{j/2}$ gives bounded cumulants for $2\le j\le6$, hence bounded standardized moments through order six. In particular $\sqrt v\le b$. Write $\Delta$ as a centered diagonal row-sum matrix minus the symmetric matrix with centered off-diagonal edge entries and zeros elsewhere. Then
$$
 \mathbb E\|\Delta\|^6=O(n^4 v^3).
 \tag{11}
$$
For the diagonal use the sum of sixth moments of $n$ row sums, each $O(n^3v^3)$ by expanding and using that every surviving index occurs at least twice. For the symmetric off-diagonal matrix its norm to the sixth power is bounded by the trace of its sixth power. Each closed walk contributing nonzero expectation uses at most three distinct edges, therefore at most four vertices, with expectation $O(v^3)$ by Hölder. There are $O(n^4)$ such walks. Also
$$
 \mathbb E\|\Delta f\|^4=O(m^2 v^2).
 \tag{12}
$$
Indeed each coordinate of $\Delta f=\sum_e \xi_e b_e(b_e^* f)$ is a linear combination of independent centered variables. Its fourth norm squared is bounded by a constant times $v$ times the sum of squared coefficients in that coordinate. Summing these bounds by the triangle inequality in $L^2$ for the squared coordinates gives a bound $O(v\sum_e\|b_e\|^2 |b_e^*f|^2)=O(vm)$ for the $L^2$ norm of $\|\Delta f\|^2$.

Put $g_0=b(n-1-m)=b\ell$. On $\|\Delta\|\le g_0/4$, the block on $\mathbf1^\perp\cap f^\perp$ lies above $X$ by at least $g_0/2$, since $X\le Q\le bm+g_0/4$. Scalar Schur elimination thus gives
$$
 0\le Q-X\le 2\|\Delta f\|^2/g_0 .
$$
On the complement, $0\le Q-X\le2\|\Delta\|$ by the variational principle. Hence (11)–(12) give
$$
 \mathbb E|Q-X|^2
 \le 4g_0^{-2}\mathbb E\|\Delta f\|^4
     +4(4/g_0)^4\mathbb E\|\Delta\|^6
 =O_\theta(v^2/b^2+v^3/b^4)=O_\theta(v).
$$
Finally
$$
 Q-bm=\frac{\ell}{\ell+1}\sum_{i\in S}\xi_{xi}
       +\frac{1}{\ell(\ell+1)}\sum_{i\in S,\ j\in R_0}\xi_{ij}.
$$
Replacing this by $\sum_{i\in S}\xi_{xi}$ has squared error in expectation
$v(m/(\ell+1)^2+m\ell/(\ell^2(\ell+1)^2))=O_\theta(v/n)$.
This proves (10).

## 5. Sharpness and distributional necessity at all times

The approximation (10) shows that $(X-\mathbb E X)/\sqrt{mv}$ differs in $L^2$ by $o(1)$ from the standardized sum of the $m$ centered incident weights. Hence its variance tends to one, and it converges in distribution to $N(0,1)$ by the uniform fourth-moment bound and the triangular-array central limit theorem. The same is true of $(X-bm)/\sqrt{mv}$ in distribution. There is no requirement that $t$ tend to infinity.

Subtract the conditional expectation given $\mathcal N$ in (10), using the $L^2$ contraction of this centering operation. Thus
$$
 \left\|X-g(\mathcal N)-
       \sum_{i\in S}\big(W_{xi}-(N_{xi}+1)/p\big)\right\|_{L^2}
       =O_\theta(\sqrt v)=o(\sqrt{m v_{\rm post}}).
 \tag{13}
$$
The incident sum on the left after the minus sign has variance $m v_{\rm post}$ by conditional independence and centering. Consequently $\mathbb E\operatorname{Var}(X\mid\mathcal N)/(m v_{\rm post})\to1$ as well. For each fixed $\theta<1$ these lower bounds give asymptotic fractions $\theta$ of both benchmarks in (2). Taking $\theta\uparrow1$ **after** $n\to\infty$ proves sharpness of the suprema in (2).

More precisely, let $K=m+\sum_{i\in S}N_{xi}$, so $K-m\sim\mathrm{Pois}(mtA)$ and
$$
 K/(m(1+tA))\to1
 \quad\text{in probability, since }
 \operatorname{Var}(K)/(m(1+tA))^2\le1/m.
$$
Conditionally the centered sum in (13) has law $(\mathrm{Gamma}(K,1)-K)/p$ with unit rate. Since $K\ge m\to\infty$, the ordinary normal approximation for sums of unit exponentials and the preceding ratio give conditional convergence after scaling by $\sqrt{m v_{\rm post}}$ to $N(0,1)$ in probability over the data, uniformly in the CDF argument. The conditional probability of a scaled error exceeding any fixed positive tolerance in (13) tends to zero in probability by Markov and the tower property. Comparing the two CDFs at this tolerance and using uniform continuity of the Gaussian CDF $\Phi$ gives
$$
 \sup_{z\in\mathbb R}
 \left|\mathbb P\!\left(\frac{X-g(\mathcal N)}{\sqrt{m v_{\rm post}}}\le z
                   \,\middle|\,\mathcal N\right)-\Phi(z)\right|
 \ \longrightarrow0
 \quad\text{in probability over }\mathcal N .
 \tag{14}
$$
In particular two conditionally independent posterior replicas sharing the counts have difference divided by $\sqrt{2m v_{\rm post}}$ converging to $N(0,1)$, by conditional product convergence. Conditional fluctuations use $v_{\rm post}$, not the larger annealed variance $v$.

For fixed positive $A$ and fixed $\beta\ge0$, both $nv$ and $n v_{\rm post}$ tend to zero exactly when $t/n\to\infty$. Sufficiency of the probability conclusions follows from the uniform variance upper bounds and Markov, applied twice in the conditional case. Conversely, if $t/n$ does not tend to infinity, pass to a subsequence $t\le Cn$ for some finite $C>0$. On that subsequence $m v_{\rm post}$ and $mv$ are bounded away from zero. Indeed $(1+tA)/(t+\beta)^2\ge c_{A,\beta}/(1+t)$ for $t>0$ with $c_{A,\beta}>0$. This includes $t\to0$, whether the flat law diverges in scale or the proper prior remains bounded.

Fix any $\theta\in(0,1)$ on this subsequence. A real interval of length $2\epsilon$ after standardization has length at most $2\epsilon$ divided by the positive lower bound for the respective standard deviation scale. Its Gaussian probability is uniformly bounded away from one, independently of its center. The unconditional CLT, whose CDF convergence is uniform by continuity, rules out concentration within $\epsilon$ of any deterministic center. By (14), with probability tending to one over counts the conditional probability of lying in such an interval is also bounded away from one, uniformly over all centers, even count-dependent centers. Endpoint atoms cause no issue by using left limits of CDFs. Thus the two claimed convergence conditions fail. This completes the theorem.

The result is a worst-case statement over known bounded-rate supports. It gives no lower bound on the observation time for concentration on a particular sparse family. Uniform recovery of the true eigenvalue, rather than concentration around a mean, is a different question.
