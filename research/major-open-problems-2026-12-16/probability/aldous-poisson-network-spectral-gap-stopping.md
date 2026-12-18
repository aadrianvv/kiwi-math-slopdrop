# Aldous's Poisson-network stopping rule at the minimax observation scale

**Theorem.** On a finite connected weighted undirected graph with \(n\ge2\), let \(a_{ij}\ge0\) be unknown, and observe independent Poisson processes with these rates (zero rates are allowed). Let \(L=\sum_{i<j}a_{ij}(e_i-e_j)(e_i-e_j)^{\mathsf T}\), with gap \(\lambda>0\) on the mean-zero subspace. Let \(L_t\) be the same Laplacian for the raw counts \(N_{ij}(t)\), and let \(\widehat\lambda(t)=\lambda_2(L_t)/t\). For \(0<\epsilon\le1/2\), \(0<\delta\le1/8\), the explicit stopping rule
\[
 K=256\epsilon^{-2}\log(2n/\delta),
 \qquad T=\inf\{t:\lambda_2(L_t)\ge K\}
 \tag{1}
\]
satisfies
\[
 \mathbb P_a\!\left(\left|\frac{\widehat\lambda(T)}{\lambda}-1\right|
             \le\epsilon\right)\ge1-\delta,\qquad
 \mathbb E_a T\lesssim\frac{\log n+\log(1/\delta)}{\lambda\epsilon^2}.
 \tag{2}
\]
More precisely \(T\) lies within a relative \(\epsilon/4\) of \(K/\lambda\) with the same probability. This observation-time order is minimax sharp: for \(n\ge5\), \(0<\epsilon\le1/16\), \(0<\delta\le1/8\), **any** sequential estimator that is uniformly \((\epsilon,\delta)\)-valid on connected rate assignments has, even on the known \(n\)-vertex star support with all rates equal to \(a>0\) (\(\lambda=a\)),
\[
 \mathbb E_a T\gtrsim\frac{\log n+\log(1/\delta)}{a\epsilon^2}.
 \tag{3}
\]
The lower bound allows arbitrary estimators, not only the empirical gap, and independent randomization. All comparison constants are absolute.

**Exact original and priority.** [Aldous, *Some Conceptual Issues Regarding Networks*, 2015, slide 19](https://bpb-us-e1.wpmucdn.com/sites.mit.edu/dist/7/1272/files/2020/01/2015_Presentation_Aldous.pdf#page=19) explicitly asks for a stopping rule such that the empirical spectral gap divided by the true gap is close to 1 with high probability, regardless of true edge rates, in exactly this simultaneous independent meeting-count model. The positive-Laplacian convention here simply drops his minus sign on the generator. [Aldous–Li, *A framework for imperfectly observed networks*, J. Stat. Phys. 170 (2018), §4.1](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf#page=15) asks a different, earlier-observation-time connectivity question on an observed giant component; no solution of that question is claimed. Aldous’s separate Bayesian posterior problem is also not being claimed. The ordinary matrix Laplace inequalities used below are [Tropp (2012), Theorem 3.6](https://arxiv.org/pdf/1004.4389#page=12); the new statement is the sample-clock threshold with a matching sequential lower bound. Targeted searches by the exact question, model, and added minimax order did not identify an intervening solution; priority is provisional.

## 1. Concentration in the two required directions

Work throughout on \(\mathbf1^\perp\). Write \(B_{ij}=(e_i-e_j)(e_i-e_j)^{\mathsf T}\), so its nonzero eigenvalue is 2. The Poisson matrix moment-generating function gives, for \(\theta>0\),
\[
 \log \mathbb E e^{-\theta N_{ij}(t)B_{ij}}
 =t a_{ij}(e^{-\theta B_{ij}}-I)
 =-\tfrac12 (1-e^{-2\theta})t a_{ij} B_{ij}.
\]
Using the matrix Laplace bound for the maximum eigenvalue of \(-L_t\) and the dimension \(n-1\) of this restriction gives
\[
 \mathbb P\bigl(\lambda_2(L_t)\le(1-u)t\lambda\bigr)
 \le(n-1)\exp(-t\lambda u^2/4),\qquad 0<u<1.
 \tag{4}
\]
In detail, take \(\theta=-\frac12\log(1-u)\) in
\((n-1)\exp\{t\lambda[\theta(1-u)-(1-e^{-2\theta})/2]\}\), then use \(u+(1-u)\log(1-u)\ge u^2/2\).

For the opposite inequality no matrix upper-tail estimate or top eigenvalue is needed. Fix any deterministic unit eigenvector \(v\in\mathbf1^\perp\) of the **true** \(L\) for \(\lambda\). Then \(\lambda_2(L_t)\le\sum_{ij} N_{ij}(t)c_{ij}\), where \(c_{ij}=(v_i-v_j)^2\in[0,2]\) and \(\sum a_{ij} c_{ij}=\lambda\). Convexity gives \(\sum a_{ij}(e^{\theta c_{ij}}-1)\le \lambda(e^{2\theta}-1)/2\). Scalar Chernoff with \(\theta=\frac12\log(1+u)\) yields
\[
 \mathbb P\bigl(\lambda_2(L_t)\ge(1+u)t\lambda\bigr)
 \le\exp(-t\lambda u^2/6),\qquad 0<u\le1,
 \tag{5}
\]
using \((1+u)\log(1+u)-u\ge u^2/3\) on this range.

## 2. Stopping without a premature-stop union bound

The raw count Laplacian increases in the positive-semidefinite order, each observation adding a matrix of norm 2; with probability one no two observations are simultaneous. Thus its gap is nondecreasing and \(K\le\lambda_2(L_T)<K+2\) at the first crossing. Connectivity and the finite-dimensional Poisson laws of large numbers give \(L_t/t\to L\) almost surely, so \(T\) is finite almost surely.

Let \(\alpha=\epsilon/4\), \(t_\pm=(1\pm\alpha)K/\lambda\). A crossing by \(t_-\) requires the upper-tail event \(\{\lambda_2(L_{t_-})\ge K\}\); failure to cross by \(t_+\) requires the lower-tail event \(\{\lambda_2(L_{t_+})<K\}\). Apply (5) with \(u=\alpha/(1-\alpha)\) and (4) with \(u=\alpha/(1+\alpha)\), respectively. Their total probability is at most \(n\exp(-K\epsilon^2/96)\le\delta\). Hence outside that event
\[
 \frac1{1+\alpha}
 \le \frac{\widehat\lambda(T)}{\lambda}
 \le \frac{1+2/K}{1-\alpha};
\]
the bounds lie in \([1-\epsilon,1+\epsilon]\) since \(K\ge4/\epsilon\). There is no optional application of a fixed-time concentration bound here; monotonicity reduces the data-dependent stop to two deterministic-time events.

For \(t\ge2K/\lambda\), (4) with \(u=1/2\) bounds \(\mathbb P(T>t)\) by \((n-1)e^{-t\lambda/16}\). Integrating past \(2K/\lambda\) yields \(\mathbb E T\le 2K/\lambda+16(n-1)e^{-K/8}/\lambda\), proving (2).

## 3. Matching sequential lower bounds even on a known star

Let \(P_0\) denote the all-\(a\) star, of true gap \(a\). Let \(P_i\) be the same support with the single edge to leaf \(i\) changed to \(b=(1-8\epsilon)a\), \(i=1,\dots,n-1\); all rates remain positive. On this star, the subspace of functions supported on the \(n-2\) ordinary leaves and summing to zero has eigenvalue \(a\), of multiplicity \(n-3\). The constant vector has eigenvalue zero. The two remaining eigenvalues are the roots of
\[
 p(x)=x^2-[(n-1)a+2b]x+nab.
\]
For instance the trace after removing the \(a\)'s is \((n-1)a+2b\), and the product identity follows from the tree matrix theorem (or directly the three-variable eigenvalue equations for the center, ordinary leaves, exceptional leaf). Now \(p(b)=b(a-b)>0\), \(p(a)=-(n-2)a(a-b)<0\), and \(p'(x)\le-(n-3)a\) for \(b\le x\le a\). The smaller root is the gap and is at most \(b+(a-b)/(n-3)\le(1-4\epsilon)a\). Thus a relatively accurate estimate is above \(\tau_0=(1-2\epsilon)a\) under \(P_0\) and below it under every \(P_i\).

For a fixed time \(t\) the complete path law on \([0,t]\) has \(P_i\)-to-\(P_0\) likelihood ratio \(Z_i=e^{(a-b)t}(b/a)^{N_i(t)}\): conditional on the count, the event times have the same uniform order-statistic law. The likelihood ratios are independent under \(P_0\), of mean one and second moment \(\exp((a-b)^2t/a)\). Consequently the equal mixture \(\bar P=(n-1)^{-1}\sum_iP_i\) on this observation interval satisfies
\[
 \chi^2(\bar P\|P_0)=\frac{\exp((a-b)^2t/a)-1}{n-1}.
 \tag{6}
\]
The same formula holds if an independent common randomization seed is included. Put \(t_0=(128a\epsilon^2)^{-1}\log(n-1)\); then the right side is \((\sqrt{n-1}-1)/(n-1)\le1/4\), hence the total-variation distance is at most \(1/4\).

For a uniformly valid sequential procedure, the event \(A_t=\{T\le t,\ \text{reported estimate}>\tau_0\}\) is measurable by time \(t\). Under \(P_0\), \(P_0(A_t)\ge P_0(T\le t)-\delta\); under every \(P_i\), \(P_i(A_t)\le\delta\). Applying (6) at \(t_0\) gives \(P_0(T\le t_0)\le2\delta+1/4\le1/2\). Thus \(E_0T\ge t_0/2\). In particular this lower bound controls stopping on the equal-rate star, not merely on a least-favorable exceptional input.

For the confidence term compare \(P_0\) and any one \(P_i\). It suffices to consider \(E_0T<\infty\). On data stopped at \(T\wedge m\) the \(P_0\)-to-\(P_i\) log likelihood ratio is
\[
 N_i(T\wedge m)\log(a/b)-(a-b)(T\wedge m)
\]
by the bounded stopping-time likelihood-ratio identity (the fixed-time likelihood-ratio process is a martingale under \(P_i\)). Its \(P_0\)-expectation is \([a\log(a/b)-a+b] E_0(T\wedge m)\) by the stopped Poisson compensator. The event \(A_m\) is measurable on this stopped data. For large \(m\) it has probability at least \(3/4\) under \(P_0\) and at most \(\delta\) under \(P_i\), by validity and \(P_0(T<\infty)=1\). Data processing for the binary experiment gives KL at least \(\frac34\log(1/\delta)-\log2\gtrsim\log(1/\delta)\). But \(a\log(a/b)-a+b\lesssim a\epsilon^2\) since \(8\epsilon\le1/2\). This proves \(E_0T\gtrsim a^{-1}\epsilon^{-2}\log(1/\delta)\). Combine with the preceding \(t_0/2\) bound to get (3). No assumption about the estimator’s behavior on late or even nonstopping histories under the alternative is needed for this truncated likelihood argument.