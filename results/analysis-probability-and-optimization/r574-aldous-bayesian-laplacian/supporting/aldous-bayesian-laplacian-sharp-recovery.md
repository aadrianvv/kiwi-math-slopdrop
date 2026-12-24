# Sharp observation horizons for Aldous's Bayesian graph Laplacian

Research manuscript. Independently checked internally; not externally refereed. All probabilistic claims refer to one-time laws, not a chosen joint coupling across times.

## 1. Model and results

On a fixed known support \(E\) of a connected, finite, undirected simple graph, let the true edge rates be \(a_e>0\). Observe independent counts \(N_e\sim\mathrm{Poisson}(ta_e)\). In the Bayesian resampling stage use independent \(\mathrm{Exp}(1)\) priors, giving independent conditional draws \(X_e\mid N_e\sim\mathrm{Gamma}(N_e+1,1+t)\), with the second argument the rate. The true weights remain deterministic when probability is taken over counts and posterior draws. Let
\[
L=\sum_e a_e b_e b_e^\top,\quad \widehat L_t=\sum_e X_e b_e b_e^\top,\qquad b_e=\mathbf e_i-\mathbf e_j\quad(e=ij).
\]
Write \(\lambda,\widehat\lambda_t\) for their smallest positive eigenvalues on the perpendicular complement of constants.

[Aldous's exact open-problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html) asks both whether the sampled gap concentrates near its expectation and how long it takes to approach the true gap; it specifies independent \(\mathrm{Exp}(1)\) weights at \(t=0\). The printed density \(t^{-1}p(N_e;st)\) has mass \(t^{-2}\), not one. Repairing just its normalization at \(t>0\) gives the improper flat-prior posterior \(\mathrm{Gamma}(N_e+1,t)\), whereas the valid \(\mathrm{Exp}(1)\) prior above is consistent also at \(0\). The flat-prior variant for \(t>0\) is obtained from ours by multiplying all weights, and hence the gap, by \((1+t)/t\): the growing-time thresholds below are the same. The known-support posterior does not assign prior weights to nonedges. Neither the original density nor just its repair specifies a joint coupling in \(t\). [Aldous–Li (2018), §§1.2, 4.1](https://www.stat.berkeley.edu/~aldous/Papers/aldous_li.pdf#page=4) discusses the log-sized observation scale and a different frequentist, generally disconnected graph with zero weight on unobserved edges; it does not give the Bayesian limits here.

**Worst-case theorem.** Fix \(a>0\), allow arbitrary connected supports on \(n\) vertices with \(a_e\ge a\), and set \(I(x)=(1-\sqrt{x})^2\) for \(0<x<1\). For every such graph,
\[
\Pr(\widehat\lambda_t/\lambda\le x)
 \le (n-1)\exp\{a(\sqrt{x}-x)-ta I(x)\}. \tag{1}
\]
Also, \(\widehat\lambda_t/\lambda\le1+o_{\mathbb P}(1)\) uniformly over these graphs as \(t\to\infty\). Along \(ta/\log n\to c\in[0,\infty]\), the optimal uniform lower envelope in probability is
\[
\beta(c)=
\begin{cases}
0,&0\le c\le1,\\
(1-c^{-1/2})^2,&1<c<\infty,\\
1,&c=\infty.
\end{cases} \tag{2}
\]
Precisely, for every \(\delta>0\) the probability of ratio \(<\beta(c)-\delta\) tends uniformly to zero; stars of constant true rate \(a\) have ratio converging in probability to \(\beta(c)\). For \(0<\eta<1\) the sharp leading time for uniform fixed relative tolerance \(\eta\) is therefore \(\log n/[a(1-\sqrt{1-\eta})^2]\), in the sense of any fixed multiplicative excess or deficit (not at equality). Uniform relative consistency holds exactly when \(t/\log n\to\infty\).

**Path theorem.** On the path with \(n\) vertices and unit true edge rates, set
\[
r(t)=(1+t)\mathbb E\!\left[\frac{\mathbf 1_{\{P_t\ge1\}}}{P_t}\right],\quad
s(t)=(1+t)e^{-t},\quad D_n(t)=r(t)+s(t)\log n,\qquad P_t\sim\mathrm{Poisson}(t),
\]
with zero in the quotient at \(P_t=0\). Uniformly for any deterministic choice \(t=t_n\ge0\),
\[
n^2D_n(t)\widehat\lambda_t\ \longrightarrow\ \pi^2
\quad\text{in probability and every fixed }L^p,\ p\ge1. \tag{3}
\]
In particular the sampled gap concentrates *relatively* about its expectation for every such sequence. If \(b_n=\log\log n+\log\log\log n\) and \(t=b_n+u+o(1)\), the ratio to the unit true gap tends to \(1/(1+e^{-u})\). At \(t-b_n\to\pm\infty\) the limits are respectively \(1\) and \(0\); on paths relative recovery holds exactly when \(t-b_n\to+\infty\).

**Nonconcentration and a positive criterion.** For every fixed \(t\ge0\), on a star with \(n\) vertices and constant true rate \(a\), \((n-1)(1+t)e^{-ta}\widehat\lambda_t\Rightarrow\mathrm{Exp}(1)\), with convergence of expectations. The same failure of relative concentration occurs on some uniformly bounded-degree simple graphs of unit rates and uniformly positive true gaps. Conversely, for unit rates and maximum edge leverage \(\rho_n\) satisfying \(\rho_n\log n\to0\), there is relative consistency and concentration at every observation scale, including \(t=0\). The star, bounded-degree, and leverage proofs are below.

## 2. Exact uniform lower envelope

For one edge of rate \(v>0\) its draw has the representation
\[
X=\frac{E_0+\sum_{i=1}^{N} E_i}{1+t},\qquad
E_i\stackrel{\mathrm{iid}}{\sim}\mathrm{Exp}(1),\quad N\sim\mathrm{Poisson}(tv)
\]
independent. For \(Y=X/v\) and \(z>0\), the Laplace transform is
\[
M_v(z)=\mathbb E e^{-zY}=
 [1+z/((1+t)v)]^{-1}\exp[-tv z/((1+t)v+z)] . \tag{4}
\]
Work on \(\mathbf1^\perp\). Set \(B_e=a_e L^{-1/2}b_e b_e^\top L^{-1/2}\), so \(\sum_e B_e=I\) and \(B_e=q_eP_e\) for a rank-one orthogonal projection, \(0<q_e\le1\). The whitened posterior Laplacian is \(\sum_e Y_e B_e\). By convexity of the scalar log Laplace transform and its value zero at zero,
\[
\log\mathbb E e^{-zY_e B_e}=P_e \log M_{a_e}(zq_e)
 \preceq B_e \log M_{a_e}(z).
\]
With \(z=(1+t)a(x^{-1/2}-1)\), (4) and monotonicity of \(v\mapsto vz/((1+t)v+z)\) give \(\log M_{a_e}(z)\le-ta(1-\sqrt{x})\). Apply [Tropp's matrix Laplace bound, Theorem 3.6](https://arxiv.org/pdf/1004.4389#page=12), using the negative of the whitened sum for its smallest eigenvalue. The result is at most \((n-1)\exp[zx-ta(1-\sqrt{x})]\) for the event that the whitened minimum is \(\le x\), proving (1). The Laplace expectations exist since all the exponentiated summands here are negative semidefinite; no boundedness of \(X_e\) is needed. The constants are omitted once, in the dimension \(n-1\).

A deterministic unit true Fiedler vector \(f\) bounds the ratio above by \(\sum_e\omega_eY_e\), with \(\omega_e=a_e(b_e^\top f)^2/\lambda\ge0\) and \(\sum_e\omega_e=1\). Each \(Y_e\) has mean \(1+(a_e^{-1}-1)/(1+t)\) and variance \((2ta_e+1)/((1+t)^2a_e^2)\). Bias in absolute value is at most \(C_a/(1+t)\), and the variance of the weighted average is at most \(C_a/(1+t)\). This proves the uniform upper assertion.

For the matching star, let \(m=n-1\). Its unit-weight gap equals one for \(n\ge3\); comparison with all weights equal to \(X_{\min}\) gives \(\widehat\lambda_t\ge X_{\min}\), whereas the indicator of the minimum leaf with its mean subtracted gives \(\widehat\lambda_t\le n X_{\min}/(n-1)\). Its true gap is \(a\). For iid rate \(a\) draws the lower-tail logarithmic equivalent, as \(t\to\infty\), is
\[
\lim_{t\to\infty}\frac{\log\mathbb P(X/a\le x)}{ta}=-I(x),\qquad 0<x<1. \tag{5}
\]
Here is a direct derivation of the lower bound in (5); the upper bound is scalar (4). Put \(U=E_0+\sum_{i=1}^NE_i\) and \(T=ta\). For \(\theta<1\), \(\mathbb E e^{\theta U}=(1-\theta)^{-1}\exp[T\theta/(1-\theta)]\). Tilt by \(\theta=1-y^{-1/2}<0\) with \(0<y<x\). The tilted mean and variance of \(U/T\) are \(y+O(T^{-1})\) and \(O(T^{-1})\) by differentiating this transform. Hence \(|U/T-y|<\delta<x-y\) has tilted probability \(1-o(1)\) and implies \(X/a\le x\). Undo the tilt to bound the logarithmic exponent below by \(-I(y)-|\theta|\delta\), then take \(\delta\downarrow0\) and \(y\uparrow x\).

At \(ta/\log n\to c>0\) use \(\Pr(\min_e X_e/a>x)=(1-\Pr(X/a\le x))^m\): by (5) it tends to zero if \(cI(x)<1\) and to one if \(cI(x)>1\); for \(c=\infty\) all fixed \(x<1\) satisfy the latter inequality. If \(c=0\), the zero-count term gives \(\Pr(X/a\le x)\ge e^{-ta}[1-e^{-a(1+t)x}]\), so the minimum goes to zero as well, even when \(t\) stays bounded. This proves the star limit and (1) gives the uniform lower envelope (2); the uniform upper bound handles \(c=\infty\). For the consistency converse take a subsequence of bounded \(ta/\log n\) converging to a finite \(c\). Threshold claims for fixed tolerance follow by these strict comparisons and monotonicity of \(I\), not from a presumed coupling in \(t\).

## 3. Uniform path resistance law

For each path edge put \(R=1/X\), \(R_+=R\mathbf1_{\{P_t\ge1\}}\), \(R_0=R\mathbf1_{\{P_t=0\}}\). The conditional gamma inverse moment gives \(\mathbb E R_+=r(t)\). In addition,
\[
\sup_{t\ge0}\mathbb E R_+^{3/2}<\infty,\qquad r(t)\longrightarrow1\quad(t\to\infty). \tag{6}
\]
Indeed, for \(P_t=k\ge1\), the conditional \(3/2\)-moment is \((1+t)^{3/2}\Gamma(k-1/2)/\Gamma(k+1)\le C[(1+t)/k]^{3/2}\) by the gamma ratio asymptotics (and a finite adjustment). For \(t\ge2\) split \(k\ge t/2\) and \(1\le k<t/2\), the latter of exponentially small Poisson probability; small \(t\) is bounded directly. The same bound for \((1+t)/P_t\) with the zero convention and \(P_t/t\to1\) gives the limit for \(r\). For \(t\ge1\), \(r(t)\ge c>0\), since \(\Pr(1\le P_t\le4(1+t))\ge1-e^{-1}-1/4\). For \(t\le1\), \(s(t)\ge2/e\). In particular \(c\le D_n(t)\le C+\log n\) for \(n\ge3\).

The singular component has exact tail
\[
\Pr(R_0>u)=e^{-t}(1-e^{-(1+t)/u})\le s(t)/u,\qquad u>0.
\]
Write \(D=D_n(t)\), \(H=nD\). If \(t\le2\log n\), then \(H>1+t\) for large \(n\) and integration at the split \(u=1+t\), with a quadratic remainder for \(1-e^{-z}\) at small \(z\), gives
\[
\mathbb E(R_0\wedge H)=s(t)\log(H/(1+t))+O(s(t)),\qquad
\mathbb E[(R_0\wedge H)^2]\le 2s(t)H.
\]
The truncated mean differs from \(s(t)\log n\) by \(o(D)\) uniformly: \(s(t)/D\le1/\log n\) and \(|\log D|+\log(1+t)=O(1+\log\log n)\). By that same inequality and a union bound, all \(n-1\) terms are below \(H\) except with probability \(\le1/\log n\). Kolmogorov's maximal variance inequality applied to the truncated centered sum has variance bound, after division by \((nD)^2\), of \(2s(t)/D=o(1)\). If \(t>2\log n\) there are no zero counts except on an event of probability at most \(1/n\), and the deterministic \(s(t)\log n=o(1)\) uniformly there. For \(R_+\), truncate at \(\sqrt n\): by (6) the omitted mean is \(O(n^{-1/4})\), and the truncated second moments are \(O(n^{1/4})\). The maximal variance inequality and Markov's inequality for the sum of omitted pieces give a uniform maximal \(o_{\mathbb P}(nD)\) error for its cumulative sum relative to increments \(r(t)\). Combining these facts, with edges indexed \(1,\ldots,n-1\),
\[
\max_{0\le k\le n-1}\frac{\left|\sum_{i\le k}R_i-kD\right|}{nD}\longrightarrow0
\quad\text{in probability, uniformly in }t. \tag{7}
\]

As a deterministic consequence of (7), let \(S=\sum R_i\) and put the vertices at coordinates \(\xi_j=(\sum_{i<j}R_i)/S\) on \([0,1]\). The probability measure \(\mu_n=n^{-1}\sum_j\delta_{\xi_j}\) converges weakly in probability to Lebesgue measure, and \(S/(nD)\to1\). Linear interpolation minimizes the interval Dirichlet energy among all functions with given vertex values, and its energy is \(S\sum_i X_i(f_{i+1}-f_i)^2\). Thus exactly
\[
n S\widehat\lambda_t=\inf_{\operatorname{Var}_{\mu_n}u>0}\frac{\int_0^1|u'|^2}{\operatorname{Var}_{\mu_n}u},\qquad u\in H^1([0,1]).
\]
For any deterministic sequence \(\mu_n\to dx\), the upper limit is at most \(\pi^2\) by testing \(u=\cos(\pi x)\); normalized minimizers with mean zero and variance one under \(\mu_n\) have bounded energies. Each has a zero by continuity and its mean-zero condition, hence is uniformly bounded and equicontinuous by the one-dimensional \(H^1\) estimate. Compactness and lower semicontinuity give a limiting function of mean zero and variance one under \(dx\), so the lower limit is at least \(\pi^2\) by Neumann Poincaré. Apply subsequence characterization of convergence in probability to get (3) in probability. The deterministic spectral implication is already proved, with eigenfunction information too, by [Yang, arXiv:2408.07139v3, Theorem 1.3](https://arxiv.org/pdf/2408.07139v3#page=3) applied to resistances \(R_i/D\); for earlier one-dimensional spectral convergence by speed/scale methods see [Faggionato (2012)](https://doi.org/10.1214/EJP.v17-1831). The joint posterior-dependent resistance law (7) and the mean conclusion are the additional inputs here.

## 4. Path means and double-log window

Let \(S_{\rm mid}\) be the resistance sum in the central half of the path, choosing rounded indices with a fixed positive fraction of vertices on each flank. Test a function equal to 0 on the left and 1 on the right with linear resistance interpolation between them. The energy is \(1/S_{\rm mid}\) and the counting-measure variance sum is \(\ge c n\), so \(\widehat\lambda_t\le C/(nS_{\rm mid})\).

Uniformly in \(t\), \(V=R\wedge\sqrt n\) satisfies \(\mathbb EV\ge cD\). First \(V\ge1/(1+X)\) and \(\mathbb EX=1\), so \(\mathbb EV\ge1/2\). If \(t\le2\log\log n\), integrate the zero-count component from \(1+t\) to \(\sqrt n\) using \(1-e^{-z}\ge (1-e^{-1})z\) for \(0\le z\le1\). This gives \(\mathbb EV\ge c s(t)\log n\). If \(t>2\log\log n\) then \(s(t)\log n=o(1)\) uniformly. Now for independent copies of \(V\), \(\Pr(\sum_{i=1}^m V_i<\tfrac12 m\mathbb EV)\le\exp(-c m\mathbb EV/\sqrt n)\); this follows applying Markov to \(\exp(-\sum V_i/\sqrt n)\) and using the straight-line upper bound for \(e^{-u}\) on \([0,1]\). Since the central half has \(m\asymp n\) edges, it follows that \(n^2D\widehat\lambda_t\le C\) except on an event of probability \(\le e^{-c\sqrt n}\).

On the exceptional event the equally spaced linear vertex function still shows \(n^2\widehat\lambda_t\le C n^{-1}\sum X_i\). All fixed positive moments of this average are bounded uniformly in \(t,n\): use Jensen and the finite uniform moment-generating bound
\[
\mathbb E e^{X/2}=(1-\tfrac1{2(1+t)})^{-1}
  \exp\{t[(1-\tfrac1{2(1+t)})^{-1}-1]\}\le2e.
\]
Since \(D=O(\log n)\), Cauchy–Schwarz bounds the contribution of the exceptional event to any fixed moment of \(n^2D\widehat\lambda_t\) by \(O((\log n)^p e^{-c\sqrt n/2})\). This proves (3) in every fixed \(L^p\) and the relative concentration claim.

The unit true gap is \(2(1-\cos(\pi/n))\sim\pi^2/n^2\). At \(t=b_n+u+o(1)\), \(r(t)\to1\) and \(s(t)\log n\to e^{-u}\), by the definitions of \(b_n,s(t)\). The limits as \(t-b_n\to\pm\infty\) follow by monotonicity of \(s\) and comparison to every fixed-\(u\) sequence; \(r(t)\to1\) in the plus case. For necessity of recovery, take a subsequence with \(t\le b_n+u\) for some fixed \(u\); if \(t\) remains bounded along a further subsequence then \(D\to\infty\), otherwise \(r(t)\to1\) and \(\liminf D\ge1+e^{-u}\).

## 5. Nonconcentration and graph-dependent positive assumptions

For fixed \(a,t\), the marginal CDF of \(X\) has \(F(x)=(1+t)e^{-ta}x+O(x^2)\) as \(x\downarrow0\). The zero count gives the linear term; conditional on every count \(\ge1\), the weight stochastically dominates a gamma of shape 2 and rate \(1+t\), giving a uniform quadratic remainder. Hence the minimum of \(m\) independent weights, multiplied by \(m(1+t)e^{-ta}\), converges in law to \(\mathrm{Exp}(1)\), and all fixed positive moments converge. For the latter, on a fixed small interval use \(F(x)\ge \tfrac12 (1+t)e^{-ta}x\); beyond its endpoint \(x_0\) the survival probability of the minimum is bounded by \((1-F(x_0))^{m-1}(1-F(x))\), which is integrable against any fixed moment weight (4). The star squeeze in §2 proves the assertion.

The high-degree hub is unnecessary. There exist simple bounded-degree cores \(H_m\) on \(m\to\infty\) vertices satisfying \(|\partial S|\ge h|S|\) for \(|S|\le m/2\) and a fixed \(h>4\). For example start with simple fixed-degree expanders ([Friedman](https://arxiv.org/abs/cs/0405020)) of Laplacian gap \(\gamma>0\); replace each vertex by \(K\) nonadjacent vertices and each original edge by the complete bipartite graph between its blocks. The adjacency acts as \(K\) times the old adjacency on block constants and as zero on block-sum-zero vectors, so the Laplacian gap is \(\ge K\min(\gamma,d)\), where \(d\) is the old degree, and the indicator Rayleigh test gives \(h\ge K\min(\gamma,d)/2\).

Attach one leaf to each core vertex and use true unit weights. For fixed \(t\), discard sampled core edges of weight \(<m^{-1/2}\) for comparison. Each is discarded independently with probability \(\le C_t m^{-1/2}\); for a cut with \(b\) edges the probability of losing at least half is at most \((2\sqrt{C_t}m^{-1/4})^b\). Using \(\binom mk\le m^k\) and \(b\ge hk\), the sum over all proper cuts tends to zero. The retained graph has the same maximum degree bound and edge expansion \(\ge h/2\). The combinatorial Cheeger bound, or the coarea/Cauchy–Schwarz proof on positive and negative parts after median subtraction, gives it a uniformly positive gap. Thus the sampled weighted core gap \(g\) is at least a constant times \(m^{-1/2}\) with probability tending to one.

Write \(w\) for the minimum of the \(m\) sampled pendant weights. The full energy for core values \(u\) and leaf values \(v\) is at least \(g\|u-\bar u\|^2+w\|u-v\|^2\). On the joint mean-zero subspace, the constant pair block has quotient \(2w\), and the mean-zero pair blocks have smallest eigenvalue \((g+2w-\sqrt{g^2+4w^2})/2\ge w-w^2/g\). A single minimum leaf yields the upper bound \(2mw/(2m-1)\). Since \(w=O_{\mathbb P}(m^{-1})\), the gap is \((1+o_{\mathbb P}(1))w\), with the same positive exponential limit after scaling by \(m(1+t)e^{-t}\) and its mean convergence by the upper bound. For the true graph \(w=1\) and the true \(g\) is uniformly bounded below, so its gap is uniformly positive. This refutes relative concentration under the joint assumptions of uniform degree, identical true weights and a positive true gap even at any prescribed fixed \(t\).

Finally, in the unit-rate case with \(\rho=\max_e\|B_e\|\), \(\mathbb EX_e=1\) and \(\mathbb EX_e^2\le2\) at all \(t\), hence \(\log M_1(z)\le-z+z^2\) for \(z>0\) by the elementary quadratic bound on \(e^{-zX_e}\). In the matrix argument use \(\log M_1(zq_e)\le(q_e/\rho)\log M_1(z\rho)\). Optimizing \(z\) gives
\[
\Pr(\widehat\lambda_t/\lambda\le1-\eta)\le(n-1)e^{-\eta^2/(4\rho)},\qquad 0<\eta<1 .
\]
The true Fiedler weights \(\omega_e\) satisfy \(\omega_e\le\rho\), being evaluations of \(B_e\) on the unit vector \(L^{1/2}f/\sqrt\lambda\). Their weighted average has mean one and variance \(\le\rho\), so the condition \(\rho\log n\to0\) indeed implies convergence of the ratio to one in probability for all \(t=t_n\). The ratio also has expectation tending to one by its nonnegativity, that probability limit, and the Fiedler upper bound of mean one. This is a sufficient condition, not a characterization.

Priority check: exact or combined-term searches for Bayesian Laplacian, Aldous's page identifier, gamma/Poisson gap recovery, and the double-log time scale did not locate these posterior theorems. The connected code search for the exact question title and Aldous's page name found neither in Kiwi nor Cinna's default branches. Credit is owed to the stated prior deterministic path theorem, the matrix Laplace inequality and standard exponential minima facts; claims concern their exact Bayesian combination and sharp cross-topology thresholds, not those background results in isolation.