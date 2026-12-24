# The Bayesian Laplacian gap on arbitrary bounded-degree graphs: a local motif predictor

Research draft, 18 December 2026. We answer a fixed-time form of [Aldous's Bayesian graph Laplacian questions (i)–(ii)](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), allowing **every** deterministic bounded-degree connected simple graph sequence. The known support is the graph, every true edge rate is one, and at \(t=t_n\) the counts are independent \(\mathrm{Pois}(t)\), followed by independent posterior weights
\[
 W_e\mid N_e\sim\mathrm{Gamma}(N_e+1,\text{ rate }t+\beta),\qquad \beta\ge0\text{ fixed}.
 \tag{1}
\]
Both the normalized flat prior (\(\beta=0\), density \(t\,p(N;tw)\), not the nonnormalizing factor \(t^{-1}\) on the problem page) and the rate-one exponential prior (\(\beta=1\), also giving its prescribed time-zero law) are included. The assertions concern the jointly sampled observations and posterior weights at one time. They imply a conditional posterior concentration statement but do not require or define a coupling of posterior samples over times.

Credit: [Kiwi R574](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/analysis-probability-and-optimization/r574-aldous-bayesian-laplacian/PROOF.md) already proves the exact high-girth near-Ramanujan tree profile, its vanishing threshold and its positive exact-consistency plateau. Those are not new here. This work replaces the tree hypothesis and the limiting optimal spectrum by a finite deterministic predictor applicable to all bounded-degree graph sequences, including sequences without any limiting gap or local convergence. It separately identifies how counts of local exceptions, even sublinear counts invisible to local weak convergence, affect the limit. For related tree localization methods in a different law and observable, see [Lee–Nam, arXiv:2306.03479, §§2–3](https://arxiv.org/abs/2306.03479). Focused searches did not locate this arbitrary-sequence Poisson–gamma result; priority is not certified.

## 1. Predictor and theorem

Write \(Q_w(f)=\sum_{xy}w_{xy}(f(x)-f(y))^2\) for the positive unnormalized Laplacian form (one term per unoriented edge), and \(\lambda_n=\lambda_2(L_1(G_n))\). Let the \(n\)-vertex graphs have maximum degree at most a fixed \(\Delta\ge2\), and suppose \(t_n/\log n\to c\in(0,\infty)\). Choose
\[
 R_n=\max\bigl(1,\lfloor(\log\log n)/(10\log(\Delta+1))\rfloor\bigr)
\]
for sufficiently large \(n\). For every rooted isomorphism type \(H\) of an induced radius-\(R_n\) ball actually present, let \(N_n(H)\) be its number of centers and \(b_n(H)=\log N_n(H)/t_n\). If \(H\) is a radius-\(R\) ball, define
\[
 \mathcal L_H(b)=\min_{\substack{\|f\|_{\ell^2(H)}=1,\ f=0\text{ on level }R\\
                          0\le w_e\le1,\ \sum_{e\in E(H)}(1-\sqrt{w_e})^2\le b}}
               \sum_{xy\in E(H)}w_{xy}(f(x)-f(y))^2 .
 \tag{2}
\]
The ball is allowed to have no vertex at distance \(R\). Edges incident to an interior support never leave the ball, so this is the full Dirichlet form for the zero extension. Set
\[
 A_n=\min_{H\text{ present}}\mathcal L_H(b_n(H)),\qquad
 D_n=\min(\lambda_n,A_n).
\]
Then
\[
 \boxed{\lambda_2(L_W(G_n))-D_n\ \longrightarrow 0
               \quad\text{in probability and in }L^2.}
 \tag{3}
\]
The conditional posterior mass of any fixed error outside the interval around \(D_n\) also goes to zero in probability over the counts, and its conditional mean differs from \(D_n\) by \(o_{L^2}(1)\). Neither \(D_n\) nor \(\lambda_n\) need converge.

Here is a limiting version when local motif populations have exponents. Suppose \(\lambda_n\to\lambda_b\), and for each fixed radius \(R\) and each possible radius-\(R\) type \(H\), the limit
\[
 \zeta_R(H)=\lim_n\frac{\log\max(1,N_{n,R}(H))}{\log n}
\]
exists. Then the posterior gap converges to
\[
 \min\left\{\lambda_b,\ 
         \inf_{\substack{R\ge1,H\\\zeta_R(H)>0}}
                   \mathcal L_H(\zeta_R(H)/c)\right\}.
 \tag{4}
\]
Types of exponent zero need no eventual occurrence assumption. They cannot lower the limiting gap through a fixed-radius zero-budget local test. For high-girth regular graphs (4) gives the minimum of the true limiting gap and R574's tree variational profile, without requiring the true gap to have the optimal tree value.

## 2. Gaussian excitation of a ball, uniform in the ball size

Take independent standard circular complex Gaussians \(Z_e\), with density \(\pi^{-1}e^{-|z|^2}\) on \(\mathbb C\). The exact unconditional law of (1) is
\[
        W_e=\frac{|\sqrt{t}+Z_e|^2}{t+\beta}.
 \tag{5}
\]
Indeed the moment generating function of the numerator at \(s<1\) is \((1-s)^{-1}\exp[t s/(1-s)]\) by completing a Gaussian square, and the same expression results by averaging the \(\mathrm{Gamma}(N+1,1)\) law over \(N\sim\mathrm{Pois}(t)\). Independence also holds in the joint count-and-draw law. In particular \(\mathbb EW_e=1+O(1/t)\), \(\mathrm{Var}(W_e)=O(1/t)\), and all fixed moments are bounded as \(t\to\infty\).

Write \(m_n=C_\Delta(\Delta+1)^{R_n}\), an upper bound for both the vertex and edge counts of any such ball. Then \(m_n=O_\Delta((\log n)^{1/10})\); the number of possible types is at most \(\exp(O(m_n^2))=\exp(o(t))\) by counting all marked finite graphs. Also a greedy disjoint-ball packing from \(N\) centers gives at least \(N/C_n\) balls with \(C_n=O_\Delta((\Delta+1)^{2R_n})=\exp(o(t))\). Finally \(0\le b_n(H)\le\log n/t\), uniformly bounded.

**Uniform upper cost bound.** Fix \(\eta>0\). With probability tending to one, for *every* radius-\(R_n\) ball of type \(H\),
\[
       \sum_{e\in E(H)}(1-\sqrt{W_e})_+^2\le b_n(H)+\eta.
 \tag{6}
\]
In a ball with \(m\le m_n\) edges, (5) and the reverse triangle inequality show that the square root of the left side is at most
\[
       \sqrt m\,(1-\sqrt{t/(t+\beta)})
          +(t+\beta)^{-1/2}\left(\sum_e|Z_e|^2\right)^{1/2}.
\]
The deterministic first term is \(O(\sqrt{m_n}/t)=o(1)\). Since the tested budgets are bounded, violating (6) requires \(\sum |Z_e|^2\ge t(b_n(H)+\eta/2)\) for all large \(n\). This sum is \(\mathrm{Gamma}(m,1)\), so Chernoff at \(s=1-(\log n)^{-1/4}\) bounds the probability by \(\exp(-t(b_n(H)+\eta/2)+o(t))\), uniformly in type and \(m\). There are \(N_n(H)=e^{t b_n(H)}\) balls of each type and \(\exp(o(t))\) types. The union bound proves (6); overlapping balls cause no problem.

**Uniform lower excitation bound.** Fix a type \(H\) with \(b=b_n(H)>\eta\) and any prescribed pattern \(w'\) on its \(m\) edges with cost at most \(b-\eta\). Put \(v_e=\sqrt{w'_e}-1\), so \(\|v\|_2^2\le b-\eta\). For a sufficiently small fixed \(\delta>0\), uniformly for bounded \(b\) with \(b>\eta\), every \(z\in\mathbb C^m\) with \(\|z-v\|_2\le\delta\) has \(\|z\|_2^2\le b-\eta/2\). The probability that \(Z/\sqrt t\) lies in that ball is at least
\[
      \frac{(t\delta^2)^m}{m!}\exp[-t(b-\eta/2)]
       =\exp[-t(b-\eta/2)+o(t)] .
 \tag{7}
\]
The uniform \(o(t)\) follows from \(m_n\log(\max(m_n,t))=o(t)\). On this event (5) gives \(\|W-w'\|_\infty\le 2\delta+\delta^2+O(1/t)\). The \(\delta\) can be made as small as desired depending on \(\eta,c,\beta,\Delta\). For a fixed (possibly \(n\)-dependent, deterministic) choice of \(H,w'\), there are at least \(N_n(H)/C_n\) disjoint balls of this type with independent excitation events. Their expected number of successes is at least \(\exp(t\eta/2-o(t))\), and the probability of no success tends to zero. No union of successful patterns is needed.

## 3. Upper bound on the gap

Two deterministic observations will be used throughout. A change of at most \(v\) in each edge weight changes any unit-vector Rayleigh form by at most \(2\Delta v\). Scaling down the deficits \(1-\sqrt w\) also gives, for \(b'\ge b\),
\[
        0\le\mathcal L_H(b)-\mathcal L_H(b')
                 \le4\Delta(\sqrt{b'}-\sqrt b).
 \tag{8}
\]
Indeed multiply every deficit by \(\sqrt{b/b'}\) when \(b'>0\); the supremum weight change is at most \(2(\sqrt{b'}-\sqrt b)\).

First take a deterministic unit eigenvector \(f_n\perp{\bf1}\) at \(\lambda_n\) in the base graph. Then the expected random form is \(\lambda_n(1+O(1/t))\); its variance is \(O(1/t)\sum_e((\nabla_e f_n)^2)^2\le O(1/t)\lambda_n^2=O_\Delta(1/t)\). There is no eigenvector delocalization assumption. Hence \(\lambda_2(L_W)\le\lambda_n+o_{\mathbb P}(1)\).

Select a deterministic minimizing type \(H_n\) for \(A_n\), with \(b=b_n(H_n)\). If \(b\le\eta\), then \(\mathcal L_H(b)\ge\mathcal L_H(0)-4\Delta\sqrt\eta\) by (8). Centering any local unit test in the unweighted \(G_n\) leaves energy unchanged and leaves squared norm at least \(1-m_n/n\), giving \(\mathcal L_H(0)\ge(1-m_n/n)\lambda_n\). The base upper bound therefore already suffices up to \(4\Delta\sqrt\eta+o_{\mathbb P}(1)\) in this case.

If \(b>\eta\), take the unit minimizing \(f,w\) in (2) (compactness), and scale its deficits to coefficient \(\sqrt{(b-\eta)/b}\) to obtain \(w'\). This raises its energy by at most \(4\Delta\sqrt\eta\). Apply (7) to find a realizing ball, transfer \(f\), and center it in the finite graph. Its squared norm is again at least \(1-m_n/n\) and its centered energy is unchanged. The weighted error before normalization is at most \(2\Delta(2\delta+\delta^2+O(1/t))\). Taking \(\eta\downarrow0\) with \(\delta\) sufficiently small, this proves the required upper bound by \(D_n\).

## 4. Lower bound: rare components and an exact partition of the quadratic form

Fix \(0<\epsilon<1\) and a positive integer \(R\) independently of \(n\). Mark edges with \(W_e<1-\epsilon\) as bad. Define \(\widetilde w_e=W_e\) on bad edges, and \(1\) elsewhere. All \(\widetilde w\le1\), and \(L_W\succeq(1-\epsilon)L_{\widetilde w}\). By (5), for each fixed \(\epsilon\) badness has probability at most \(e^{-k_\epsilon t}\) for a positive \(k_\epsilon\): the Gaussian displacement must have absolute value at least a positive constant times \(\sqrt t\). Occurrences are independent across edges.

Connect bad edges in an auxiliary graph if their endpoint sets have original graph distance at most \(2R+2\). The possible-edge auxiliary graph has degree bounded in terms of \(\Delta,R\). For each fixed \(k\) there are at most \(C_{\Delta,R,k} n\) connected sets of size \(k\) of possible edges, for instance by enumerating bounded-degree walks of length \(2(k-1)\) through spanning trees. Each such set is all bad with probability at most \(e^{-k k_\epsilon t}\), so by choosing \(k\) large, with high probability every bad component has \(<k\) edges. Their endpoint sets \(S_i\) then have diameters bounded in terms of \(\Delta,R,\epsilon,c\) (join a spanning tree of edge pairs by paths of length \(\le2R+2\)). Distinct \(R\)-neighborhoods of these sets have no edges between them. Their union \(U\) has \(|U|=o_{\mathbb P}(n)\), since its expected size is bounded by a fixed constant times the expected number of bad edges, \(O(n e^{-k_\epsilon t})\).

Set \(\chi_i(x)=\cos(\pi\,\mathrm{dist}(x,S_i)/(2R))\) at distances \(\le R\) and zero beyond, for each bad component \(i\ge1\). Put \(\chi_0=(1-\sum_{i\ge1}\chi_i^2)^{1/2}\). It is the corresponding sine in each neighborhood and one outside, while \(\chi_0=0\) at every bad edge endpoint. On an edge at most one of the component cutoffs besides the bulk cutoff varies. Each variation is at most \(\pi/(2R)\), from the one-Lipschitz distance and sine/cosine formulas (also across the outer boundary). For every real unit vector \(f\perp{\bf1}\), expanding squares gives the exact graph partition identity
\[
 \sum_{i\ge0} Q_{\widetilde w}(\chi_i f)
 =Q_{\widetilde w}(f)+
       \sum_{xy\in E}\widetilde w_{xy} f(x)f(y)
           \sum_{i\ge0}(\chi_i(x)-\chi_i(y))^2 .
 \tag{9}
\]
Since \(\widetilde w\le1\), the absolute correction is \(O(\Delta/R^2)\), using \(2|f(x)f(y)|\le f(x)^2+f(y)^2\). The bulk vector sees no bad edge energy. Thus
\[
 Q_{\widetilde w}(\chi_0 f)=Q_1(\chi_0 f)
     \ge\lambda_n(\|\chi_0 f\|^2-|U|/n):
\]
its normalized constant component has absolute value \(|\langle \chi_0 f,n^{-1/2}{\bf1}\rangle|
\le\sqrt{|U|/n}\), as \(\langle f,{\bf1}\rangle=0\).

On the same high-probability event, each \(\chi_i f\), \(i\ge1\), fits strictly inside the radius-\(R_n\) ball about any one of its component endpoints, including all incident edges, since its support radius is bounded independently of \(n\). Its entire ball profile \(\widetilde w\) has cost at most \(b_n(H)+\eta\) by (6). Therefore (2) and (8) give
\[
 Q_{\widetilde w}(\chi_i f)
       \ge (A_n-4\Delta\sqrt\eta)\|\chi_i f\|^2.
\]
This does not require conditioning on a realized cluster or estimating the frequency of its realized shape: (6) is simultaneous on all balls and uses their actual motif multiplicities. Sum in (9) and use \(\sum_i\|\chi_i f\|^2=1\) to bound \(Q_{\widetilde w}(f)\) below by \(D_n-4\Delta\sqrt\eta-2\Delta|U|/n-O(\Delta/R^2)\). Pass to \(W\), losing at most \(2\Delta\epsilon\) further (since \(0\le D_n\le 2\Delta\)). Now take \(n\to\infty\) at fixed parameters, \(\eta,\epsilon\downarrow0\), and \(R\to\infty\). This proves (3) in probability.

For \(L^2\), the base eigenvector test upper bounds \(\lambda_2(L_W)\) by a sum of nonnegative edge weights times coefficients summing to \(\lambda_n\le2\Delta\). Its third moment is uniformly bounded by Jensen and the bounded third moments from (5). Hence the squared errors in (3) are uniformly integrable. Conditional posterior claims follow from \(\mathbb E[\mathbb P(\mathrm{error}>\rho\mid (N_e))]\to0\) and Jensen for the conditional mean.

## 5. Fixed motif exponents and genuinely sublinear exceptions

For (4), the same proof of the upper bound applies to each fixed radius \(R\) and positive-exponent type \(H\), now with \(N_{n,R}(H)\) centers and \(b_{n,R}(H)\to\zeta_R(H)/c\), in addition to the base eigenvector bound. For the lower bound in §4, fix \(\epsilon,\eta\) and the cutoff radius first, and then use one sufficiently large fixed ball radius covering all the bounded cluster supports. The proof of (6) with that radius is unchanged. There are only finitely many possible ball types at this fixed radius. By (8), each positive-exponent type contributes at least its stated limiting local value up to \(o(1)\); each zero-exponent type that occurs contributes at least \((1-O(1/n))\lambda_n-o(1)\), by the zero-budget centering bound. Types absent at a given \(n\) do not enter. Let the errors tend to zero as before. This gives precisely (4). In the high-girth \(d\)-regular case the only fixed-radius type is the tree ball, with exponent one. Exhausting the tree by finite tests gives R574's variational profile as the second term, now permitting any convergent true base gap.

For a concrete difference invisible to the local weak limit, start with any fixed-degree \(d\ge3\) high-girth expanding sequence with true gap tending to \(\lambda_0>0\) (pass to a subsequence if needed). Form two sequences by attaching respectively one leaf or \(\lfloor n^\theta\rfloor\) leaves, one per selected vertex, where \(0<\theta<1\) and in the latter sequence their attachment vertices have pairwise distances tending to infinity. Such selection is possible by greedily deleting balls of a slowly increasing radius with size \(o(n^{1-\theta})\). Both have the same local weak limit \(\mathbb T_d\). Both also have the same true limiting gap \(\min(\lambda_0,\lambda_\ell)>0\), where \(\lambda_\ell\) is the bottom on \(\mathbb T_d\) with one attached leaf. Here is a direct verification. To upper bound the finite true gap by \(\lambda_0+o(1)\), extend a base eigenvector with the parent's value on each leaf; centering in the enlarged graph retains at least its previous squared norm by Cauchy–Schwarz on the added leaf coordinates, and their new edge energy is zero. To upper bound by \(\lambda_\ell+o(1)\), transplant and center a finitely supported test near one leaf. For the lower bound apply (9) around the leaf-parent pairs with fixed \(R\); supports are separated and live in a ball of a tree with one leaf. The bulk vector vanishes on leaves and sees the original graph. Its normalized mean on the base is \(o(1)\): the full original vector has mean zero on the enlarged graph, the sum on the \(o(n)\) leaf coordinates is \(o(\sqrt n)\), and the changed bulk coordinates also number \(o(n)\). This gives the claimed minimum by taking \(R\to\infty\). Positivity of \(\lambda_\ell\) follows by bounding \(\|f\|^2\le3\|f|_{\mathbb T_d}\|^2+2|f(\ell)-f(\mathrm{parent})|^2\), and using the positive tree bottom.

At every fixed radius, pure tree types have exponent one. Types that see the pendant leaf, when present, are copies of balls of this one-leaf tree and have exponent zero for one attached leaf, and exponent \(\theta\) for the many-leaf sequence (a fixed bounded number of such centers per leaf, and all attachment neighborhoods eventually disjoint and identical). For \(c\le1/d\), the usual tree profile vanishes by weakening the \(d\) edges of one star with budget \(d\); for \(c>1/d\), it stays positive by the tree cut bound of R574, §5. In the many-leaf sequence the extra motifs force zero if \(c\le\theta\), by weakening one pendant edge with budget one and testing the leaf itself. If \(c>\theta\), their budget \(b=\theta/c<1\) forces every edge weight to be at least \((1-\sqrt b)^2>0\); every such Dirichlet form has bottom at least \((1-\sqrt b)^2\lambda_\ell>0\). Thus the thresholds for a zero limiting gap are respectively \(c\le1/d\) and \(c\le\max(1/d,\theta)\), despite identical local weak limits and true limiting gaps. This is a fixed-logarithmic-time statement, not a finite-size fluctuation or critical-window law.
