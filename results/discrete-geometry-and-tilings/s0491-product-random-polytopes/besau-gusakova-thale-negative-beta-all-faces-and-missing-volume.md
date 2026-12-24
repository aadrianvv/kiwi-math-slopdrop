# All face orders and weighted missing volume for block-beta polytopes, including negative beta

*Research draft. Independently checked; no external peer review.*

**Questions and scope.** Besau–Gusakova–Thäle [arXiv:2411.19163, printed p. 33](https://arxiv.org/pdf/2411.19163#page=34), Conjecture 5.4 asks to extend their Theorem 1.1 and Corollary 1.2 from \(\beta_i\ge0\) to every \(\beta_i>-1\). Their Conjecture 5.2 asks whether all expected face numbers have the same order as the expected facet number. Both order assertions follow below, as well as an ordinary and weighted missing-volume law for every block-beta input. The original paper already proves the facet/high-face orders for nonnegative parameters and all face/missing-volume orders for uniform sampling, and it explicitly identifies Efron's identity as a route to lower-face orders. For nonnegative beta the face-order assertion also follows from [Pafis, *Random polytopes under wet-part doubling* (1 December 2026), Theorem 1.3](https://arxiv.org/html/2612.01179v1#Thmtheorem1.3); the new order assertions here apply to the negative or mixed beta range and the weighted formulation. The companion leading-constant and T-functional notes cover \(\beta_i\ge0\); no new exact leading constant or variance for negative beta is claimed here.

Let \(G=\prod_{i=1}^m B^{d_i}\) in dimension \(d=\sum d_i\) and \(\mu_\beta\) be the product of the usual independent beta distributions, with density proportional to \((1-|x_i|^2)^{\beta_i}\) in block \(i\), where all \(\beta_i>-1\). Write \(P_n\) for the hull of \(n\) independent samples. Put
\[
 q_i=(d_i+1)/2+\beta_i,\quad r_i=(d_i-1)/2,\quad
 \delta_i=r_i/q_i,\quad \delta=\max_i\delta_i,\quad l=\#\{i:\delta_i=\delta\}.
\]
Thus \(\delta_i=(k_i-1)/(k_i+1)\) for the original adjusted dimensions \(k_i=(d_i+\beta_i)/(1+\beta_i)\). Then
\[
 \mathbb E f_j(P_n)\asymp n^\delta(\log n)^{l-1}\qquad(0\le j<d).        \tag{1}
\]
More generally, for any second product beta measure \(\nu=\mu_{\beta'}\) on the same body, with \(\beta'_i>-1\), put \(\alpha=\min_i(\beta_i'+1)/q_i\) and \(l'=\#\{i:(\beta_i'+1)/q_i=\alpha\}\). Then
\[
 \mathbb E \nu(G\setminus P_n)\asymp n^{-\alpha}(\log n)^{l'-1}.         \tag{2}
\]
In particular ordinary missing volume has exponent \(-1/\max_i q_i\) and log power \(\#\{i:q_i=\max_j q_j\}-1\), since ordinary volume is a fixed multiple of \(\mu_0\). Constants may depend on the fixed parameters but not on \(n\). The argument below proves an exponential sandwich pointwise in \(x\), not only the integrated order.

## 1. Two deterministic product patches for every cap

Write \(D_i(u,x)=1-u\cdot x\) for a block axial deficit, \(u\in S^{d_i-1}\). The one-block strip probability obeys
\[
 \mu_{\beta_i}\{D_i(u,X_i)\le t\}\asymp \min(t,1)^{q_i}\qquad(t>0).      \tag{3}
\]
Indeed integrating tangential coordinates leaves axial density proportional to \((1-z^2)^{\beta_i+(d_i-1)/2}\) for \(-1<z<1\). Integrate at \(z=1\), using \(\beta_i+(d_i-1)/2=q_i-1>-1\). For \(t\ge1\) use the positive mass of the strip \(t=1\) and the upper bound one. No bounded-density hypothesis enters.

For a unit outward normal \(w=(v_i u_i)_i\), \(v_i\ge0\), let \(h>0\) be inward depth from the support value \(\sum v_i\). Its section is \(\sum v_i D_i(u_i,x_i)=h\), and its open outer cap has the inequality \(<h\). Put \(t_i=h/v_i\), with \(t_i=\infty\) for \(v_i=0\). Assign a dyadic scale \(b_i=2^{-j_i}\), \(j_i\ge0\), by \(b_i/2<t_i\le b_i\) when \(t_i\le1\), and \(b_i=1\) otherwise. Then \(t_i>b_i/2\) always, and if \(b_i<1\) we also know \(t_i\le b_i\).

Take a maximal \(\varepsilon_0\sqrt{b_i}\)-separated set on each block sphere, with \(\varepsilon_0=\sqrt{a_0}\) and \(a_0=1/(64m)\); for \(d_i=1\) use the two-point sphere. It is a net with \(O(b_i^{-r_i})\) points, and any ball of radius \(C\sqrt{b_i}\) meets at most a constant number of net points for every fixed \(C\), by packing disjoint small spherical balls. Snap \(u_i\) to one such \(u_i'\), chosen deterministically if tied. The resulting label comprises the depths \(b_i\) and snapped directions. Put \(P=\prod b_i^{q_i}\), and define
\[
 Q_{\rm in}=\prod_i\{x_i\in B^{d_i}:D_i(u_i',x_i)\le a_0 b_i\},\qquad
 Q_{\rm out}=\prod_i Q_i,\quad
 Q_i=\begin{cases}
 \{x_i\in B^{d_i}:D_i(u_i',x_i)\le2b_i\}, & b_i<1,\\
 B^{d_i}, & b_i=1.
 \end{cases}
\]
These patches depend only on the label. By (3), \(\mu_\beta(Q_{\rm in})\ge cP\) and \(\mu_\beta(Q_{\rm out})\le CP\).

Every such section lies in \(Q_{\rm out}\), and \(Q_{\rm in}\) lies strictly in the open outer cap. To see the perturbation margins, \(|z-u|^2\le2D_i(u,z)\) for \(|z|\le1\), and
\[
 D_i(u',z)\le D_i(u,z)+\varepsilon_0\sqrt{2b_iD_i(u,z)}
                                      +\varepsilon_0^2 b_i/2 .
\]
This follows by writing \((u-u')\cdot z=(u-u')\cdot(z-u)+1-u\cdot u'\). The inequality holds also with \(u,u'\) exchanged. For \(b_i<1\), a section or cap point has original deficit at most \(t_i\le b_i\); the displayed bound is at most \(2b_i\). Conversely, a point of \(Q_{\rm in}\) has original deficit at most \(3a_0b_i<t_i/(4m)\) in every block with \(v_i>0\), including those with \(b_i=1\). Its weighted deficit is therefore \(<h/4\). The proofs also cover saturated blocks and zero normal weights.

## 2. Facet upper bound without singular sections

The samples lie in the interior almost surely and are in general position, so every facet corresponds to one \(d\)-tuple and an outward cap with positive depth. If a facet has a given label, its tuple lies in \(Q_{\rm out}\) and all remaining samples avoid \(Q_{\rm in}\). By independence, the expected number of candidate tuples for the label is at most
\[
 \binom nd \mu_\beta(Q_{\rm out})^d(1-\mu_\beta(Q_{\rm in}))^{n-d}
       \le C(nP)^d e^{-c nP}\qquad(n\ge2d).
\]
Summing over labels bounds the expected facet count, regardless of overlaps among patches.

Specifically, write \(S=\sum q_i j_i\), so \(P=2^{-S}\). The angular-net count is at most \(C2^{\sum r_i j_i}\), and
\[
 2^{\sum r_i j_i}=2^{\delta S}\prod_{\delta_i<\delta}2^{-(\delta-\delta_i)q_i j_i}.
\]
At fixed nonleading indices and in a unit interval \(S\in[s,s+1)\), there are \(O((1+s)^{l-1})\) choices of leading indices: choose all but one freely up to \(O(1+s)\), and the last lies in an interval of bounded length. Sum the remaining geometric weights and then sum
\[
 C\sum_{s\ge0}(1+s)^{l-1}2^{\delta s}(n2^{-s})^d
                       \exp(-c'n2^{-s})
      =O(n^\delta(\log n)^{l-1}).
\]
For the last equality shift \(s\) by \(\lfloor\log_2 n\rfloor\). Positive shifts are summable because \(d-\delta>0\), and negative shifts have the displayed double-exponential suppression. This gives the full upper bound even when a section density is unbounded on singular level sets of the inclinations.

## 3. Pointwise exclusion and the integrated theorem

For an interior query point \(x=(x_i)_i\), put \(\eta_i=1-|x_i|>0\) and \(P_x=\prod_i\eta_i^{q_i}\). There are fixed positive constants for which
\[
        e^{-C nP_x}\ \le\ \mathbb P(x\notin P_n)\ \le\ C'e^{-c nP_x}.    \tag{4}
\]
For the lower bound take the cap through \(x\) with \(u_i=x_i/|x_i|\) (any direction if \(x_i=0\)) and \(v_i\) proportional to \(\eta_i^{-1}\). Then \(t_i=m\eta_i\). The cap is contained in the product of the corresponding block strips, of mass at most \(C P_x\) by (3). Its signed height is nonnegative, so by symmetry and absolute continuity its mass \(p\) is at most \(1/2\). The probability of no sample there is \((1-p)^n\ge e^{-2np}\); almost surely no sample is exactly on the given hyperplane, so this event excludes \(x\). This radial-cap lower bound and its Efron application also arose independently from the companion's wet-region argument.

For the upper, if \(x\notin P_n\), a strict separating hyperplane through \(x\) gives an empty open cap of the preceding form. The labels of such caps are greatly restricted by \(x\). When \(b_i<1\) they require \(\eta_i\le D_i(u_i,x_i)\le b_i\) and \(|u_i-x_i|\le\sqrt{2b_i}\), so there are at most \(O(1)\) snapped directions per depth, by the local packing bound. If \(b_i=1\) the whole net is finite of fixed size. In either case \(\eta_i\le b_i\) and \(j_i\le J_i=\lfloor\log_2(1/\eta_i)\rfloor\). Write \(k_i=J_i-j_i\ge0\); then \(P\ge P_x 2^{\sum q_i k_i}\). Each label forces its \(Q_{\rm in}\) to contain no samples. At \(z=nP_x\ge1\), the union bound gives
\[
 \mathbb P(x\notin P_n)\le C\sum_{k\in\mathbb Z_{\ge0}^m}
              \exp(-c z\,2^{\sum q_i k_i})
         \le C' e^{-cz/2}.
\]
For the last step use \(z\,2^{\sum q_i k_i}\ge (z+2^{\sum q_i k_i})/2\) and sum. For \(z<1\) enlarge \(C'\) and use the trivial bound one. This proves (4).

Under \(\nu=\mu_{\beta'}\), the independent radial deficits have densities proportional to \((1-\eta_i)^{d_i-1}[\eta_i(2-\eta_i)]^{\beta_i'}\), hence upper comparable to \(\eta_i^{\beta_i'}\) on \((0,1)\) and lower comparable on \((0,1/2)\). Integrating (4) and putting \(z_i=\eta_i^{q_i}\) reduces to product integrals with weights \(z_i^{a_i-1}\), \(a_i=(\beta_i'+1)/q_i\). These give \(n^{-\alpha}(\log n)^{l'-1}\): in logarithmic coordinates \(s_i=-\log z_i\), factor out \(e^{-\alpha\sum s_i}\) and integrate the nonleading exponential weights. The volume of a unit band in the sum of the \(l'\) leading coordinates is \(O((1+\sum s_i)^{l'-1})\); shift the sum by \(\log n\) to obtain the upper bound. For the lower, keep the nonleading coordinates in fixed interior intervals and the leading sum in \([\log n,\log n+1]\), with each leading \(s_i\) bounded below by the fixed cutoff \(q_i\log 2\). This band's volume is \(\asymp(\log n)^{l'-1}\), the weight is \(\asymp n^{-\alpha}\), and the exponential cap factor is bounded below. This proves (2), including ties.

Taking \(\beta'=\beta\) gives \(a_i=1-\delta_i\), so Efron's identity yields \(\mathbb E f_0(P_n)=n\,\mathbb E\mu_\beta(G\setminus P_{n-1})\asymp n^\delta(\log n)^{l-1}\). Every vertex of a simplicial \(d\)-polytope appears in at least one \(j\)-face, and each \(j\)-face contains exactly \(j+1\) vertices. Every \(j\)-face also appears in a facet. Thus \(f_0/(j+1)\le f_j\le\binom d{j+1}f_{d-1}\), giving (1) with the facet upper bound. These orders also transfer to Poisson sample sizes by concentration and the deterministic polynomial face bound (and \(\nu\)-missing mass at most one).
