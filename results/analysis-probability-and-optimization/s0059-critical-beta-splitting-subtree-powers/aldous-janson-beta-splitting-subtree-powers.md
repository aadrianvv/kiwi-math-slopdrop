# The first-order subtree-power phase transition in critical beta-splitting trees

**Original target and scope.** [Aldous–Janson, *The Critical Beta-splitting Random Tree II*, §6.2 and Open Problem 16, arXiv:2303.02529v3 pp. 56–57](https://arxiv.org/pdf/2303.02529v3#page=56) ask for a detailed analysis of the sum \(S_n(z)=\sum_{v\ {\rm internal}}|v|^z\), where \(|v|\) is the number of descendant leaves in the discrete critical beta-splitting tree. They propose a linear mean for real \(z<1\), record the known \(n(\log n)^2\) mean at \(z=1\), and give a heuristic \(n^2\log n\) mean at \(z=2\). We prove the first-order limit at every real exponent, holomorphic process convergence off the critical line, and the full computable joint law of the nonconstant supercritical limit. This does not yet settle centered fluctuations at \(z\le1\) or the complex line \(\Re z=1,\ \Im z\ne0\). The author's [December 2026 status/bibliography](https://www.stat.berkeley.edu/~aldous/beta_bibliography.pdf) supplies the recent surrounding literature; a targeted search found no earlier theorem for the full exponent-family process and joint laws; the p=1 and p=2 special-case limit laws are prior as clarified below. In particular the known individual fringe-count and single-leaf-height CLTs are inputs, not novelty claims. [Brandenberger–Chin–Mossel, arXiv:2505.24821v3 pp. 3–4, after (1.7)](https://arxiv.org/pdf/2505.24821v3#page=3) already prove the real subcritical *mean* equivalent, by their weighted occupation result with the test \(m^{b-1}\), \(b<1\). The almost sure and moment concentration there, and the supercritical random-law description, are the new conclusions.

Put \(a=6/\pi^2\), \(H_j=\sum_{i=1}^j1/i\), and couple all finite trees by restriction of the standard continuous-time exchangeable fragmentation, erasing clock labels afterwards. Write \(P(t)=(P_i(t))_{i\ge1}\) for its asymptotic clade masses at time \(t\), and
\[
 \kappa(p)=\psi(p)-\psi(1),\qquad Y_p=\int_0^\infty\sum_i P_i(t)^p\,dt
 \quad(\Re p>1).
\]
For real positive masses the complex power uses the real logarithm, and a zero mass contributes zero in this half-plane.

**Theorem.** In this common coupling the following converge almost surely and in every finite \(L^q\), \(q\ge1\); on each open half-plane the convergence also holds in these senses locally uniformly as holomorphic functions:
\[
\begin{array}{ll}
 \displaystyle \frac{S_n(z)}n\longrightarrow
   a\sum_{m=2}^{\infty}\frac{H_{m-1}\,m^{z-1}}{m-1}, &\Re z<1,\\[6pt]
 \displaystyle \frac{S_n(1)}{n(\log n)^2}\longrightarrow \frac a2,&\\[6pt]
 \displaystyle \frac{S_n(z)}{n^z\log n}\longrightarrow Y_z,&\Re z>1 .
\end{array} \tag{1}
\]
The nondegenerate laws on real \(p>1\) and their joint laws are determined by the explicit moment scheme in §4. In particular
\[
 \mathbb E Y_p=\kappa(p)^{-1},\qquad
 \operatorname{Cov}(Y_p,Y_q)=
 \frac{\int_0^1 [1-u^p-(1-u)^p][1-u^q-(1-u)^q]\,du/[2u(1-u)]}
      {\kappa(p)\kappa(q)\kappa(p+q)} . \tag{2}
\]
Thus \(S_n(2)/(n^2\log n)\) converges to a nonnegative, non-Gaussian law of mean \(1\) and variance \(2/11\), rather than to the mean constant.

The special case \(p=2\) is prior: [Schubr, Theorem 1.4 and Remark 5.1](https://research.luminaryoddities.org/LO-2026-0590/v/4/files/BalanceIndicesBetaSplitting.pdf) derives the same integrated limit and moments, also crediting [Shmalo](https://doi.org/10.5281/zenodo.24237789). It is recovered inside the joint exponent-family result; the p=1 Sackin law of [He](https://doi.org/10.5281/zenodo.25025960) and Shmalo is also prior.

## 1. The fragmentation and a uniform survival bound

Use the exchangeable construction of [Aldous–Janson III, §§4, 6](https://arxiv.org/abs/2412.09655), equivalently the homogeneous conservative binary fragmentation with the symmetric dislocation description
\[
 \nu(du)=\frac{du}{2u(1-u)},\qquad x\mapsto (ux,(1-u)x).
\]
Here the dislocation integral is over the whole interval, with the two orientations equally represented. In the Poisson paintbox description, a restriction to \(m\) labels in a block has nonempty child sizes \(i,m-i\) at rate \(\binom mi\int u^i(1-u)^{m-i}\nu(du)=m/[2i(m-i)]\). Thus the total visible rate is \(H_{m-1}\), and the embedded split agrees exactly with the discrete model. The same construction shows no dust at each fixed finite time: the size of a tagged limiting block is the product of its chosen child fractions, with Lévy intensity \(du/(1-u)\) for a child fraction \(u\). The logarithmic increments have finite truncated first moment and finite mass away from zero, so the product stays positive at every fixed finite time. By the exchangeable paintbox this implies \(\sum P_i(t)=1\) almost surely for fixed \(t\).

At time \(t\) let \(Q_{n,p}(t)=\sum_{m\ge2}(m/n)^p\) over nonsingleton blocks in the \(n\)-label restriction. The relative sizes of *all* its blocks converge almost surely in \(\ell^1\) to the limiting masses at each fixed time: enumerate blocks by least label in the entire exchangeable partition, use coordinate frequency limits and total mass one. For \(\Re p>1\) this gives \(Q_{n,p}(t)\to Q_p(t)=\sum_i P_i(t)^p\); the omitted singleton term is at most \(n^{1-\Re p}\). Likewise
\[
 \frac1{\log n}\sum_{m\ge2}H_{m-1}(m/n)^p\longrightarrow Q_p(t), \tag{3}
\]
since for a positive limiting fraction the rate ratio tends to one, the ratios are uniformly bounded for all \(n\ge2\), and the remaining small fractions have vanishing tail contribution.

Let \(R_n(t)\) be the fraction of ordered distinct label pairs among the first \(n\) still in the same block. In the two-label restriction separation has rate \(H_1=1\), so \(\mathbb E R_n(t)=e^{-t}\). More strongly, \(R_n(t)=\mathbb E[\mathbf1_{\{1,2\ {\rm together\ at}\ t\}}\mid\mathcal G_n(t)]\), with \(\mathcal G_n(t)\) the sigma field of events for the partition invariant under permutations of the first \(n\) labels. This is the finite-group averaging identity for an exchangeable law, and these fields decrease. The reverse-martingale \(L^2\) maximal inequality, first for \(2\le n\le N\) and then \(N\to\infty\), gives \(\mathbb E\sup_n R_n(t)\le2e^{-t/2}\). Now \(Q_{n,2}(t)\le2R_n(t)\), since \(m^2\le2m(m-1)\) for \(m\ge2\). For real \(p>1\), \(Q_{n,p}\le Q_{n,2}^{\eta}\) with \(\eta=\min(p-1,1)\): if \(p<2\), apply concave Jensen to the size-biased empirical fraction, set to zero at a singleton; if \(p\ge2\), use \(x^p\le x^2\). As \(Q_{n,p}\le1\), this gives
\[
 \mathbb E\sup_n Q_{n,p}(t)\le C_p e^{-\eta t/2},\qquad
 \|\sup_n Q_{n,p}(t)\|_q\le C_{p,q}e^{-\eta t/(2q)}. \tag{4}
\]
Equations (3)–(4), Fubini and dominated convergence prove convergence of the integrated rate-normalized quantities to \(Y_p\), almost surely and in all finite \(L^q\). Complex exponents have the same bounds with a smaller fixed real exponent \(>1\) on each compact set. The pointwise-in-time convergence and domination also make \(Y_z\) holomorphic in \(\Re z>1\) almost surely.

## 2. Removing the clocks above the transition

For real \(p>1\), let \(A_n(t)\) charge \((m/n)^p\) at each visible split of an \(m\)-clade by time \(t\). In the filtration of the \(n\)-label restriction its compensator is \(C_n(t)=\int_0^t\sum_{m\ge2} H_{m-1}(m/n)^p\,ds\). Write \(M_n=A_n-C_n\). Each jump of \(A_n\) is at most 1, so \([M_n]_\infty=\sum(\Delta A_n)^2\le A_n(\infty)\). The martingale moment inequality, for \(q\ge2\), gives
\[
 \|M_n(\infty)\|_q\le C_q\|A_n(\infty)\|_{q/2}^{1/2}
 \le C_q\big(\|M_n(\infty)\|_q+\|C_n(\infty)\|_q\big)^{1/2}.
\]
All moments are finite for each \(n\), because only \(n-1\) visible splits occur, with independent exponential holding clocks conditional on the genealogical split tree. By (4), \(\|C_n(\infty)\|_q=O_{p,q}(\log n)\). Solving the quadratic inequality yields \(\|M_n(\infty)\|_q=O_{p,q}(\sqrt{\log n})\), so (1) holds in \(L^q\). For complex \(z\) the same conclusion follows by applying the inequality to real and imaginary parts: squared jumps are bounded in sum by \(A_n(\Re z,\infty)\), whose moments are bounded by the real estimate.

For almost sure convergence take \(n_j=\lfloor e^{\sqrt j}\rfloor\) for large \(j\). The moment bound with any \(q>4\) and Borel–Cantelli work since \(\log n_j\sim\sqrt j\). The raw \(S_n(p)\) is nondecreasing in \(n\) for real \(p>1\) under restriction: each split visible with fewer labels is visible with more, and its parent has at least as many labels. Also \(n_{j+1}/n_j\to1\), so interlacing extends the almost sure limit to all \(n\). Impose this for a countable dense set of real \(p>1\). In the complex half-plane the analytic functions are then almost surely locally bounded, using the bound by a smaller rational exponent on each compact set, and the holomorphic convergence theorem gives local uniform convergence to \(Y_z\). The same real bound at any such exponent has uniformly bounded \(L^{2q}\) norms, so local-uniform almost sure convergence implies local-uniform \(L^q\) convergence.

## 3. Subcritical and critical first-order limits

Use the moment identity in [Aldous–Janson IV, (4.8), (5.3)](https://arxiv.org/pdf/2412.12319#page=12): with the same \(a\), the potential measure \(\Upsilon\) has transform \(\int p^w\Upsilon(dp)=1/\Phi(w)\) for \(w>0\), where \(\Phi(w)=\psi(w+1)-\psi(1)=\sum_{j\ge1}(1/j-1/(j+w))\). We need only the positive decomposition \(\Upsilon(dp)=a\,dp/p+p\,\omega(dp)\) on \((0,1]\), with \(\omega\) a positive finite measure on \([0,1]\). Here is an elementary proof. Truncate the last sum at \(k\). Its reciprocal has the partial fractions \(1/H_k+a_k/w+\sum_j c_j/(w+\ell_j)\), with \(a_k=(\sum_{j\le k}j^{-2})^{-1}\), \(\ell_j>1,\ c_j>0\), because the real poles interlace with simple real zeros and the derivative at each zero is positive. Evaluation at \(w=-1\) gives \(1/H_k+\sum c_j/(\ell_j-1)=a_k\). Thus the residual measures \(H_k^{-1}\delta_1+\sum_j c_jp^{\ell_j-2}dp\) have mass \(a_k\); take any weak limit \(\omega\). The moments of \(a_k\,dp+p^2\omega_k\) converge to those of \(p\,\Upsilon(dp)\), proving the decomposition by compact moment uniqueness. A possible residual atom at zero does not affect any integral against \(p\,\omega\).

The expectation formula for the number \(N_n(m)\) of size-\(m\) clades is
\[
 \frac{\mathbb E N_n(m)}n =\frac{H_{m-1}}{m}
       \int\mathbb P(\operatorname{Bin}(n-1,p)=m-1)\,\Upsilon(dp).
\]
Consequently the part \(a\,dp/p\) gives exactly the first line of (1) with the series truncated at \(m=n\), by the beta integral. For a compact set of exponents with maximum real part \(b<1\), choose numbers \(\max(0,b)<\tau<\theta<1\) with \(\theta>1/2\). The remainder after division by \(n\) is bounded in modulus by
\[
 C\int p\,\mathbb E(1+Z)^{\tau-1}\,\omega(dp)=O(n^{\tau-1}),
 \qquad Z\sim\operatorname{Bin}(n-1,p),
\]
uniformly on that compact set. Indeed \(H_Z(1+Z)^{b-1}\le C(1+Z)^{\tau-1}\), while the binomial lower-tail bound gives \(\mathbb E(1+Z)^{\tau-1}\le C(1+np)^{\tau-1}\) by splitting at half its mean, and \(p(1+np)^{\tau-1}\le n^{\tau-1}\). The omitted series tail is \(O(n^{b-1}\log n)\). Thus the unnormalized mean differs from \(n\) times its limiting holomorphic coefficient by \(O(n^\theta)\) uniformly on compacts.

To concentrate, expose the genealogical tree split by split in depth-first order. Let \(M_m(z)=\mathbb E S_m(z)\). The centered additive functional is the sum over internal nodes of martingale differences
\[
 M_i(z)+M_{m-i}(z)
  -\mathbb E_{j\sim q_m}[M_j(z)+M_{m-j}(z)]
\]
when the size-\(m\) split chooses the first child size \(i\). The deterministic toll \(m^z\) cancels; the common linear mean term cancels as well. Each difference is bounded by \(C m^\theta\) locally uniformly in \(z\). Its squared-increment sum is bounded by \(C S_n(2\theta)\), and \(2\theta>1\); the already proved supercritical estimate therefore gives
\[
 \|S_n(z)-M_n(z)\|_q\le C_q n^\theta\sqrt{\log n},\qquad q\ge2.
\]
Use real and imaginary parts for complex \(z\). On a fixed compact set Cauchy's formula on finite slightly larger disks converts these uniform pointwise moment estimates to the same bound for the supremum (choose \(\theta\) for their union). Since \(\theta<1\), choosing \(q\) large gives summable error probabilities, hence all-\(n\) almost sure convergence as well as convergence in every finite \(L^q\).

At \(z=1\), \(S_n(1)/n\) is the conditional mean of the hop height of a uniformly tagged leaf. [Aldous–Pittel, Theorems 1.2 and 1.7](https://arxiv.org/pdf/2302.05066#page=4) give the mean expansion and centered fluctuations of that height in all moments, so Jensen bounds the \(L^q\) norm of \(S_n(1)/(n(\log n)^2)-a/2\) by \(O_q((\log n)^{-1/2})\). The same summable subsequence and monotone interpolation as for real \(p>1\) give the almost sure statement. Its expectation coefficient was already noted in the original problem's paragraph.

## 4. Exact moments of the supercritical law

Let \(X_p(x)=\sum_i x_i^p\) for a fragmentation state \(x\) with total mass at most one, \(d_p(u)=1-u^p-(1-u)^p\), and \(G_{\boldsymbol p}=\prod_{j=1}^k X_{p_j}\) for real \(p_j>1\). For a subset \(A\) of indices let \(\boldsymbol p^A\) merge the corresponding exponents into their sum, and set \(c_A=\int\prod_{j\in A}d_{p_j}(u)\nu(du)\). Expansion at a binary split gives the generator exactly:
\[
 \mathcal L G_{\boldsymbol p}
   =-\Big(\sum_j\kappa(p_j)\Big)G_{\boldsymbol p}
     +\sum_{|A|\ge2}(-1)^{|A|}c_A G_{\boldsymbol p^A}. \tag{5}
\]
Indeed \(X_{p_j}\) jumps by \(-x_i^{p_j} d_{p_j}(u)\) at a split of fragment \(i\); summing over \(i\) gives the merged exponent. The compensated generator identity applies to these bounded functions: the sum of absolute jump compensators per unit time is bounded by \(\sum_j\int d_{p_j}\,d\nu<\infty\), since the sums of the relevant fragment powers are \(\le1\). The single-exponent integral is \(\int d_p\,d\nu=\int_0^1(1-u^{p-1})/(1-u)\,du=\kappa(p)\), by symmetry.

Define \(R G(x)=\int_0^\infty \mathbb E_x G(P(t))\,dt\) on products of at least one power sum. Each \(G\le X_{p_j}\) and \(\mathbb E_x X_p(P(t))=e^{-t\kappa(p)}X_p(x)\), so integrating (5) gives the finite triangular recursion
\[
 R G_{\boldsymbol p}
 =\frac{G_{\boldsymbol p}+\sum_{|A|\ge2}(-1)^{|A|}c_A R G_{\boldsymbol p^A}}
        {\sum_j\kappa(p_j)}. \tag{6}
\]
For the integrated variables \(I_p=\int_0^\infty X_p(P(t))\,dt\) started from any such state, let \(F_\varnothing=1\) and \(F_J(x)=\mathbb E_x\prod_{j\in J}I_{p_j}\). Ordering the earliest time in the product integral and using the fragmentation Markov property gives \(F_J=R[\sum_{j\in J}X_{p_j}F_{J\setminus\{j\}}]\). Formulas (5)–(6) therefore compute every joint moment at \(x=(1,0,\ldots)\). These moments determine the law: \(\|I_p\|_k\le k/\kappa(p)\) from \(0\le X_p\le1\), the exponential first-moment bound and Minkowski, giving exponential moments in a neighborhood of zero, also for finite sums. For two exponents the recursion gives (2) directly. At \(p=q=2\), the numerator is \(1/3\), \(\kappa(2)=1\), and \(\kappa(4)=11/6\). For every real \(p>1\) the numerator at \(p=q\) is strictly positive; a nonnegative law with this variance cannot be Gaussian.
