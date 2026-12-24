# A superlogarithmic remainder for the sidedness of well-spread Poisson line cells

[Bonnet–Calka–Reitzner, *Cells with many facets in a Poisson hyperplane tessellation*, Adv. Math. 324 (2018), pp. 204–205](https://arxiv.org/pdf/1608.07979#page=3) prove \(\log P(f(Z)=n)=-2n\log n/(d-1)+\Theta(n)\) under their well-spread condition and explicitly ask whether the \(\Theta(n)\) term is \(cn+\Theta(\log n)\). They define well spread [one page earlier](https://arxiv.org/pdf/1608.07979#page=2) by the directional law dominating a positive multiple of surface area on some spherical cap; this is a lower domination, not absolute continuity. Their proposed expansion is **false in this well-spread class, already in the plane**. The strictly positive smooth diffuse case has a sharp positive answer in the separate sidedness manuscript. No assertion concerning \(d\ge3\) is needed for the counterexample.

## Statement and example

In unoriented coordinates \([0,\pi)\times\mathbb R\) (normal angle, signed offset), consider the stationary line process with intensity \(\nu(d\theta)\,dh\), where
\[
 \nu=a(\theta)d\theta+\sum_{j\ge1}A_j\delta_{\theta_j},
 \qquad a>0\ \ \pi\text{-periodic } C^2,\quad
 \theta_j\text{ distinct modulo }\pi,\quad A_j>0,\quad \sum_j A_j<\infty .
\]
For example take \(a\equiv1\), \(\theta_j=\pi/(j+2)\), \(A_j=2^{-j}\). The even spherical directional law in this example is the \(\pi\)-periodic extension of \(\nu\), divided by its total \(2\pi+2\); it dominates \((2\pi+2)^{-1}\) times arc length **on the whole circle**, hence satisfies the BCR condition. The positive diffuse part guarantees bounded cells, and the signed-offset intensity has no atoms, ruling out triple intersections a.s.; parallel lines are allowed.

Write \(\widetilde\nu\) for that even extension before normalization, let
\[
 b(\theta)=\tfrac14\int|\sin(\theta-\varphi)|\,\widetilde\nu(d\varphi),
 \quad q=\sqrt{a/b},\quad T=\int_0^{2\pi}q,\quad c=2+2\log(T/2).
\]
For the typical cell \(Z\) with number of sides \(N\), we prove
\[
 \boxed{\qquad
 \log P(N=n)=-2n\log n+cn+o(n),\qquad
 \frac{\log P(N=n)+2n\log n-cn}{\log n}\longrightarrow+\infty .
 \qquad} \tag{1}
\]
In particular changing the linear coefficient cannot fix the expansion: its value \(c\) is uniquely determined by the first limit.

## 1. Exact split by atomic side set and Jacobian bounds

Use the angle/length coordinates of the diffuse and finite-mixed companions. Let \(\mathcal A\) be the countable set of directed atomic normals (both opposite copies), \(A_\vartheta\) their weights, and \(\rho_\vartheta=A_\vartheta/[b(\vartheta)q(\vartheta)]\). The sine series defining \(b\) converges uniformly by \(\sum A_j<\infty\), its Lipschitz norm is finite by the same summability, and it is bounded below by \(\min a>0\). Distributionally \(b''+b=\widetilde\nu\); therefore its a.e. first derivative has bounded variation. It follows that \(q\) is positive Lipschitz, bounded away from zero, and \(g'=(\log q)'=\frac12(a'/a-b'/b)\) has bounded variation on the circle. In particular
\[
 \sum_{\vartheta\in\mathcal A}\rho_\vartheta
       \le 2\sup_\theta (bq)^{-1}\sum_j A_j <\infty. \tag{2}
\]
The intensity \(\xi=\frac12\iint_{[0,\pi)^2}|\sin(\theta-\varphi)|\,d\nu(\theta)d\nu(\varphi)\) is positive finite. The same polygon closing and void identities apply: no Poisson line has any given offset, repeated physical lines are null in tuple integration, and the probability of no additional line crossing a prescribed polygon is \(e^{-\int h_P\,d\widetilde\nu}=e^{-\sum_i b(\theta_i)\ell_i}\), using the full measure, including atoms not selected as sides.

A polygon has at most one side with any given **directed** normal. Thus the side set at atomic directions is some finite \(F\subset\mathcal A\) of size \(r\le n\). Write \(p_{n,F}\) for its joint probability with \(N=n\). The exact disintegration in the finite-mixed companion holds for each \(F\) without any truncation of the void intensity:
\[
 p_{n,F}=\xi^{-1} \Big(\prod_{\vartheta\in F}\rho_\vartheta\Big)
              D_{n,F}\ E_F[R_n f_{\theta,n}(0)]. \tag{3}
\]
Here \(U=\int_0^\theta q\) controls the gap coordinate of period \(T\), \(\alpha_i\) are circular angle gaps, \(\beta_i\) the \(U\)-gaps, and \(R_n=\mathbf1_{\max\alpha_i<\pi}\prod_i q(\theta_i)\sin\alpha_i/\beta_i\). The density \(f_{\theta,n}(0)\) imposes closure on the sum \(\sum_iE_i v(\theta_i)/b(\theta_i)\) of independent rate-one exponential lengths in the normalized coordinates. More precisely the product is set to zero on invalid meshes. To see why no finite-atom assumption enters, sum the oriented Mecke integral over all possible finite sets of pinned normals, discard invalid repeated outward directions, and for each such set integrate the remaining directions against \(a(\theta)d\theta\); Tonelli supplies the countable sum. The offset-to-length determinant and the closing delta are independent of the remaining angular intensity outside the selected tuple, whose only role is the full void rate just computed.

For no pins, \(D_{n,\varnothing}=T^{2n}/[n(2n-1)!]\). For \(r\ge1\), let \(L_j>0\) be the lengths of the \(r\) successive pinned intervals in \(U\). Their Dirichlet(2) partitions into \(k_j\ge1\) gaps, \(\sum k_j=n\), have unnormalized total
\[
 D_{n,F}=\sum_{\sum k_j=n}\prod_j\frac{L_j^{2k_j-1}}{(2k_j-1)!}
  =\frac{T^{2n-r}}{(2n-r)!}P(\text{all }r\text{ interval counts odd}) . \tag{4}
\]
The counts are from \(2n-r\) independent uniform samples. This identity gives \(D_{n,F}\le T^{2n-r}/(2n-r)!\) **uniformly in every finite \(F\) and every \(1\le r\le n\)**. No spacing bound on the pinned atoms is required. For each fixed \(F\), the probability on the right tends to \(2^{1-r}\) by the parity expansion, whose only nondecaying terms are the two all-equal signs.

Both uniform estimates for the Jacobian/closure hold in this countable setting. First, \(\prod_i q_i\alpha_i/\beta_i\le\exp(2\pi\operatorname{Lip}g)\). In a valid mesh pick the gap with largest \(\beta_i\). The two adjacent exponential directions yield a density bounded by \(C/|\sin\alpha_i|\) by their determinant, and convolution with other directions only decreases the bound. Cancel that sine in \(R_n\) and use \(\beta_i\ge T/n\) to obtain
\[
 R_n f_{\theta,n}(0)\le Cn \tag{5}
\]
uniformly over all meshes and pin counts. Second, on small-gap meshes \(R_n\to1\) uniformly, even with infinitely many kinks. Indeed, on a lifted angle interval \(I_i\) of length \(\alpha_i\) the deviation of \(g\) from its chord is at most \(\alpha_i\operatorname{Var}_{I_i^\circ}(g')\), since the chord slope is the average of the a.e. derivative. Writing \(\Delta_i g=g(\theta_{i+1})-g(\theta_i)\), the log average of the exponential of that chord increment is \(\Delta_i g/2+O((\Delta_i g)^2)\). The chord error changes the log average by at most its sup-norm. Consequently
\[
 \left|\log\frac{q_i\alpha_i}{\beta_i}+\frac12\Delta_i g\right|
 \le C\alpha_i^2+\alpha_i\operatorname{Var}_{I_i^\circ}(g').
\]
The \(\Delta_i g\) telescope, the open intervals have disjoint interiors, and \(\sum_i\alpha_i=2\pi\). Adding \(\sum_i\log(\sin\alpha_i/\alpha_i)=O(\sum_i\alpha_i^2)\) when \(\max\alpha_i\) is small proves \(\log R_n=O(\max\alpha_i)\).

## 2. Fixed-subset lower bounds versus the total upper bound

Fix any finite \(F\). Under (4)'s odd-count law, keeping every second interior sample with the pinned endpoints generates the Dirichlet(2) gaps, and the Fourier/closure calculation of the finite-mixed companion applies verbatim: \(w=v/b\) is Lipschitz, the picked angular sum differs by \(O_F(1)\) from half the iid sum by bounded variation, and parity conditioning does not change the iid CLT for fixed \(F\). For the empty set use the same every-other construction with one uniformly marked angle and one interval of length \(T\). In either case, the picked vector sum divided by \(\sqrt n\) converges to a centered normal of covariance \(M/2\), where \(M=\int_0^{2\pi}(q/T)ww^\top\) is positive definite (the mean is zero by antipodal symmetry). The exponential-length conditional covariance approaches \(M\), with density local limit uniform on good meshes by the characteristic-function majorant \((1+c_0|y|^2/n)^{-c_0n}\) from positive angular spread. Bad meshes have probability \(O_F(n e^{-c_F\sqrt n})\) by the iid counting construction and Chernoff, so (5) controls their contribution. With the just-proved \(R_n\to1\) and the Gaussian factor \(E e^{-G^\top M^{-1}G/2}=2/3\) for \(G\sim N(0,M/2)\), this proves \(nE_F[R_n f_{\theta,n}(0)]\to1/(3\pi\sqrt{\det M})\). Equations (3)–(4) therefore give
\[
 p_{n,F}\sim C_*\frac{T^{2n}}{n(2n)!}\Big(\frac nT\Big)^r
          \prod_{\vartheta\in F}\rho_\vartheta,\qquad
 C_*=\frac{2}{3\pi\xi\sqrt{\det M}} . \tag{6}
\]
All asymptotics in (6) are for fixed \(F\); none are used uniformly in \(F\).

For the uniform upper bound put \(H_n=T^{2n}/[n(2n)!]\). Equations (3)–(5) for \(r\ge1\) and the explicit unpinned normalization show
\[
 p_{n,F}\le C n^2 H_n \prod_{\vartheta\in F}(2n\rho_\vartheta/T)
\]
(including \(F=\varnothing\), with its empty product). Sum over all finite sets of size at most \(n\) and bound by the full nonnegative product to get
\[
 p_n=P(N=n)\le C n^2 H_n\prod_{\vartheta\in\mathcal A}(1+2n\rho_\vartheta/T).
\]
The logarithm of this product divided by \(n\) tends to zero by dominated convergence on the countable set, since \(n^{-1}\log(1+2n\rho_\vartheta/T)\le 2\rho_\vartheta/T\) and (2) holds. The unpinned case of (6) gives \(p_n\ge c_0H_n\) for all large \(n\). Stirling thus pins down the linear coefficient in (1), with
\[
 \log H_n=-2n\log n+cn-\tfrac32\log n+O(1).
\]
For any fixed \(r\) choose \(F\) of cardinality \(r\), all with positive weights. Equation (6) then gives \(p_n\ge c(F)n^r H_n\) eventually. Hence the liminf of the second ratio in (1) is at least \(r-\tfrac32\) for **every** finite \(r\), proving that the ratio tends to \(+\infty\). This step uses one fixed \(F\) at a time and does not exchange its asymptotic with the sum of varying \(F\).

**What is and is not refuted.** The planar example meets the exact hypothesis of the BCR matching-order theorem and is consistent with that theorem. It refutes the proposed logarithmic remainder, even if one only asks \(O(\log n)\), for the full well-spread class. It does not refute the smooth positive directional-density result proved in the companion. The finite-atomic-only examples of BCR Thm. 1.6 or Hug–Schneider Thm. 12.4.5 are not counterexamples of this kind: the latter assumptions have a bounded facet count, while here a positive smooth component gives positive probabilities at arbitrarily large \(n\). Targeted searches for the original log-remainder question, atom mixtures and many-facet asymptotics found the BCR order bounds, the explicitly nonrigorous isotropic equivalent of Hilhorst–Calka, and the bounded-count purely atomic examples, not this counterexample.
