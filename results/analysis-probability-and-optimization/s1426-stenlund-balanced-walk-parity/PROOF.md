# One holding site is exactly enough for Stenlund's parity condition

Research manuscript, 19 December 2026 UTC.

Let \(P\) be the balanced nearest-neighbor transition kernel on \(\mathbb Z\),
\[
 P(x,x\pm1)=p_x,\qquad P(x,x)=1-2p_x,\qquad 0<p_x\le\tfrac12.
\]
Write \(u_n(x,y)=P^n(x,y)\). No uniform lower bound on \(p_x\) or mean assumption is imposed. The following conditions are equivalent:
1. \(P\) is aperiodic.
2. There is a row \(a\in\mathbb Z\) with \(p_a<1/2\).
3. For any one (equivalently, every) fixed start \(x\),
\[
 \sup_{n\ge1}\sqrt n\sup_{N\ge n}\sum_{m=n}^{N}
                 [u_{2m+2}(x,x)-u_{2m+1}(x,x)]<\infty .           \tag{1}
\]
Indeed, in the aperiodic case one has the stronger estimates
\[
 |u_{n+1}(x,x)-u_n(x,x)|\le C_x(1+n)^{-3/2},\qquad
 \sup_y p_y|u_{n+1}(x,y)-u_n(x,y)|\le C_x(1+n)^{-1}.            \tag{2}
\]
The diagonal power \(3/2\) cannot be increased in this class. For example any environment with exactly one holding site, and \(p_x=1/2\) elsewhere, is a nonlazy example to (1).

**Original questions and priority.** [Stenlund, *A local limit theorem for random walks in balanced environments*, ECP 18 no. 19 (2013), Theorem 3 and discussion, PDF p. 5](https://arxiv.org/pdf/1206.5182#page=5) uses exactly (1) at \(x=0\) as (A4), proves it for lazy walks, and leaves its equivalence with aperiodicity unproved, having observed numerical indications. [Csáki–Földes, *Some Open Questions About the Anisotropic Random Walks*, Entropy 26 (2024), §4, Theorem 15, Remark 5 and Questions 4–5](https://pmc.ncbi.nlm.nih.gov/articles/PMC11675976/pdf/#page=9) repeat precisely (1) as condition (iii) for the vertical coordinate, ask for nonlazy examples and a simpler equivalence. The theorem resolves both, and proves the precise equivalence suggested in both papers. Stenlund's other hypotheses for his local limit theorem remain separate. Csáki–Földes Question 6 on the two-dimensional return probability is a separate matter, treated more generally by the existing [exact return-asymptotic manuscript](../s1343-anisotropic-walk-recurrence-return-range/anisotropic-walk-exact-return-asymptotic.md); it is not counted again here.

## 1. Negative spectrum is controlled by one killed lazy walk

The chain is irreducible, and a return in two steps is possible at every \(x\). Visiting any site with \(p_a<1/2\) permits inserting a hold between a path from \(x\) to \(a\) and its reverse, so the period is one exactly in that case; otherwise the chain is the period-two simple walk. On \(\ell^2(\pi)\), \(\pi_x=1/p_x\), the operator \(P\) is a self-adjoint contraction. Put \(U f(x)=(-1)^x f(x)\), and let
\[
 R=\frac{I-UPU}{2}.
\]
It is a positive semidefinite operator and a substochastic kernel. Its row at \(z\) is \(2p_z\) times the row of the constant lazy simple walk \(K\), whose jumps have probabilities \(1/4,1/4\) and hold probability \(1/2\). Fix \(a\) with \(b=2p_a<1\). Entrywise, \(R\) is dominated by \(K\) and by the substochastic kernel obtained from \(K\) by multiplying its row at \(a\) by \(b\).

For this latter killed walk, starting at \(x\), survival to time \(n\) is at most \(C_{x,a,b}(1+n)^{-1/2}\). To see this, the initial hitting time \(H_a\) under \(K\) has tail bounded by \(C(1+|x-a|)/\sqrt{1+n}\), and its strict interreturn time \(\xi\) at \(a\) has tail bounded by \(C/\sqrt{1+n}\). These are the simple symmetric walk first-hitting estimates by reflection and the binomial mass bound, transferred to \(K\) by conditioning on the binomial number of nonholding steps (for a strict return, first expose its initial transition). At every visit to \(a\), including visits due to holding, the kill decision is an independent Bernoulli trial before the next transition. The number \(G\) of accepted trials before the first kill is geometric, independent of the \(K\) excursion lengths. For fixed \(g\ge1\),
\[
 \mathbb P(\xi_1+\cdots+\xi_g>n)
 \le g\,\mathbb P(\xi>n/g)
 \le C g^{3/2}/\sqrt{1+n}.
\]
Split at \(n/2\) between \(H_a\) and this excursion sum and use \(\mathbb E G^{3/2}<\infty\); one time-unit convention at killing does not affect the bound. Therefore \(\sum_z R^n(x,z)\le C_x/\sqrt{1+n}\).

Also \(\sup_{z,w}R^n(z,w)\le\sup_{z,w}K^n(z,w)\le C/\sqrt{1+n}\). Reversibility inherited from \(P\) gives
\[
 \sum_z R^n(z,x)=\sum_z (p_z/p_x)R^n(x,z)
       \le (2p_x)^{-1}\sum_z R^n(x,z).
\]
Divide \(n\ge3\) into three integers comparable to \(n\), expand \(R^n(x,x)\), and apply the survival bound to the first row and final column and the heat-kernel bound to the middle. It follows that
\[
 R^n(x,x)\le C_x(1+n)^{-3/2};
 \qquad \sup_y R^n(y,y)\le C(1+n)^{-1/2}.                         \tag{3}
\]
Small \(n\) are included by increasing \(C_x\). In particular no uniform ellipticity was used in this argument.

## 2. Temporal differences and the exact criterion

Let \(e_x=\delta_x/\sqrt{\pi_x}\) and let \(\mu_x\) be the probability spectral measure of \(P\) at \(e_x\). For any integer \(n\ge1\) and \(\lambda<0\), \(|\lambda|\le(1-\lambda)/2\) and \(1-\lambda\le2\). Therefore the absolute contribution of the negative spectrum to the diagonal difference in (2) is at most
\[
 2\left\langle e_x,\left(\frac{I-P}{2}\right)^n e_x\right\rangle_\pi
     =2R^n(x,x)\le C_x n^{-3/2}.                                  \tag{4}
\]
On the positive spectrum, the resolvent bound
\[
 \int\frac{d\mu_x(\lambda)}{h+1-\lambda}
 =\pi_x\sup_{f\ne0}\frac{|f(x)|^2}
               {h\sum_z\pi_z|f(z)|^2+\sum_z|f(z+1)-f(z)|^2}
 \le C\pi_x h^{-1/2},\qquad 0<h\le1,
\]
is the variational formula for the positive operator \(h+I-P\), followed by \(\pi_z\ge2\) and Fourier transform on the line. In fact the counting-space reciprocal Fourier multiplier is \((2h+4\sin^2(\theta/2))^{-1}\), whose integral is \(O(h^{-1/2})\). Thus \(\mu_x([1-h,1])\le C_x\sqrt h\). For \(\lambda\in[0,1]\), use \(\lambda^n(1-\lambda)\le e^{-n(1-\lambda)}(1-\lambda)\) and bins \(k/n\le1-\lambda<(k+1)/n\); summing \(C_x n^{-3/2}e^{-k}(k+1)^{3/2}\) proves the matching upper bound for the positive spectral contribution. This gives the first inequality in (2). The homogeneous lazy walk \(K\) has \(u_n(0,0)=4^{-n}\binom{2n}{n}\), hence \(u_{n+1}(0,0)-u_n(0,0)=-u_n(0,0)/(2n+2)\sim-(2\sqrt\pi)^{-1}n^{-3/2}\), proving sharpness in power.

For completeness, on the positive spectrum the operator with multiplier \((1-\lambda)\lambda^n\) has norm \(O(n^{-1})\). On the negative spectrum, the same pointwise bound used in (4), now with the spectral Cauchy–Schwarz inequality and (3), gives
\[
 \left|\left\langle e_x,{\bf1}_{[-1,0)}(P)(I-P)P^n e_y\right\rangle_\pi\right|
       \le 2\sqrt{R^n(x,x)R^n(y,y)}\le C_x n^{-1}.
\]
The matrix coefficient of an operator \(A\) between \(e_x,e_y\) is \(\sqrt{\pi_x/\pi_y} A(x,y)\); multiplying the kernel difference by \(p_y\) costs only a bounded factor \(1/\sqrt{\pi_x\pi_y}\) on these estimates. This proves the second inequality in (2). It also directly removes the one-time averaging in Stenlund's (8) whenever the assumptions for that averaged local limit hold: the difference of the two consecutive weighted terms is \(O(n^{-1})\), uniformly in the target lattice site.

In the aperiodic case absolute summation of the diagonal estimate proves (1). When all \(p_x=1/2\), the odd return probabilities vanish, and the even probabilities are of order \(m^{-1/2}\) by the binomial formula; for every \(n\ge1\) the supremum of the partial sums in (1) is infinite. This proves the equivalence.
