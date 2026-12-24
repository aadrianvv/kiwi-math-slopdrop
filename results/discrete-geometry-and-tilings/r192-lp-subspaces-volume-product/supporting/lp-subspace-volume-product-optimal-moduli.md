# The optimal volume-product stability modulus for real \(L_p\) subspaces

Research proof, 19 December 2026. A quantitative continuation of [R192](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r192-lp-subspaces-volume-product/PROOF.md), not a second answer to the same 2010 problem. This version supersedes the earlier quadratic-only estimate.

**Theorem.** Fix \(n\ge2,\ 1<p<2,\ q=p/(p-1)\). Let \(K\) be the unit ball of a real \(n\)-dimensional subspace of \(L_p\), in Lewis position:
\[
 \|x\|_K^p=\int |x\cdot u|^p\,d\sigma(u),\qquad \int uu^\top\,d\sigma(u)=I
\]
for a finite even positive measure \(\sigma\) on \(S^{n-1}\). Write \(\Delta=|K||K^\circ|/(|B_p^n||B_q^n|)-1\), and set
\[
 \psi_p(t)=
 \begin{cases}
  t^{2p-1},&1<p<3/2,\\
  t^2\log(100/t),&p=3/2,\\
  t^2,&3/2<p<2,
 \end{cases}
 \quad (0<t\le4),\qquad \psi_p(0)=0 .
\]
Let \(\mathcal T_p(\sigma)\) be the least transport cost from \(\sigma/n\) to a uniform probability measure on an orthogonal cross \(\{\pm e_1,\ldots,\pm e_n\}\), minimizing also over the orthonormal basis, with cost \(\psi_p(|u-v|)\). Then
\[
 c_{n,p}\,\mathcal T_p(\sigma)\ \le\ \Delta\ \le\ C_{n,p}\,\mathcal T_p(\sigma). \tag{1}
\]
In particular, writing \(b=d_{\rm BM}(K,B_p^n)-1\) for the multiplicative Banach–Mazur distance minus one, for small \(b\) one has the optimal lower modulus, up to multiplicative constants:
\[
 \Delta\ge c_{n,p}
 \begin{cases}
 b^{(2p-1)/p},&1<p<3/2,\\
 b^{4/3}\log(1/b),&p=3/2,\\
 b^{2/p},&3/2<p<2 .
 \end{cases} \tag{2}
\]
An explicit family with \(b\downarrow0\) attains each of these orders, including the middle logarithm. All estimates are uniform over the possible even Lewis measures and the ambient real \(L_p\) spaces, for the indicated fixed \(n,p\).

The original [AIM 2010 Problem 12, p. 2](https://aimath.org/WWN/mahlerduality/mahlerduality.pdf#page=2) asks the sharp comparison, answered by R192. [Lutwak–Yang–Zhang, Theorems 1–2](https://math.nyu.edu/~yangd/papers/lp_subspaces.pdf#page=5) and [Böröczky–Fodor–Hug, Theorem 1.4](https://www.renyi.hu/~carlos/reversestabsym.pdf#page=6) prove the two individual polar and primal volume inequalities, the latter with cubic stability in \(W_1\) around the closest cross measure. Their signs are opposite, so bounds on magnitudes of individual deviations do not give a lower bound for the product deficit. [Li–Sun 2026, Theorems 1–2](https://www.mdpi.com/2075-1680/15/2/98) address individual-volume bounds under approximate isotropy, not near-extremizers of the product. Sharp product stability for centered ordinary zonoids, namely \(p=1\) up to polarity, is already [Böröczky–Hug 2010, Corollary 1.2](https://www.renyi.hu/~carlos/zonoidstab.pdf#page=4), with a linear Banach–Mazur estimate. Here constants are not claimed uniform towards either endpoint \(p=1,2\). The extra log at \(p=3/2\) comes from genuinely different Poisson size scales, not the fixed-parameter stability calculation.

## 1. Isotropic measures: uniformly coercive pair defects

A spanning representing measure exists by pushing forward the \(p\)-th power of the length of the vector of basis functions to the sphere. For Lewis position, minimize \(\int |Au|^p\,d\sigma_0(u)\) over positive definite symmetric \(A\) of determinant one. The objective is at least \(\lambda_{\max}(A)^p\min_{e\in S^{n-1}}\int|e\cdot u|^p\,d\sigma_0(u)\), so a minimizer exists. Trace-zero symmetric left variations \(e^{tH}A\) are permitted by polar decomposition without changing their objective. Differentiating gives a scalar weighted covariance for the directional pushforward of \(|Au|^p d\sigma_0\); a scalar rescaling makes it \(I\). Symmetrize. In particular \(\sigma(S^{n-1})=n\).

Write \(\delta(\sigma)\) for the orthogonal-axis defect \(\min_{(e_i)}\int\min_i(1-(u\cdot e_i)^2)d\sigma(u)\). For \(\eta I\le M\le\eta^{-1}I\), define \(\phi(u)=M^{1/2}u/|M^{1/2}u|\) and
\[
 H_M=\iint \big(\phi(u)\cdot\phi(v)\big)^2\big(1-(\phi(u)\cdot\phi(v))^2\big)\,d\sigma(u)d\sigma(v).
\]
We claim \(H_M\ge c_{n,\eta}\delta(\sigma)\). Sample an ordered frame \((u_1,\ldots,u_n)\) with density \(\det[u_1,\ldots,u_n]^2/n!\) relative to \(\sigma^n\). Integrating out any \(n-k\) columns gives unnormalized \((n-k)!\|u_1\wedge\cdots\wedge u_k\|^2\), by orthogonal coordinates and the identity covariance determinant expansion. This proves normalization and gives one- and two-column marginals \(d\sigma/n\) and \(\|u\wedge v\|^2d\sigma(u)d\sigma(v)/(n(n-1))\). Since the projective map \(\phi\) distorts the sine of the unoriented angle by factors bounded above and below in terms of \(\eta\) (use the exterior square of \(M^{1/2}\)), the expectation of
\[
 \sum_{i\ne j}(\phi(u_i)\cdot\phi(u_j))^2+
 \int\sum_i (\phi(u)\cdot\phi(u_i))^2\big(1-(\phi(u)\cdot\phi(u_i))^2\big)\,d\sigma(u)
\]
is at most \(C_{n,\eta}H_M\). Choose a frame with this bound (a factor two is harmless). It suffices to treat small \(H_M\), as \(\delta\le n\). The Gram matrix of \(\phi(u_i)\) is then close to \(I\), so for any unit vector \(w\) the sum of \(x_i=(w\cdot\phi(u_i))^2\) is at least \(1/2\). Therefore \(\sum_i x_i(1-x_i)\ge(1-\max_i x_i)/2\). Integrating with \(w=\phi(u)\) and undoing the angular distortion shows
\[
 \delta'=\int\min_i(1-(u\cdot u_i)^2)\,d\sigma(u)\le C_{n,\eta}H_M .
\]

Assign each \(u\) to a nearest axis \(\mathbb R u_i\), breaking ties by least index, and write \(m_i\) for the cell masses. For \(D=\sum_i m_i u_i u_i^\top\), the rank-one projector identity gives
\[
 \|D-I\|_{\rm F}\le \int \sqrt{2(1-(u\cdot u_{i(u)})^2)}\,d\sigma(u)\le\sqrt{2n\delta'} .
\]
Thus the square matrix with columns \(\sqrt{m_i}u_i\) is invertible when \(\delta'\) is small. Its orthogonal polar factor has columns \(e_i\) with \(\sum_i\|\sqrt{m_i}u_i-e_i\|^2\le C_n\delta'\), by the eigenvalues of \(D\). The inequality \(|\sqrt{m_i}-1|\le\|\sqrt{m_i}u_i-e_i\|\) then shows \(\sum_i m_i\|u_i-e_i\|^2\le C_n\delta'\). Comparing to the closest signed \(u_i\) on each cell and then the corresponding signed \(e_i\) gives \(\delta\le C_n\delta'\). This proves the claim uniformly. In the case \(M=I\) the reverse upper bound \(H_I\le C_n\delta\) is also immediate: for two points assigned to the same orthogonal axis, bound the squared sine by the sum of squared distances to their signed anchors; for distinct axes bound the squared cosine that way.

## 2. Turning two independent directions into a product deficit

We use the stable matrices, color replacement, and volume conversion of R192 §§1–5, which we specify here. Put \(\alpha=p/2\), and form independent \(S,T\) from Poisson clouds with each intensity \(\alpha t^{-1-\alpha}dt\,d\sigma(u)/\Gamma(1-\alpha)\) by summing \(tuu^\top\). Both are positive definite almost surely. Put \(B=(S+T)^{-1/2}S(S+T)^{-1/2}\), \(g_r(X)=X(rI+(1-r)X)^{-1}\), and \(\pi_r=(1+r^\alpha)^{-1}\). The mixed discriminant \(D\) is polarized determinant, \(D(I,\ldots,I)=1\). R192 (3) bounds
\[
 \mathbb E D(g_{r_1}(B),\ldots,g_{r_k}(B),I^{[n-k]})\ge\prod_{\ell=1}^k\pi_{r_\ell}. \tag{3}
\]
In each step, the chosen anchor input \(g_r(B)\) can be replaced by \(\pi_r I\) in expectation, preserving the original law for the remaining inputs. We will retain the conditional excess in the final two slots.

Take the remaining two parameters \(r\in[1,2]\), \(s\in[3,4]\), and \(a=s/r\). At anchor \(r\), let \(A=S+rT\); the uncolored union consists of jumps \((t_i,u_i)\) with intensity multiplied by \(1+r^\alpha\), and \(v_i=\sqrt{t_i}A^{-1/2}u_i\), \(V_i=v_i v_i^\top\), \(\sum_i V_i=I\). Conditional on this union, let \(\eta_i\) be its independent color indicators with parameter \(\pi_r\) and \(X_i=\sum_{j\ne i}\eta_j V_j\). As in R192 (4)–(5), the conditional excess above replacement of the first slot by \(\pi_r I\) is
\[
 \pi_r(1-\pi_r)\sum_i \mathbb E_{\eta_{\ne i}}
 D(V_i,g_a(X_i+V_i)-g_a(X_i),I^{[n-2]}).
\]
All summands are nonnegative. Put \(L=aI+(1-a)X_i\), so \(I\le L\le4I\); by rank-one inversion the second argument is the projector \((L^{-1}v_i)(L^{-1}v_i)^\top\) times \(a/[1+(1-a)v_i^\top L^{-1}v_i]\), a number at least \(a\). Also
\[
 D(vv^\top,ww^\top,I^{[n-2]})=\frac{\|v\wedge w\|^2}{n(n-1)} .
\]
Writing \(L\) in blocks along \(\hat v_i=v_i/|v_i|\) and its perpendicular subspace, and denoting the perpendicular projection by \(P\), the inverse satisfies
\[
 P L^{-1}\hat v_i=-(\hat v_i^\top L^{-1}\hat v_i)
 (PLP|_{\hat v_i^\perp})^{-1}P L\hat v_i .
\]
All needed inverse eigenvalues are bounded below uniformly, \(PL\hat v_i=(1-a)PX_i\hat v_i\), and \(a-1\ge1/2\). Consequently the summand without the label expectation is at least \(c_n\|v_i\wedge X_i v_i\|^2\). For any other selected \(j\), condition on all labels except \(i,j\) and vary \(\eta_j\). The mean squared norm of an affine Bernoulli vector dominates its variance. The conditional two-slot excess therefore dominates
\[
 c_{n,p}(v_i\cdot v_j)^2\|v_i\wedge v_j\|^2 \tag{4}
\]
for any two distinct uncolored indices \(i,j\) picked independently of the labels. Here the increment is \(v_i\wedge V_jv_i\) and both Bernoulli variance factors are uniformly positive on the stated parameter ranges.

To exploit (4), require exactly two jumps with sizes in \([1,2]\) and take them for \(i,j\), exactly \(n\) jumps in \([3,4]\), and no jumps in \((2,3)\cup(4,\infty)\). Require that the squared determinant of the \(n\) background directions is at least \(n!/(2n^n)\) and that the small jumps have total size at most a fixed constant. All these conditions have uniformly positive joint probability. Indeed the size counts have fixed bounded positive Poisson means on their intervals; the expected squared determinant of the \(n\) independent background directions is \(n!/n^n\) (and it is at most one); and the small jump size sum has uniformly bounded expectation, independently of the other jumps. On this event the background matrix \(A_0=A-t_i u_i u_i^\top-t_j u_j u_j^\top\) and \(A\) are uniformly bounded and uniformly positive definite, by the determinant lower bound and trace upper bound. The two distinguished directions still have independent law \(\sigma/n\), even after conditioning on the background and sizes.

Set \(M=A_0^{-1}\), \(u=u_i,v=u_j\), \(t=t_i,z=t_j\). If \(a_0=u^\top Mu,b_0=v^\top Mv,c_0=u^\top Mv\), the rank-two inverse gives
\[
 u^\top A^{-1}v=\frac{c_0}{(1+t a_0)(1+z b_0)-tz c_0^2}.
\]
The denominator is positive and uniformly bounded above. Hence \((v_i\cdot v_j)^2\ge c c_0^2\), and \(\|v_i\wedge v_j\|^2\ge c\{1-(u\cdot v)^2\}\) by uniform bounds on \(A\). Together they dominate a fixed multiple of the integrand of \(H_M\), by the same angular distortion as in §1. Integrate first in \(u,v\) and use §1 uniformly in the conditional \(M\), then use the positive event probability. Thus the unconditional final two-slot excess is at least \(c_{n,p}\delta\).

For completeness, R192 (6) at the exponent \(1/2\) expresses \(\mathbb E\sqrt{\det S/\det T}\) as the integral of the \(k=n\) left side of (3) against \(\pi^{-n}\prod_{\ell=1}^n r_\ell^{-1/2}dr_\ell\) on \((0,\infty)^n\). On the box with the final two parameters in the stated intervals and the others in \([1,4]\), remove the other slots first using (3). The removed \(\pi\)-factors stay bounded below, so the gap over the product of \(\pi\)-factors is at least \(c_{n,p}\delta\) throughout the box. Off the box (3) is enough. By R192 (10) the integral is proportional to \(|K||K^\circ|\) for finite direction measures and is a lower bound after multiplying by the same constant for an arbitrary direction measure, by its §5 Poisson coupling and Fatou argument. The integral of the product of \(\pi\)-factors gives exactly \(|B_p^n||B_q^n|\) with this constant. This proves the auxiliary bound \(\Delta\ge c_{n,p}\delta(\sigma)\).

## 3. Large anchor parameters: small angles and the critical log

For two new integration variables, keep \(s\in[3,4]\) and take \(r\) large. At anchor \(r\) require two jumps in \([r,2r]\) and \(n\) background jumps in \([3r,4r]\), with no other jumps of size \(\ge r\). Use the same positive determinant cutoff on the background directions as in §2. These events are uniformly positive for \(r\ge1\): the relevant Poisson means are constant multiples of \((1+r^\alpha)r^{-\alpha}\in[1,2]\). Select the two distinguished jumps in decreasing size order as \(i,j\), which leaves their directions independent with law \(\sigma/n\). Require that the \(n\) background jumps have color zero, and distinguish the event \(\eta_j=1\). These have joint probability \((1-\pi_r)^n \pi_r\ge c_n\pi_r\). No event restricts \(\eta_i\); its exact variance factor remains in the conditional excess formula of §2.

Finally in \((0,r)\) require that the total size of color-one jumps is at most \(C\), and of color-zero jumps at most \(Cr\). This has probability at least a fixed positive number independent of \(r\), independently of the size windows, the labels there, and all their directions. In fact the two colored subclouds of the small jumps have the laws of \(S\)-jumps restricted to \((0,r)\) and an independent \(rT\)-cloud restricted to \((0,r)\), respectively. The total sizes of both original full-scale clouds are finite almost surely and their distributions depend on \(n,p\) alone. This is a joint restriction of the uncolored cloud and the other labels; the combined expectation in the excess formula permits precisely this use of independent thinning on a disjoint size interval.

On the specified event \(c r I\le A\le C r I\), \(|v_i|,|v_j|\) have fixed positive upper and lower bounds, and \(X_i=V_j+E\) with \(0\le E\le C r^{-1}I\). Put \(\theta=\|u_i\wedge u_j\|\). Write \(a=s/r\), \(w=v_j/|v_j|\), and let \(P\) project off \(w\). Then
\[
 L=L_0+(1-a)|v_j|^2 ww^\top,\qquad L_0=aI+(1-a)E,\qquad aI\le L_0\le C aI
\]
when \(a\le1/2\). If \(y=L^{-1}v_i=y_\parallel w+y_\perp\), write \(f=Pv_i\), \(b_0=w\cdot v_i\), \(d=P L_0w\), \(Q=P L_0P|_{w^\perp}\). The Schur complement of \(Q\) in \(L\) is at least \((1-a)|v_j|^2\), so
\[
 |y_\parallel|\le C(|b_0|+|d^\top Q^{-1}f|)\le C,\qquad
 y_\perp=Q^{-1}(f-d y_\parallel).
\]
Here \(|f|\asymp\theta\) by angular distortion of \(A^{-1/2}\), and \(|b_0|\ge c\) for small \(\theta\), allowing either sign. Choose \(L_*>0\) large and restrict to
\[
 0<\theta\le \theta_0,\qquad L_*/\theta\ \le r\le\theta^{-2} . \tag{5}
\]
Taking \(\theta_0\) small after choosing \(L_*\), we have \(c\theta^2\le a\le c_*\theta\) with \(c_*\) sufficiently small. Since \(|d|\le C a\), the displayed inverse yields \(|y_\perp|\asymp\theta/a\). In the component of the wedge with one \(w\)-factor, \(\|v_i\wedge y\|\) dominates \(\|b_0y_\perp-y_\parallel f\|\ge c\theta/a\). Also \(v_i^\top L^{-1}v_i\le C(1+\theta^2/a)\le C'\). The multiplier from rank-one inversion in §2 is therefore at least \(c a\). Thus the \(i\)-summand in the excess formula on this event dominates \(c\theta^2/a\ge c'\theta^2r\). The probability of the event, apart from the two distinguished directions, contributes \(\pi_r\) up to fixed constants. The conditional variance factor for \(\eta_i\) gives another \(\pi_r\) up to constants. In particular, without any restriction on the direction measure itself, the two-slot gap over \(\pi_r\pi_s\) is at least
\[
 c_{n,p}\,r\pi_r^2\iint \theta^2 1_{\{0<\theta\le\theta_0,\ L_*/\theta\le r\le\theta^{-2}\}}\,d\sigma(u)d\sigma(v),\qquad
 \theta=\|u\wedge v\|.
\]
Remove the remaining discriminator slots first, at parameters in \([1,4]\), as in §2. Integrate \(s\in[3,4]\) and over all large \(r\) in the beta integral with weight \(r^{-1/2}dr\), using nonnegativity elsewhere. Since \(\pi_r\asymp r^{-p/2}\), Tonelli now bounds the volume deficit below by a fixed multiple of
\[
 \iint_{\{0<\theta\le\theta_0\}}\theta^2
   \int_{L_*/\theta}^{\theta^{-2}}r^{1/2-p}\,dr\,d\sigma(u)d\sigma(v). \tag{6}
\]
For \(p<3/2\) the inner integral times \(\theta^2\) is comparable to \(\theta^{2p-1}\), and at \(p=3/2\) to \(\theta^2\log(1/\theta)\), decreasing \(\theta_0\) if necessary. This is why the critical scale gains a logarithm. For \(p>3/2\) we use only the stronger bounded-anchor conclusion of §2.

## 4. Lower bound in (1): reclustering to the true orthogonal cross

Work first with small \(\delta\) from §1, since for \(\delta\) bounded away from zero the cost \(\mathcal T_p\) is bounded and \(\Delta\ge c\delta\). Fix a minimizing frame for \(\delta\), assign each \(u\) to a nearest axis (least index in a tie), and orient it to \(\tilde u\cdot e_i\ge0\) on the \(i\)-cell. Let \(m_i\) be the cell masses. As in §1,
\[
 1=\int(u\cdot e_i)^2\,d\sigma(u)\le m_i+\delta,
 \qquad |m_i-1|\le(n-1)\delta,
 \qquad \int|\tilde u-e_{i(u)}|^2\,d\sigma(u)\le2\delta.
\]
The two-sided mass estimate uses \(\sum_i m_i=n\); outside cell \(i\), the \(i\)-th squared coordinate is bounded by the defect to the assigned axis. For two points of the same cell, both oriented vectors have \(i\)-th coordinate at least \(n^{-1/2}\); hence
\[
 \|u\wedge v\|=\tfrac12|\tilde u-\tilde v|\,|\tilde u+\tilde v|
 \asymp_n |\tilde u-\tilde v|.
\]
For \(p\le3/2\), pairs of small angle sine are controlled by (6) and comparability of \(\psi_p\) under bounded ratios. For the other pairs \(\psi_p(|\tilde u-\tilde v|)\le C|\tilde u-\tilde v|^2\), and the sum of these pair integrals is at most \(C\delta\) by the squared-error bound. For \(p>3/2\) the latter estimate applies on all pairs. Thus in every case
\[
 \sum_i\iint_{\text{cell }i\times\text{cell }i}\psi_p(|\tilde u-\tilde v|)\,d\sigma(u)d\sigma(v)\le C_{n,p}\Delta . \tag{7}
\]
Put \(\bar u_i=m_i^{-1}\int_{\text{cell }i}\tilde u\,d\sigma\). The function \(\psi_p\) is increasing and convex on \([0,4]\) (at the log case, \(\psi_p''(t)=2\log(100/t)-3>0\)), and has a uniform doubling estimate on the range. Jensen in the second coordinate of (7), with \(m_i\ge1/2\), bounds \(\sum_i \int_{\text{cell }i}\psi_p(|\tilde u-\bar u_i|)d\sigma\) by \(C_{n,p}\Delta\).

We must align the mean vectors to an orthogonal cross rather than merely an invertible linear image. Within cells the means cancel the first tensor variation:
\[
 I-\sum_i m_i\bar u_i\bar u_i^\top
 =\sum_i\int_{\text{cell }i}(\tilde u-\bar u_i)(\tilde u-\bar u_i)^\top\,d\sigma(u)
\]
is positive semidefinite and has trace at most \(2\delta\). The matrix of columns \(\sqrt{m_i}\bar u_i\) therefore differs by \(O_n(\delta)\) in norm from its orthogonal polar factor, with columns \(e'_i\); likewise \(|\bar u_i-e'_i|=O_n(\delta)\) because \(m_i=1+O_n(\delta)\). Moving to these signed axes incurs total cost at most \(C\Delta+C\psi_p(C'\delta)\le C''\Delta\), using doubling and \(\psi_p(t)=O(t)\) near zero. Evenness gives each of the two signs mass \(m_i/(2n)\); redistribute the mass discrepancy \(O_n(\delta)\) at bounded cost. This redistribution can reroute the corresponding fractions of the original masses directly, without any triangle-inequality assumption on the transport cost. This proves the claimed lower bound \(\Delta\ge c\mathcal T_p(\sigma)\).

## 5. Upper bound in (1) and the shape consequences

Choose an orthogonal cross realizing the least cost (compactness), or one within a factor two. Its nearest-axis assignment with signs incurs no more cost than any coupling to that cross, even though its target weights may differ. Call its axes \(e_i\), masses \(m_i\), and signed cell averages \(\bar u_i\) as above. Write \(d(u)=|\tilde u-e_i|\) on its cell. If the cost is small, then its squared error is small because \(t^2\le C\psi_p(t)\) on \([0,2]\), so \(m_i=1+O(\mathcal T_p)\), the averages are near \(e_i\), and they form a basis. For all bodies in Lewis position, \(|x|^p\le\|x\|_K^p\le n^{1-p/2}|x|^p\) by isotropy and Jensen. Thus \(\Delta\) is uniformly bounded, and it suffices to prove the upper estimate for small transport cost.

Make the invertible change \(x\mapsto Tx\) specified by \(m_i^{1/p}\bar u_i\cdot Tx=x_i\). Both \(\|T\|\) and \(\|T^{-1}\|\) are bounded uniformly for the small cost under consideration. The changed norm power \(F'(x)=\|Tx\|_K^p\) dominates \(F_0(x)=\sum_i|x_i|^p\) by Jensen, and the difference is exactly the integral of the scalar Taylor remainders
\[
 R(a,b)=|b+a|^p-|b|^p-p|b|^{p-2}b\,a,\qquad b=m_i^{-1/p}x_i,\quad a=(\tilde u-\bar u_i)\cdot Tx .
\]
The linear terms vanish in each cell. The primal volume of \(T^{-1}K\) is at most \(|B_p^n|\). For the polar, \(h=(F')^{1/p}\) is its support function, and \(0\le h-h_0\le C(F'-F_0)\) on the sphere, with \(h_0=F_0^{1/p}\). Concavity of the \(n\)-th root of volume and its Minkowski first variation at \(B_q^n\) imply that the relative polar volume excess is at most \(C_{n,p}\int(F'-F_0)dS_{B_q^n}\). Here the integrated excess is bounded by constants (the supports are uniformly bounded), which allows passing from \(n\)-th root to volume. Consequently the same upper bound applies to \(\Delta\).

The area measure satisfies, for \(0<t\le1\),
\[
 S_{B_q^n}(\{x\in S^{n-1}: |x_i|\le t\})\le C_{n,p}\, t^{p-1} . \tag{8}
\]
Indeed at a boundary point \(z\) of \(B_q^n\), the absolute \(i\)-th normal coordinate is comparable to \(|z_i|^{q-1}\). For small \(t\), the boundary strip \(|z_i|\le C t^{1/(q-1)}\) is covered by the finitely many graphs with \(|z_k|\ge c_{n,q}>0\), \(k\ne i\), and either sign of \(z_k\). These graphs have bounded slope over the remaining coordinates, including \(z_i\), so their area in the strip is \(O(t^{1/(q-1)})\). At larger \(t\) use the total area. This proves (8) since \(1/(q-1)=p-1\).

Write \(\rho=|\tilde u-\bar u_i|\). The nonnegative remainder \(R\) is bounded by \(C_p |a|^p\), by the Hölder continuity of the derivative of \(|b|^p\). If \(|b|\ge2|a|\), the ordinary second derivative gives the bound \(C_p |a|^2|b|^{p-2}\). In the present coordinates these estimates respectively give \(C\rho^p\) on \(|x_i|\le C'\rho\) and \(C\rho^2|x_i|^{p-2}\) off that band. Thus by (8) and summing dyadic bands,
\[
 \int R(a,b)\,dS_{B_q^n}(x)\le C_{n,p}\left(\rho^{2p-1}+\rho^2\sum_{j:2^j\rho\le C''}(2^j\rho)^{2p-3}\right)
 \le C_{n,p}\psi_p(\rho)
\]
for small positive \(\rho\); for other \(\rho\le2\) use the bounded total area, and the zero case has zero remainder. The dyadic sum is over \(j\ge0\). Integrate in \(u\). Doubling and Jensen applied to \(\psi_p\) give
\[
 \sum_i\int_{\text{cell }i}\psi_p(|\tilde u-\bar u_i|)\,d\sigma(u)
 \le C\sum_i\int_{\text{cell }i}\psi_p(|\tilde u-e_i|)\,d\sigma(u) \le C_n\mathcal T_p(\sigma).
\]
For the first inequality compare with \(e_i\), then use \(\psi_p(|\bar u_i-e_i|)\le m_i^{-1}\int_{\text{cell }i}\psi_p(d(u))\,d\sigma(u)\). This proves the upper inequality in (1).

The uniform bound \(R\le C|a|^p\) also gives, on the sphere, \(F'-F_0\le C\int d(u)^p\,d\sigma(u)\), using the analogous Jensen estimate for \(t^p\). It follows that \(b=d_{\rm BM}(K,B_p^n)-1\le C\int d(u)^p\,d\sigma(u)\). On the probability space \(\sigma/n\), Jensen for the increasing convex function \(z\mapsto\psi_p(z^{1/p})\) shows that the cost dominates \(c\,\psi_p((\int d(u)^p\,d\sigma(u)/n)^{1/p})\). Convexity at the critical log follows directly by two differentiations on \(0<z\le2^p\) using the stated constant 100. If the transport cost was not small, then the lower bound in (1) is bounded below by a positive constant, enough for small \(b\). This gives (2).

## 6. Matching examples, including the critical log

For \(0<\epsilon<1\) take the unit ball \(K_\epsilon\) of the real \(L_p\) subspace defined by the norm power
\[
 F_\epsilon(x)=\tfrac12(|x_1+\epsilon x_2|^p+|x_1-\epsilon x_2|^p)+\sum_{j=2}^n |x_j|^p.
\]
This family has \(\mathcal T_p(\sigma_\epsilon)\le C\psi_p(\epsilon)\) in Lewis position. Indeed transform the first two coordinates by a diagonal \(\operatorname{diag}(a,b_0)\), leaving all others alone. The weighted directional covariance in the plane is diagonal by symmetry, with entries \((a^2+\epsilon^2 b_0^2)^{(p-2)/2}a^2\) and \(b_0^p+(a^2+\epsilon^2 b_0^2)^{(p-2)/2}\epsilon^2b_0^2\). At \(\epsilon=0\) the equations setting these to one have solution \(a=b_0=1\) and derivative \(pI\). The implicit function theorem gives \(a,b_0=1+O(\epsilon^2)\). The resulting even isotropic measure is at angular distance \(O(\epsilon)\) to the original coordinate axes, and the nearest-axis masses differ from one by \(O(\epsilon^2)\); rerouting this much mass has cost \(O(\epsilon^2)\le C\psi_p(\epsilon)\). By (1), \(\Delta(K_\epsilon)\le C\psi_p(\epsilon)\).

Finally \(d_{\rm BM}(K_\epsilon,B_p^n)-1\asymp\epsilon^p\). The upper bound follows from the uniform scalar Taylor remainder and Jensen. Otherwise along some sequence there are invertible \(A_\epsilon\) with
\[
 \sum_i|(A_\epsilon x)_i|^p=F_\epsilon(x)+o(\epsilon^p)
\]
uniformly on the sphere, after absorbing a scalar in \(A_\epsilon\). These matrices converge along a subsequence to an \(\ell_p^n\) isometry, necessarily a signed permutation: it preserves the union of coordinate hyperplanes, exactly the non-\(C^2\) set of \(\sum |x_i|^p\), and each surviving matrix entry then has modulus one. Compose on the left to take \(A_\epsilon\to I\). The derivative in the matrix variable at \(I\) is
\[
 H\longmapsto p\sum_{i,j}H_{ij}|x_i|^{p-2}x_i x_j ,
\]
injective as a map to functions on points with no zero coordinates. Indeed extend continuously to the coordinate axes to identify the diagonals, then to coordinate planes and vary the ratio of coordinates to separate \(H_{ij},H_{ji}\), since \(p\ne2\). Some finite set of points with no zero coordinates already gives an injective derivative, and these evaluations bound \(\|A_\epsilon-I\|\) from above by a constant times their maximum difference from the evaluations at \(I\), for \(A_\epsilon\) near \(I\). At those points \(F_\epsilon-F_0=O(\epsilon^2)\), \(F_0(x)=\sum |x_i|^p\), so \(A_\epsilon-I=o(\epsilon^p)\). At \(x=e_2\) this contradicts \(F_\epsilon(e_2)=1+\epsilon^p\). This proves the lower distance bound and gives examples matching every modulus in (2).
