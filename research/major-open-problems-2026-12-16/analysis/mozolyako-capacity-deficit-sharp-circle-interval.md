# Sharp transfer of almost-full dyadic capacity to logarithmic capacity

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed. [Pavel Mozolyako, Six Topics in Analysis, §1, printed p. 16/PDF p. 17](https://www.mathnet.ru/ConfLogos/2557/Program_014s.pdf#page=17) asks how rapidly the continuous capacity deficit vanishes when the dyadic tree capacity tends to \(1/2\). For the standard Hardy/minimum-energy interpretation and the source’s **chordal circle geometry** (the text identifies the unit circle with \([0,1)\)), the optimal order is **linear**. For the distinct straight-interval model the optimal order is the **square root**. If the printed pointwise, support-constrained formula is instead imposed literally on both sides, there is no almost-full transfer at all; see §0.

Let \(E\) be a compact subset of the dyadic symbolic boundary, let \(\Lambda\) be its ordinary binary-coordinate map, and let \(\varepsilon=\tfrac12-\operatorname{Cap}_T(E)\). With reciprocal minimum energy for the logarithmic kernel \(\log(2/|z-w|)\), the sharp estimates are
\[
\begin{aligned}
0\le \operatorname{Cap}_{\mathbb T}(\mathbb T)-
  \operatorname{Cap}_{\mathbb T}(e^{2\pi i\Lambda(E)})&\le C\varepsilon,\\
0\le \operatorname{Cap}_{[0,1]}([0,1])-
  \operatorname{Cap}_{[0,1]}(\Lambda(E))&\le C\sqrt{\varepsilon}.
\end{aligned}
\tag{1}
\]
The full capacities are \(1/\log2\) and \(1/\log8\), respectively. The worst-case losses over tree deficits at most \(\varepsilon\) have matching lower orders for small \(\varepsilon\). Using classical exponential logarithmic capacity instead gives the same deficit orders, by a smooth change of normalization near the finite full energies. The standard circle Bessel capacity of order \(1/2\), with the Fourier energy specified below, has the same linear order as the chordal logarithmic model. [Benjamini–Peres, Theorem 4(i) and Lemma 9](https://www.numdam.org/article/AIHPB_1992__28_4_557_0.pdf), and [Arcozzi–Rochberg–Sawyer–Wick, Theorem 27](https://www.dm.unibo.it/~arcozzi/potential10_3.pdf#page=26) give the underlying comparison of capacities up to absolute factors, not centered deficits. [Arcozzi's 2019 question](https://mathoverflow.net/questions/333672/sets-having-large-capacity) asks related equivalences between differently defined continuous capacities. No exact sharp estimates (1) were located in a targeted search.

### 0. The pointwise formula printed in the source

The source identifies the tree Hardy capacity with an infimum over measures **supported on \(E\)** whose potentials exceed one **at every point of \(E\)**; the continuous displayed formula also uses both restrictions. These are not the standard reciprocal-minimum-energy capacities on arbitrary compact sets: the supported equilibrium potential constraint is interpreted quasi-everywhere, or one uses the Hardy test-function infimum on the tree. Requiring the pointwise supported formula literally changes the answer.

For an explicit example, take even integers \(s\to\infty\), put \(L=s^2/2-3\), and let \(A\) be the all-zero depth-\(L\) cylinder. Adjoin the single ray \(p\) with nondyadic coordinate \(y_s=(4/3)2^{-s}\), starting with \(s-1\) zeros and then a \(1\); take \(s\) large enough that \(L>s\). For \(E=A\cup\{p\}\), every positive finite-energy supported measure is carried by \(A\). The number of common vertices (root included) of \(p\) and any point of \(A\) is \(s\), so the pointwise constraint at \(p\) forces total mass at least \(1/s\). A probability on \(A\) has energy at least \(L+2\), with equality and constant potential \(L+2\) on \(A\) for the uniform subtree law. Scaling that law by \(1/s\) satisfies both pointwise constraints. Thus the printed pointwise tree capacity of \(E\) is exactly \((L+2)/s^2=1/2-1/s^2\), although its standard tree capacity is \(1/(L+2)\).

The image on the circle is the length-\(2^{-L}\) parameter arc starting at \(1\), together with its isolated point of parameter \(y_s\). Its standard continuous capacity tends to zero: a finite-energy law cannot charge the isolated point and the arc diameter tends to zero. In the pointwise **continuous** formula a finite-energy supported measure again lives on the arc, and the kernel from its arc to \(y_s\) is \(s\log2+O(1)\) uniformly. Its mass must be at least \(1/(s\log2+O(1))\), and its energy per squared unit mass at least \(L\log2-O(1)\), by the diameter of the arc. Conversely, normalized arclength on the arc has energy \(L\log2+O(1)\) by rescaling the logarithmic kernel, and its potential at every point of the arc is at least \(L\log2-O(1)\). Scaling it by \(1/(s\log2-C)\) for a fixed sufficiently large \(C\) satisfies both pointwise constraints. The pointwise continuous capacity therefore tends to \(1/(2\log2)\), not the full circle value \(1/\log2\) (the latter is attained by scaled uniform measure and is bounded below by integrating the constraint against uniform probability). This also directly disproves almost-full transfer for the two printed pointwise formulas read literally. The sharp deficit results (1) use the standard Hardy/equilibrium capacities throughout.

### 1. Tree excess and signed energy transfer

For a probability \(\rho\) on a set of rays, the tree energy is \(\sum_{I}\rho(I)^2\) over all symbolic cylinders, including the root. The capacity is the reciprocal of its minimum over supported probabilities, the standard equilibrium-energy form of the Hardy capacity (not the literal pointwise supported formula of §0). The uniform binary law \(m\) has energy \(2\); moreover \(\sum_{I\ {\rm level}\ j}\rho(I)m(I)=2^{-j}\) for every probability. For small \(\varepsilon\), choose a minimizing \(\nu\) on \(E\) (existence by weak compactness and lower semicontinuity). It has no atoms, since any atom charges infinitely many nested cylinders. In particular the binary-coordinate map is unambiguous for it and for \(m\), up to null endpoints; write the same measures in geometric coordinates. The tree deficit is equivalent to the excess
\[
\delta=\frac{1}{1/2-\varepsilon}-2
       =\sum_I(\nu(I)-|I|)^2\asymp\varepsilon .
\tag{2}
\]
The zero case forces \(\nu=m\), and the estimates for deficits bounded below by a fixed positive constant follow by boundedness of the full capacities.

For a finite signed atomless measure \(\kappa\) of total mass zero on \([0,1]\), set \(D(\kappa)=\sum_I\kappa(I)^2\). We use the assertion that its signed logarithmic energy is at most \(C D(\kappa)\) in both geometries, provided its positive and negative parts have finite dyadic energy. Indeed any positive measure with finite dyadic energy has finite logarithmic energy in either geometry: the product mass of pairs within normalized distance \(2^{-j}\) is at most \(3\sum_{|I|=2^{-j}}\rho(I)^2\), using identical or adjacent cells (cyclically on the circle) and \(2uv\le u^2+v^2\). A dyadic layer-cake sum gives finiteness. The diagonal and dyadic endpoints are null under this hypothesis.

For a smooth test \(f\), let \(h_I=|I|^{-1/2}(\mathbf 1_{I_-}-\mathbf 1_{I_+})\), the normalized Haar function, and \(d_I=\kappa(I_-)-\kappa(I_+)\). If \(S_j\) is the level-\(j\) sum of squared cylinder masses, then \(S_{j+1}=(S_j+\sum_{|I|=2^{-j}}d_I^2)/2\). Since \(S_0=0\), summation gives \(\sum_I d_I^2=D(\kappa)\). Uniform convergence of the dyadic step averages of \(f\) and Cauchy–Schwarz with the Haar expansion give
\[
\left|\int f\,d\kappa\right|^2\le D(\kappa)\sum_I\frac{|\langle f,h_I\rangle|^2}{|I|}.
\]
Jensen on the two children bounds each summand by \(\int_{I_-}\int_{I_+} |f(x)-f(y)|^2/|I|^2\,dx\,dy\). These sibling-pair sets are disjoint as \(I\) varies. Upon replacing the denominator by \(|x-y|^2\) on the line, or by squared circular distance on the circle, their sum is at most the squared \(\dot H^{1/2}\) seminorm on the corresponding ambient space. Thus
\[
\left|\int f\,d\kappa\right|\le C\sqrt{D(\kappa)}\, [f]_{\dot H^{1/2}}.
\tag{3}
\]

For precision, in the line case the signed energy is a positive constant times \(\int_{\mathbb R}|\widehat\kappa(\xi)|^2/|\xi|\,d\xi\). Use \(-\log|x-y|=\int_0^\infty(e^{-t|x-y|}-e^{-t})\,dt/t\), with the constant annihilated by zero mass. On \([0,1]^2\) the integrand before signed integration is nonnegative and its integral is dominated in total variation by the finite energy of \(|\kappa|\). Fourier transforming \(e^{-t|\cdot|}\) and then integrating \(t\) gives the claimed positive representation. Equivalently one may first truncate \(t\) to a compact subinterval of \((0,\infty)\) and then pass to the limit using dominated convergence in the original kernel and monotone convergence in Fourier space. On the circle it is \(\sum_{k\ge1}|\widehat\kappa(k)|^2/k\), by the Abel logarithm \(\log2-\log|1-r e^{2\pi i(x-y)}|\). For \(r\ge1/2\) this nonnegative kernel is bounded by the actual kernel plus \(\tfrac12\log2\), since \(|1-r e^{i\theta}|^2\ge r|1-e^{i\theta}|^2\); pass by domination in physical space and increasing nonnegative Fourier sums. In both settings, Plancherel identifies the seminorm in (3) with Fourier multiplier of order \(1/2\). Optimizing (3) over frequency-truncated test functions (trigonometric polynomials on the circle, smooth Fourier data on compact annuli on the line) proves the signed-energy bound.

### 2. Circle: linear order and its sharpness

On the circle \(m\) is the uniform probability and its logarithmic potential is the constant \(\log2\) (the Abel formula and integration give this directly). The excess energy of \(\nu\) over \(\log2\) is therefore the signed energy of \(\nu-m\), at most \(C\delta\) by (2)–(3). Since \(\nu\) is supported on the image, this bounds its minimal energy excess; taking reciprocals gives the first bound of (1). Similarly, for the standard circle Bessel model take the reciprocal minimum of the energy with Fourier coefficients \((1+4\pi^2k^2)^{-1/2}\), \(k\in\mathbb Z\), on probabilities. Its full equilibrium is \(m\) with energy \(1\), and the excess is termwise comparable to chordal logarithmic excess on the nonzero frequencies. The minima and near-full deficits are thus comparable; this is a statement for this specific potential model, not every equivalent capacity.

To see sharpness, delete the leftmost depth-\(M\) tree cylinder, of length \(u=2^{-M}\). Any supported probability has \(\delta\ge u^2\) from that cylinder. The test probability with Lebesgue density \(0\) on \([0,u)\), \(2\) on \([u,2u)\), and \(1\) elsewhere has tree excess \(4u^2\): only the two sibling subtrees differ, and each contributes \(2u^2\). The circular image is the closed complementary arc. Let \(f_u(t)=\psi(t/u)\), extended smoothly by zero on the circle, for a nonnegative nonzero smooth \(\psi\) supported in \((1/4,3/4)\). It vanishes on the image, has \(m\)-integral \(c_\psi u\), and has \(\dot H^{1/2}\) seminorm bounded independently of \(u\): its Fourier coefficients are \(u\widehat\psi(ku)\), so split the weighted square sum at \(|k|=1/u\) and use the rapid decay beyond it. By Fourier Cauchy–Schwarz, any supported probability has signed energy of its difference from \(m\) at least \(c u^2\) (infinite energy is harmless). Therefore the capacity loss is at least a constant times \(u^2\), by taking reciprocals of the lower energy bound. Dyadic \(u\)'s with \(u\) comparable to \(\sqrt\varepsilon\) and \(u^2\le\varepsilon\) give the matching worst-case bound, since the tree deficit is \(\delta/[2(2+\delta)]\le u^2\).

### 3. Straight interval: tilt on shells for the square-root bound

On the real interval the equilibrium probability is \(\sigma(dx)=dx/(\pi\sqrt{x(1-x)})\), with constant potential \(\log8\) for the chosen kernel. It is not \(m\). Choose a dyadic length \(h\in[2\sqrt\delta,4\sqrt\delta)\). Partition \([0,1]\) into the two endpoint cells of length \(h\) and the dyadic left shells \([2^{-j},2^{-j+1})\), \(2\le j\le\log_2(1/h)\), together with their reflected right shells, assigning endpoints by the usual cylinder convention. For each cell \(I\) put \(v_I=\nu(I)\) and \(\delta(I)=\sum_{J\subseteq I}(\nu(J)-|J|)^2\), summing over all dyadic descendants including \(I\). Then \(v_I\ge|I|/2\), since \(|v_I-|I||\le\sqrt\delta\). Let \(\nu_I\) and \(m_I\) be normalized restrictions. Their conditional dyadic excess \(\delta_I=D(\nu_I-m_I)\), on the rescaled unit interval, satisfies
\[
\delta(I)=2(v_I-|I|)^2+v_I^2\delta_I,\qquad
\sum_{\text{partition cells}}\delta(I)\le\delta .
\tag{4}
\]
The cross term vanishes separately at each relative level since the normalized conditional masses both sum to one. No minimization inside individual cells is needed here.

On a nonendpoint shell, the density \(w_I=d\sigma_I/dm_I\), after rescaling to length one, is uniformly Lipschitz and bounded above and below by absolute positive constants. This follows directly from the arcsine density because the shell's length is its distance from the nearer end. Tilt \(\nu_I\) by this density and normalize, obtaining \(\eta_I=w_I\nu_I/\nu_I(w_I)\). Then
\[
D(\eta_I-\sigma_I)\le C\delta_I.
\tag{5}
\]
Here is the needed multiplier detail. For a uniformly bounded Lipschitz \(w\) on the rescaled interval, sample it at dyadic midpoints and expand \((w\kappa)(J)=w_J\kappa(J)+\sum_{K\subsetneq J}(w_K-w_{\mathrm{parent}(K)})\kappa(K)\) for every cylinder \(J\). The expansion follows by uniform approximation. From level \(k>j\) to level \(j\) the grouped error has \(\ell^2\) norm at most \(C2^{-k}2^{(k-j)/2}\|\kappa\|_{\ell^2(k)}\). Summing in \(\ell^2\) uses the summable convolution weights \(2^{-(k-j)/2}\). This proves \(D(w\kappa)\le C D(\kappa)\), allowing a nonzero mass at the root. For \(\kappa=\nu_I-m_I\), \(|\nu_I(w_I)-1|\le C\sqrt{\delta_I}\) by the root term, and \(D(\sigma_I)\le C\) since its density is bounded on the rescaled shell. Subtract the normalization term \((\nu_I(w_I)-1)\sigma_I\) and divide by \(\nu_I(w_I)\ge c>0\), proving (5).

On an endpoint cell take instead \(\eta_I=\nu_I\). There \(D(\eta_I-\sigma_I)\le C\), since \(\delta_I\le4\delta/h^2\le1\) by (4), and the normalized arcsine mass of any rescaled interval of length \(t\) is at most \(C\sqrt t\), giving summable dyadic layer energies. Now put the correct arcsine weight back: \(\eta=\sum_I\sigma(I)\eta_I\). This is a probability supported on \(\Lambda(E)\); its difference from \(\sigma\) has zero mass in each partition cell. Thus signed dyadic energies add over those cells without any ancestor terms. On a nonendpoint shell, \(\sigma(I)^2\le C|I|\); on an endpoint cell, \(\sigma(I)^2\le Ch\). Consequently
\[
D(\eta-\sigma)\le Ch+C\sum_{\rm shells}|I|\delta_I
\le C(h+\delta/h)\le C'\sqrt{\delta}.
\]
The positive measures \(\eta,\sigma\) have finite dyadic energy (for \(\eta\), use the signed difference bound and the arcsine energy). By §1 their signed logarithmic difference has energy at most \(C\sqrt\delta\). The equilibrium potential of \(\sigma\) is constant on \([0,1]\), so this is exactly the logarithmic energy excess of \(\eta\) over \(\log8\). Taking reciprocals proves the second inequality in (1). For the same deleted leftmost cylinder as in §2, the real image is \([u,1]\), of energy \(\log(8/(1-u))\) by dilation. Its capacity loss is comparable to \(u\) while the tree loss is comparable to \(u^2\); this proves sharpness also for this distinct interval model.
