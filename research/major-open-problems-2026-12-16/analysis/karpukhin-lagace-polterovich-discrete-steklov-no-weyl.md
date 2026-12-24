# A rectifiable Jordan domain with compact Steklov resolvent but arbitrarily slow eigenvalue growth

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

**Theorem.** For any nondecreasing \(G(j)\to\infty\), there is a bounded simply connected planar Jordan domain \(\Omega\) with rectifiable boundary, real analytic except at one point, whose usual variational Steklov operator has compact resolvent, but whose positive eigenvalues satisfy \(\sigma_j(\Omega)\le G(j)\) for all sufficiently large \(j\). The construction can also ensure \(\sigma_j/j\to0\); in particular \(N_\Omega(\lambda)/\lambda\to\infty\), not \(|\partial\Omega|/\pi\). The perimeter can be normalized to \(2\pi\), and the boundary conformal density lies in every \(L(\log L)^p\), \(0\le p<1\), but not in \(L\log L\).

This answers [Karpukhin–Lagacé–Polterovich, Remark 4.3](https://discovery.ucl.ac.uk/id/eprint/10175885/2/Karpukhin_00205-023-01912-6.pdf#page=14) for an actual planar domain, not merely an arbitrary boundary weight. Their [Theorem 1.9](https://link.springer.com/article/10.1007/s00205-023-01912-6) proves Weyl asymptotics under the stronger \(L\log L\) conformal condition, and their Proposition 4.2 treats slow and fast geometric cusps, the latter having nondiscrete spectrum. The example here has infinitely many scale-separated concentrations accumulating at one point; it is not a single cusp from that family.

## 1. A conformal map with distributed logarithmic spikes

Let \(t_j=2^{-j}\), \(\zeta_j=e^{it_j}\), and \(r_j=t_j/8\). The arclength-angle intervals \(J_j=(t_j-r_j,t_j+r_j)\) are disjoint. Fix an arbitrary nonincreasing sequence \(0<\tau_j\le1\) tending to zero, with \(\sum_j\tau_j=\infty\); its rate will be chosen at the end. Choose large \(L_j\) and define
\[
 \epsilon_j=r_j e^{-L_j},\qquad \rho_j=1-\epsilon_j,\qquad a_j=\tau_j/L_j^2,
 \qquad b_j=\sqrt{r_j\epsilon_j}.
\]
We can and do require \(L_j\ge 4+\log(1/r_j)+2^j\),
\[
 \frac{a_j L_j}{r_j}\le 2^{-j},\qquad
 \log\!\left(\frac{c\,a_j}{b_j}\right)\ge \frac{L_j}{4}, \tag{1}
\]
with an arbitrarily small fixed absolute \(c>0\) to be set below. These are possible for every \(j\) because \(b_j=r_j e^{-L_j/2}\), \(a_j=\tau_j/L_j^2\), and \(a_j L_j/r_j\to0\) as \(L_j\to\infty\).

Set \(F(0)=0\) and
\[
 F'(z)=1+\sum_{j\ge1}a_j H_j(z),\qquad
 H_j(z)=\frac{1+\rho_j\bar\zeta_j z}{1-\rho_j\bar\zeta_j z}. \tag{2}
\]
The series is normally convergent in the disk and \(\Re F'(z)\ge1\). Thus for \(z,w\in\mathbb D\), integration over their straight segment gives
\(\Re[(F(z)-F(w))/(z-w)]\ge1\) when \(z\ne w\); in particular \(|F(z)-F(w)|\ge |z-w|\). A primitive of \(H_j\) vanishing at zero is
\(-2(\rho_j\bar\zeta_j)^{-1}\log(1-\rho_j\bar\zeta_j z)-z\), with supremum at most \(C(1+\log(1/\epsilon_j))\) on the closed disk. By (1), \(\sum_j a_j(1+\log(1/\epsilon_j))\le C\sum_j a_jL_j<\infty\). The primitive series therefore converges uniformly on the closed disk, and the lower Lipschitz inequality extends there. Hence \(\Omega=F(\mathbb D)\) is a bounded Jordan domain. Each term extends analytically around every boundary point except for its pole outside the disk; the poles of the series accumulate only at \(1\), and the derivatives converge normally in a neighborhood of each boundary point other than \(1\) after excluding the finitely many nearby poles. Thus \(F\), with nonzero derivative there by \(\Re F'\ge1\), and its boundary are real analytic except possibly at \(F(1)\).

For \(|z|\le1\),
\[
 |H_j(z)|\le C(\epsilon_j+|z-\zeta_j|)^{-1}. \tag{3}
\]
Indeed with \(w=1-\bar\zeta_j z\) we have \(\Re w\ge0\), so \(|\epsilon_j+\rho_j w|\ge(\epsilon_j+\rho_j|w|)/\sqrt2\), while the numerator is at most two. In angular coordinates the analogous bound is uniform on all concentric circles: \(|1-\rho_j R e^{iu}|\gtrsim\epsilon_j+\operatorname{dist}(u,2\pi\mathbb Z)\) for \(0\le R\le1\) by the elementary chord estimate (with \(\rho_jR<1/2\) harmless). Thus \(\sup_{R<1}\|H_j(Re^{it})\|_1\le C(1+\log(1/\epsilon_j))\), and \(F'\in H^1\) with its boundary values given by the \(L^1\) sum. The rectifiable Riemann-map arclength theorem, or termwise \(L^1\) differentiation of the uniformly convergent boundary primitive series, gives \(ds=\beta(t)\,dt\) for \(\beta(t)=|F'(e^{it})|\). In particular \(\beta\ge1\) a.e., and \(2\pi\le|\partial\Omega|\le 2\pi+C\sum a_jL_j\) is bounded by a universal constant. For direct differentiation, the absolutely continuous primitive terms have summable \(L^1\) derivative norms; arclength for the resulting absolutely continuous injective parametrization is its derivative norm.

In the complement of \(J_k\) the \(k\)-th term has magnitude at most \(C a_k/r_k\), a summable family by (1). Thus, with absolute constants,
\[
 \beta(t)\le C+C\sum_j\frac{a_j\mathbf1_{J_j}(t)}{\epsilon_j+|t-t_j|}. \tag{4}
\]
On the other hand for \(\epsilon_j\le u\le b_j\), \(|H_j(e^{i(t_j+u)})|\ge c_1/u\), since the numerator has real part bounded below on this small interval and the denominator is \(\le\epsilon_j+u\). All other terms and the initial \(1\) contribute a uniformly bounded absolute error. Taking \(c\) in (1) sufficiently small, the \(j\)-th term dominates that error throughout the interval. It follows that
\[
 \beta(t_j+u)\ge c'\,a_j/u\quad(\epsilon_j\le u\le b_j),\qquad
 \int_{\epsilon_j}^{b_j}\beta(t_j+u)\,du\ge c_2 a_j L_j. \tag{5}
\]
Here all constants are independent of the \(\tau_j,L_j\). Condition (1) can use \(c\le c'\), ensuring also \(\log\beta\ge L_j/4\) on these intervals.

## 2. Weighted trace compactness despite the spikes

For an interval \(J=(t_0-r,t_0+r)\), define
\[
 E_J(v)=\iint_{J\times J}\frac{|v(t)-v(s)|^2}{|t-s|^2}\,dt\,ds .
\]
If \(0<\epsilon<r/2\) and \(L=\log(r/\epsilon)\), then
\[
 \int_J\frac{|v(t)|^2}{\epsilon+|t-t_0|}\,dt
 \ \le\ C\left[(1+L)^2 E_J(v)
             +\frac{1+L}{r}\int_J|v|^2\right]. \tag{6}
\]
To prove it, translate \(t_0=0\) and use the positive dyadic rings \(A_k=(2^{-k-1}r,2^{-k}r)\), \(k\ge0\), and similarly the negative rings. Write \(m_k\) for the mean on \(A_k\) and \(E_{U,V}\) for the same two-variable integrand on \(U\times V\). By Jensen and the size and distance ratios of adjacent rings,
\[
 \fint_{A_k}|v-m_k|^2\le C E_{A_k,A_k}(v),\quad
 |m_{k+1}-m_k|^2\le C E_{A_k,A_{k+1}}(v).
\]
These cross-ring rectangles are disjoint in \(J^2\). Cauchy–Schwarz telescoping yields \(|m_k|^2\le 2|m_0|^2+C k E_J(v)\), with \(|m_0|^2\le(2/r)\int_J|v|^2\). The mass multiplier from each ring before its average is bounded by \(C\min(1,2^{-k}r/\epsilon)\). The sum of these multipliers is \(O(1+L)\), and their \(k\)-weighted sum \(O((1+L)^2)\), proving (6) including the entire innermost region.

The intervals \(J_j\) in (4) are disjoint, and \(\sum_{j>m}E_{J_j}(v)\) is bounded by the standard circle homogeneous \(H^{1/2}\) squared seminorm up to an absolute factor. Multiplying (6) by \(a_j\), using \(a_jL_j^2=\tau_j\) and (1), yields
\[
 \sum_{j>m}a_j\int_{J_j}\frac{|v(t)|^2}{\epsilon_j+|t-t_j|}\,dt
 \le C\left(\sup_{j>m}\tau_j\,[v]_{\dot H^{1/2}}^2
                     +2^{-m}\|v\|_2^2\right). \tag{7}
\]
A finite truncation of the upper weight in (4) is bounded, and the usual circle embedding \(H^{1/2}\hookrightarrow L^2\) is compact. Inequality (7) shows that a weakly null \(H^{1/2}\) sequence tends to zero in \(L^2(\beta\,dt)\), by first taking a finite truncation and then controlling the tail uniformly. In particular this trace embedding is bounded and compact.

The claim about the Orlicz scale also follows directly. For \(0\le p<1\), the disjoint term in (4) integrates against its \(p\)-th logarithmic power to at most \(C_p a_j(1+\log(1/\epsilon_j))^{p+1}\le C_p\tau_j L_j^{p-1}\). This follows by \(u=|t-t_j|\), using \(a_j\le1\), and integrating \((\epsilon_j+u)^{-1}(1+\log_+(1/(\epsilon_j+u)))^p\). The sum converges since \(L_j\ge 2^j\). Conversely (5) and \(\log\beta\ge L_j/4\) give an \(L\log L\) contribution at least \(c_3 a_jL_j^2=c_3\tau_j\) from each disjoint indicated interval. Hence \(\beta\notin L\log L\).

## 3. These are the ordinary Sobolev Steklov eigenvalues of \(\Omega\)

We verify isospectral transport without invoking an external \(L\log L\) boundary assumption. In fact \(|F'|^2\) belongs to \(L\log L\) in the **interior**. Let \(\Phi(x)=x^2\log(e+x)\) and \(\Lambda_j=1+\log(1/\epsilon_j)\). Inequality (3) and polar integration about \(\zeta_j\) show
\[
 \int_{\mathbb D}\Phi(|H_j|/\Lambda_j)\,dA
 \le \frac{C}{\Lambda_j^2}\int_0^2
 \frac{1+\log_+(1/(\epsilon_j+r))}{\epsilon_j+r}\,dr\le C.
\]
Thus the Luxemburg norm of \(H_j\) for this convex Young function is \(\le C'\Lambda_j\); summability of \(\sum a_j\Lambda_j\) in (2) gives the interior claim. Since \(|F'|\ge1\), pullback from \(H^1(\Omega)\) to \(H^1(\mathbb D)\) preserves the Dirichlet energy and bounds the unweighted interior \(L^2\) norm. Conversely \(v\mapsto v\circ F^{-1}\) preserves energy and has interior squared \(L^2(\Omega)\) norm \(\int_{\mathbb D}|v|^2|F'|^2\,dA\), bounded by \(C\|v\|_{H^1(\mathbb D)}^2\) by the two-dimensional Moser–Trudinger embedding and Orlicz Hölder. The chain rule and change of variables can be applied locally in the interiors first, since \(F\) is a conformal diffeomorphism. Consequently the two ordinary \(H^1\) spaces are isomorphic. Smooth closed-disk data pulled to \(\Omega\) furnish a dense core continuous on its closure. On this core the trace is literally transported by the boundary homeomorphism and the boundary mass is \(\int\beta |v|^2\,dt\). By (7) and the usual disk trace to \(H^{1/2}\), it extends to a compact map \(H^1(\Omega)\to L^2(\partial\Omega,ds)\), with dense range (circle smooth functions are dense for this finite measure).

It follows that the usual weak Steklov problem for energy and arclength mass on \(H^1(\Omega)\) is exactly the disk problem with weight \(\beta\), and has discrete spectrum. For example, take harmonic extensions and mod out by constants with the weighted-mean-zero representative. The resulting inverse operator on weighted-mean-zero boundary space is \(RR^*\), where \(R\) is the compact energy-to-trace map with dense range; its eigenvalues are the reciprocals of the positive Steklov eigenvalues. This also identifies the operator with the self-adjoint Dirichlet-to-Neumann operator of the variational problem, and proves compact resolvent. The same argument gives the completion in the norm of energy plus squared boundary mass, since \(\beta\ge1\) and the disk trace Poincaré inequality bound its unweighted \(H^1\) norm, and (7) bounds the weighted trace in the reverse direction.

## 4. Logarithmic test functions and arbitrary slow growth

On the disk take a function \(V_j\) of the Euclidean distance to \(\zeta_j\) which is \(1\) up to radius \(b_j\), falls linearly in the logarithm of radius to zero at \(r_j/2\), and is zero beyond. These cutoffs are in \(H^1(\mathbb D)\), with disjoint bulk supports (the dyadic angular centers are separated by more than the sums of these radii), hence disjoint boundary supports as well. Integration in full radial annuli about \(\zeta_j\) bounds each Dirichlet energy by \(2\pi/\log(r_j/(2b_j))\le C/L_j\). Along the boundary the positive angular interval \(\epsilon_j\le t-t_j\le b_j\) lies within Euclidean distance \(b_j\) of \(\zeta_j\), so (5) bounds its weighted squared norm below by \(c_2 a_j L_j\). Each Rayleigh quotient is therefore at most \(C/\tau_j\). All linear combinations have Rayleigh quotient at most the largest of their constituents' bounds, by the disjoint bulk energies and boundary masses.

The first \(j+1\) cutoffs thus show \(\sigma_j(\Omega)\le C/\tau_{j+1}\), counting the zero eigenvalue at index zero. For the prescribed \(G\), choose
\[
\tau_j^{-1}=\max\{1,\min(\sqrt{G(\max(1,j-1))},\,\sqrt{j})\}
\]
for all large \(j\), extending monotonically over finitely many initial indices. Then \(\tau_j\downarrow0\), \(\sum\tau_j=\infty\), \(\sigma_j\le G(j)\) eventually, and \(\sigma_j=O(\sqrt{j})\), so \(\sigma_j/j\to0\). The implied constant is universal; hence normalizing the bounded perimeter to \(2\pi\) still gives the same eventual upper bound and failure of Weyl's law. Equivalently \(N_\Omega(\lambda)/\lambda\to\infty\) by monotone inversion. The remaining boundary point really cannot be Lipschitz, since otherwise the entire boundary would be Lipschitz and [Karpukhin–Lagacé–Polterovich, Theorem 1.1](https://link.springer.com/article/10.1007/s00205-023-01912-6) would give Weyl's law.
