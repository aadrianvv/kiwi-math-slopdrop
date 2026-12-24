# Many-sided Poisson line cells with a diffuse part and angular atoms

This companion to *Sharp sidedness and limit shape for anisotropic Poisson line cells* allows finitely many directions carrying a positive proportion of the intensity, in addition to the strictly positive diffuse component. Every such unoriented direction contributes **both** of its oriented sides with probability tending to one in the many-sided cell, and increases the power of \(n\) in the sidedness equivalent by two. This is not the purely atomic regime in [Bonnet–Calka–Reitzner, Thm. 1.6](https://arxiv.org/pdf/1608.07979#page=5) or [Hug–Schneider, Chs. 12–13](https://doi.org/10.1007/978-3-031-54104-9_13), where the number of sides is bounded and large hitting content can have a nondeterministic limiting shape. Here the diffuse part and the number of atomic directions are both fixed. The theorem extends the planar instance of the BCR sidedness open problem ([p. 205](https://arxiv.org/pdf/1608.07979#page=3)); targeted prior searches for the mixed regime gave the order bounds and purely atomic results, not the equivalent or the atomic-side saturation below.

## Statement

Let \(\nu(d\theta)=a(\theta)d\theta+\sum_{j=1}^m A_j\delta_{\theta_j}(d\theta)\) on the unoriented normal circle \([0,\pi)\), where \(a>0\) is \(\pi\)-periodic \(C^1\), \(A_j>0\), and the \(\theta_j\) are distinct modulo \(\pi\). The intensity in signed-offset coordinates is \(\nu(d\theta)\,dh\). Let \(\widetilde\nu\) be its \(\pi\)-periodic extension to \([0,2\pi)\), and \(\mathcal A\) the set of the \(R=2m\) **directed** atomic normals (two opposite copies of each \(\theta_j\)). The weight at \(\vartheta\in\mathcal A\) is denoted \(A_\vartheta\). Use
\[
 \begin{split}
 b(\theta)&=\tfrac14\int|\sin(\theta-\varphi)|\,\widetilde\nu(d\varphi),
 &q(\theta)&=\sqrt{a(\theta)/b(\theta)},&
 T&=\int_0^{2\pi}q(\theta)\,d\theta,\\
 w(\theta)&=v(\theta)/b(\theta),
 &M&=\int_0^{2\pi}q\,ww^\top/T,&
 \rho_\vartheta&=\frac{A_\vartheta}{b(\vartheta)q(\vartheta)}.
 \end{split}
\]
Here \(v(\theta)=(-\sin\theta,\cos\theta)\). Define \(K_*\) by its surface area measure \(q/(Tb)\,d\theta\), centered by the Steiner point, and the intensity constant
\[
 \xi=\tfrac12\iint_{[0,\pi)^2}|\sin(\theta-\varphi)|\,\nu(d\theta)\nu(d\varphi),\qquad
 C_*=\frac{2}{3\pi\xi\sqrt{\det M}}.
\]
The hitting functional \(\mathcal H\) integrates support against \(\widetilde\nu\), and \(\mathcal H(K_*)=1\). Let \(F(Z)\subseteq\mathcal A\) be the set of atomic **outward** normals of the typical cell \(Z\), with \(Z_0\) the zero cell. For every fixed \(F\subseteq\mathcal A\) with \(r=|F|\), we have
\[
 P(N(Z)=n,F(Z)=F)\sim
 C_*\frac{T^{2n}}{n(2n)!}
       \left(\frac nT\right)^r\prod_{\vartheta\in F}\rho_\vartheta. \tag{1}
\]
The zero-cell probabilities are obtained by multiplying by \((1+o(1))\xi |K_*|n^2\). Consequently \(F=\mathcal A\) dominates; the logarithmic coefficient in the typical sidedness law is \(2m-\frac32\) instead of \(-\frac32\). For either cell and each fixed \(F\), its normalized shape given \(N=n,F\) converges in probability to \(K_*\).

In addition, if \(\ell_\vartheta\) is the length of the side with normal \(\vartheta\in F\), then the vector
\[
   \left(\frac{n\,b(\vartheta)\ell_\vartheta}{\mathcal H(Z)}\right)_{\vartheta\in F}
\]
converges, conditionally on \(N=n,F\), to independent rate-one exponentials. The same is true for the zero cell. Thus the atomic sides present in almost every many-sided cell are microscopic in the normalized shape, with a nontrivial length law.

## 1. Exact disintegration with pinned normals

The basic offset–length change of variables is the same as in the diffuse companion, (2)–(3): for successive cyclic normal gaps \(\alpha_i<\pi\) and positive closing lengths, its determinant on translations and the two-coordinate closing constraint is \(\prod_i\sin\alpha_i\). Different **oriented** normals are required, since a convex polygon has at most one side of each outward normal. Two opposite normals may originate from distinct parallel lines, both allowed by the Mecke integral. Actual repeated lines have zero offset-diagonal measure even at angular atoms. Triple intersections have probability zero, and a generic reference vertical direction avoiding the finitely many atoms gives the same one-highest-vertex counting argument for \(\xi\). The full empty-polygon rate is
\[
 \mathcal H(P)=\int h_P\,d\widetilde\nu=\sum_i b(\theta_i)\ell_i
\]
because \(b+b''=\widetilde\nu\) distributionally and \(h_P+h_P''=\sum\ell_i\delta_{\theta_i}\). Integration by parts here follows, for example, by circular convolution with a symmetric approximate identity and convergence of the continuous support functions against finite measures.

Set \(U(\theta)=\int_0^\theta q(\varphi)d\varphi\), modulo \(T\), and put \(e_i=b_i\ell_i\), \(\beta_i=U(\theta_{i+1})-U(\theta_i)\) along each positive circular gap. As in the diffuse case the remaining length integral is \(f_{\theta,n}(0)\), the density at zero of \(\sum_i E_i w(\theta_i)\) with independent rate-one exponentials. The angle integral has weight
\[
 R_n=\mathbf1_{\max\alpha_i<\pi}\prod_i q(\theta_i)\sin\alpha_i/\beta_i
\]
times \(\prod_i\beta_i\) integrated over the diffuse \(U\)-coordinates, and a factor \(\rho_\vartheta\) for each pinned direction. Indeed a diffuse angle contributes \(a\,d\theta/b=q\,dU\) before its sine factor, whereas a pin contributes \(A_\vartheta/b=q(\vartheta)\rho_\vartheta\). For \(F=\varnothing\) the circular ordering gives the previous total angle normalization \(D_{n,\varnothing}=T^{2n}/[n(2n-1)!]\) and the unpinned Dirichlet reference law. For \(r\ge1\), choose a particular pinned angle as first; the \(1/n!\) from Mecke is exhausted by sorting, with no **additional** \(1/n\) since the start is specified by that pin.

For \(r\ge1\), write \(L_1,\ldots,L_r>0\) for the intervening lengths in \(U\) between successive pins, so \(\sum_jL_j=T\). If the \(j\)-th interval has \(k_j\ge1\) gaps, their product integrates to \(L_j^{2k_j-1}/(2k_j-1)!\). The total angle normalization is therefore
\[
 \begin{split}
 D_{n,F}
 &=\sum_{\sum_j k_j=n}\prod_{j=1}^r\frac{L_j^{2k_j-1}}{(2k_j-1)!}
   =[z^{2n-r}]\prod_{j=1}^r\sinh(L_jz)\\
 &\sim 2^{1-r}\frac{T^{2n-r}}{(2n-r)!}.
 \end{split} \tag{2}
\]
The \(\pm T\) exponentials in the product contribute equally because \(2n-r\equiv r\bmod2\); every other signed sum of the \(L_j\) has modulus \(<T\). Conditional on \((k_j)\) with weights as in (2), draw independent Dirichlet(2) gaps within each pinned interval. Denote this probability law by \(E_F\). Including the unpinned convention, the exact identity is
\[
 P(N(Z)=n,F(Z)=F)
    =\xi^{-1}\Big(\prod_{\vartheta\in F}\rho_\vartheta\Big)
              D_{n,F}\ E_F[R_n f_{\theta,n}(0)]. \tag{3}
\]

## 2. Odd-occupancy representation and closure

For \(r\ge1\), sample \(L=2n-r\) iid uniform points on the whole \(U\)-circle, conditioned to have odd counts \(2k_j-1\) in every pinned interval. Those conditional count probabilities are precisely the weights in (2) after normalization. In each interval keep the second, fourth, and subsequent even-indexed order statistics, together with the pinned starting endpoint. The spacings of all uniform order statistics have Dirichlet parameters 1; grouping them in pairs gives exactly the Dirichlet parameters 2 above. For any function \(g\) of bounded variation on the circle, the sum at the selected \(n\) positions differs from half its sum on all \(L\) iid points by a deterministic bound \(O(\operatorname{Var}(g)+r\|g\|_\infty)\): within each interval pair adjacent points, use the variation to bound the pairwise differences, and account for the unpaired last point and the start pin. This applies uniformly to arc indicators as well as to \(g(U)=w(\theta(U))\), which is Lipschitz.

For clarity, let \(J(U)\) index the pinned interval containing a uniform point and \(\mathcal O\) be the odd-count event. For any fixed vector \(t\),
\[
 E[e^{it\cdot\sum_{\ell=1}^L g(U_\ell)/\sqrt L}\mathbf1_{\mathcal O}]
 =2^{-r}\sum_{\eta\in\{\pm1\}^r}\left(\prod_j\eta_j\right)
       \big(E[\eta_{J(U)}e^{it\cdot g(U)/\sqrt L}]\big)^L.
\]
The all-plus and all-minus terms are equal. All other terms decay exponentially since the intervals have fixed positive lengths. In particular \(P(\mathcal O)\to2^{1-r}\), and the centered iid multivariate CLT is unchanged by this parity conditioning. For \(g=w\circ\theta\) the mean is zero by antipodal symmetry of \(q,b\), and covariance is \(M\). By the deterministic comparison of sums,
\[
   m_n/\sqrt n = \sum_{i=1}^n w(\theta_i)/\sqrt n \Longrightarrow N(0,M/2).
\]
Similarly, the empirical angular mesh in \(U/T\) differs uniformly from uniform by at most \(O(n^{-1/4})\) except with probability \(O(n e^{-c\sqrt n})\), by a binomial Chernoff bound on a deterministic mesh of size \(n\), the arc-indicator comparison, and division by \(P(\mathcal O)\). On this good event the maximal gap vanishes, \(\frac1n\sum ww^\top\to M\), and direction spread holds on either parity of selected indices (counts of that parity in a consecutive block differ from half the total count by at most one).

The diffuse proof of the uniform Fourier local limit now applies unchanged. The only change in the estimate \(R_n\to1\) is that \(q\) is positive, Lipschitz and piecewise \(C^1\) (with one-sided derivatives at finitely many pin directions), since \(b\) includes finitely many translates of \(|\sin|\). The leading log correction off the exceptional gaps is \(-\frac12(\log q)'(\theta_i)\alpha_i\); its Riemann sum tends to zero by periodicity. The finitely many gaps meeting a derivative discontinuity each contribute \(O(\alpha_i)\) by Lipschitzness, hence also tend to zero. This is uniform on good meshes. On every valid mesh, \(\prod_i q_i\alpha_i/\beta_i\) is bounded by \(\exp(2\pi\operatorname{Lip}(\log q))\). The same largest-\(\beta\) cancellation of a sine with the density bound of two adjacent exponential directions gives \(R_n f_{\theta,n}(0)\le Cn\), taking the weighted product to be zero on the rejected meshes. Thus the bad set is negligible. The Fourier calculation and the Gaussian mean limit give for every fixed \(F\), including \(F=\varnothing\) by the diffuse argument,
\[
 nE_F[R_n f_{\theta,n}(0)]\longrightarrow(3\pi\sqrt{\det M})^{-1}.
\]
Combining (2)–(3) with the unpinned normalization gives (1), since \(D_{n,F}/D_{n,\varnothing}\sim(n/T)^r\).

## 3. Shape, lengths and the large-content corollary

The even–odd conditioning argument from the diffuse companion is unchanged: for either parity a deviation of its normalized length sum or of its normalized edge partial sums has unconditioned probability \(O_\epsilon(1/n)\), and the complementary parity sum has density bounded by \(C/n\). After division by the full closure normalization of order \(1/n\), such deviations vanish. Consequently \(\sum E_i/n\to1\), and after translation and normalization the polygon traces the same limit curve of area measure \(q/(Tb)\,d\theta\). The conditional radial Gamma law given \(N=n,F\) still has shape \(n-2\) for the typical cell, independent of normalized shape. The bounded normalized area bias then gives the stated zero-cell factor and shape, with its Gamma shape \(n\).

More specifically, conditional on any bounded vector of \(E_i\) at the pinned normals, the density for the other exponentials to close the polygon is \(f_{\mathrm{rest}}(-\sum_{\mathrm{pins}} E_iw_i)\). In the Fourier local limit this differs from \(f_{\theta,n}(0)\) by \(o(1/n)\), uniformly in bounded pinned vectors on good arrays: removing a fixed number of directions leaves the same covariance limit and changes the centered evaluation divided by \(\sqrt n\) by \(O(1/\sqrt n)\), and the limiting Gaussian density is uniformly Lipschitz. Its bound \(C/n\) holds even with unbounded pinned vectors, so exponential tails and the bad-array estimate allow removal of the bounded cutoff. Thus the pin-coordinate laws under closure asymptotically factor as their original iid exponential laws. Replacing each \(E_i\) by \(nE_i/\sum E_j\) does not change this limit; this is precisely the scale claimed. Area bias also preserves it, since normalized area is bounded and converges in probability to \(|K_*|>0\), and the stated ratios are shape observables.

The large-hitting-content companion's saddle calculation also goes through: write \(D=T^{-R}\prod_{\vartheta\in\mathcal A}\rho_\vartheta\) and \(a_s=(T^2s/4)^{1/3}\). Multiply both smooth-formula right sides (with the current \(T,\xi,M,K_*\)) by \(D a_s^R\); these are the exact tails in the mixed case. Indeed by (1) the saddle summands are multiplied by \(D n^R(1+o(1))\), hence uniformly by \(D a_s^R(1+o(1))\) on the central window; polynomial factors do not affect tail localization. The normalized facet count, overshoot and limit shape in that note are unchanged, and all directed atomic normals occur with probability tending to one, also in this regime.
