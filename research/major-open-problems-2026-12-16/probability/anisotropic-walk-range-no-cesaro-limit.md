# One uniformly elliptic anisotropic walk has two normalized range limits in expectation

Research manuscript, 17 December 2026. Independent cold and priority review requested. Same package as exact recurrence and the local return law, but logically independent of those proposed new results.

[Csáki–Földes, 2024, §5 Question 10](https://pmc.ncbi.nlm.nih.gov/articles/PMC11675976/pdf/#page=10) ask how to generalize the periodic expected-range equivalent and strong laws without periodicity, assuming only \(\gamma>1\). We show that finite equal half-line means do not even ensure a limit of the normalized expected range. Indeed the normalized random range in the example does not converge in distribution. We do not propose a general pathwise theorem or address whether \(R_N/\mathbb E R_N\) converges separately.

## 1. Statement and deterministic environment

As usual from height \(j\) the walk moves to each vertical neighbor with probability \(p_j\) and to each horizontal neighbor with probability \(1/2-p_j\); \(R_N\) counts different sites at times \(0,\ldots,N\), starting at zero. Write the horizontal conductance \(c_j=(2p_j)^{-1}-1\); each vertical edge has conductance one and the reversible weight is \(\pi_j=p_j^{-1}=2(1+c_j)\). Fix distinct \(a,b>0\), put \(c_*=(a+b)/2\) and \(\gamma=1+c_*\). We construct a single profile \(c_j\in\{a,b,c_*\}\) with
\[
 \lim_{r\to\infty}\frac1{2r}\sum_{j=1}^r p_{\pm j}^{-1}=\gamma,
\]
and two subsequences with distinct limits of \(\mathbb E R_N \log N/N\):
\[
 C_{\rm hom}=\frac{2\pi\sqrt{(a+b)/2}}{\gamma},
 \qquad C_{\rm mix}=\frac{2\pi(\sqrt a+\sqrt b)}{(1+a)+(1+b)} < C_{\rm hom}.
 \tag{1}
\]
All four transition probabilities are bounded below by a positive constant.

For each \(k\ge4\) consider the positive dyadic annulus \([2^k,2^{k+1})\cap\mathbb Z\); reflect the profile to the negative axis. Take epochs of annulus indices \([K_\ell,K_{\ell+1})\) with \(K_\ell=\ell^2+4\), \(\ell\ge0\). Alternate homogeneous epochs and mixed epochs. In a homogeneous annulus use \(c_*\). In a mixed annulus put \(k\) consecutive pairs of \(d_k=\lfloor 2^k/(2k)\rfloor\) rows of type \(a\) followed by \(d_k\) of type \(b\); assign the fewer than \(2k\) leftover rows type \(c_*\). Use type \(c_*\) at the remaining central rows. Each full annulus has exact mean \(c_*\), and the last incomplete annulus gives an error at most \(|a-b|d_k=O(r/\log r)\) up to height \(r\). This proves the specified means. The same discrepancy estimate holds for the signed color function \(w_j=\mathbf1_{\{c_j=a\}}-\mathbf1_{\{c_j=b\}}\), whose mean is zero.

Take \(k_\ell=\lfloor(K_\ell+K_{\ell+1})/2\rfloor\), \(N_\ell=2^{2k_\ell}\). Along these subsequences \(2^{K_\ell}/\sqrt{N_\ell}\to0\) and \(2^{K_{\ell+1}}/\sqrt{N_\ell}\to\infty\). A construction with \(a=1,b=4\), for instance, gives \(C_{\rm mix}=6\pi/7\) and \(C_{\rm hom}=4\pi\sqrt{5/2}/7\).

## 2. Uniform one-site Green and renewal estimates

For any starting site \(y\), write \(p_t(y,y)=\mathbb P_y(X_t=y)\), \(G_y(m)=\sum_{t=0}^m p_t(y,y)\), and \(F_y(m)=\mathbb P_y(T_y^+>m)\). In the construction there exist constants independent of \(y,t\) with
\[
 p_t(y,y)\le C/(t+1),\qquad p_{2t}(y,y)\ge c/(t+1).
 \tag{2}
\]
For the lower bound the walk is a martingale with unit steps so \(\mathbb E_y|X_t-y|^2=t\). A ball of radius \(2\sqrt{t+1}\) has probability at least \(3/4\). Cauchy–Schwarz over its \(O(t+1)\) vertices and reversibility, \(p_{2t}(y,y)=\sum_z p_t(y,z)^2\pi(y)/\pi(z)\), prove the bound because the weights are comparable.

For the upper bound on either parity class \(Q=P^2\) is a positive self-adjoint contraction on \(\ell^2(\pi)\). Its transitions in the four diagonal nearest-parity directions \((\pm1,\pm1)\) are uniformly positive. The corresponding graph in each parity class is isomorphic to the ordinary square lattice, so the standard two-dimensional Nash inequality \(\|f\|_{2,\pi}^4\le C\langle f,(I-Q)f\rangle_\pi\|f\|_{1,\pi}^2\) follows by comparison of weights. For clarity, on the ordinary lattice split the Fourier integral of \(|\hat f|^2\) inside/outside radius \(r\le1\): it is at most \(C r^2\|f\|_1^2+C r^{-2}\mathcal E_{\rm grid}(f)\). Optimize \(r\); if the optimizer exceeds one the bound follows from \(\|f\|_2\le\|f\|_1\). With \(f_t=Q^t(\delta_y/\pi(y))\), \(\|f_t\|_{1,\pi}=1\), and by positivity of the spectrum,
\(\|f_t\|_{2,\pi}^2-\|Q f_t\|_{2,\pi}^2\ge\langle f_t,(I-Q)f_t\rangle_\pi\).
Hence for \(u_t=\|f_t\|_{2,\pi}^2\) we have \(u_t-u_{t+1}\ge c u_t^2\), implying \(u_t\le C/(t+1)\) by reciprocals. This gives (2) at multiples of four; the even return probabilities are nonincreasing by reversibility and odd returns vanish. In particular \(G_y(m)\asymp\log(m+2)\) uniformly.

The last return decomposition from \(y\) is \(1=\sum_{t=0}^m p_t(y,y)F_y(m-t)\). It gives \(F_y(m)G_y(m)\le1\). At time \(2m\) split the sum at \(t=m\). Its early terms are at most \(F_y(m)G_y(m)\), and the late ones are bounded by
\[
 \frac{C}{m}\sum_{s=0}^{m-1}F_y(s)\le \frac{C'}{\log(m+2)}
\]
by (2) and the first bound. Thus
\[
 F_y(m)=\frac{1+O(1/\log(m+2))}{G_y(m)}
 \tag{3}
\]
uniformly, including all row types. Constants can always be increased for the finitely many small \(m\).

## 3. Interior rows and the local survival constant

For large \(N\) put \(r_N=\lfloor\sqrt N/(\log N)^4\rfloor\), \(s_N=\lfloor N/(\log N)^{10}\rfloor\). Call a height interior if its distance from every change-of-type boundary is greater than \(r_N\); it then has type \(c\in\{a,b,c_*\}\) throughout the corresponding vertical interval. Couple the walk started at such a row to the homogeneous walk with conductance \(c\) by identical transitions until leaving the interval. By maximal Azuma for the bounded-increment vertical martingale the chance of coupling failure by \(s_N\) is at most \(2\exp[-r_N^2/(2s_N)]\), which is \(\exp[-\Omega((\log N)^2)]\), uniformly in the row.

The homogeneous walk has
\[
 G^{(c)}(m)\sim K(c)\log m,\qquad K(c)=\frac{1+c}{2\pi\sqrt c}.
\]
For example, this follows directly from ordinary finite-variance lattice local CLT with period two and covariance \(\operatorname{diag}(c,1)/(1+c)\): \(p_{2m}(0,0)\sim K(c)/m\). Equivalently in Fourier the two period points \((0,0)\) and \((\pi,\pi)\) each supply half of this coefficient. No new anisotropic local limit theorem is needed. The coupling shows \(G_y(s_N)=K(c)\log N+o(\log N)\) uniformly over all interior rows of that type, since \(s_N\) times the coupling error tends to zero. By (2) the added Green mass through time \(N\) is only \(O(\log(N/s_N))=O(\log\log N)\). Consequently (3) gives
\[
 F_y(m)=\frac{1+o(1)}{K(c)\log N}
 \quad\text{uniformly on these rows and }s_N\le m\le N.
 \tag{4}
\]
For the other rows and the same time interval simply use the bound \(C/\log N\) from (3).

## 4. Time spent in row types

The vertical jump skeleton \(Z_m\) is a one-dimensional simple symmetric random walk. Conditional on its path, the inter-vertical-jump durations \(D_m\) are independent positive geometric random variables of mean \(\gamma(Z_m)=1+c_{Z_m}\) and with uniformly bounded variance. This follows by independently choosing the vertical direction on the first vertical step after a geometric number of horizontal failures at each height; horizontal steps never change the current parameter. The physical walk occupies height \(Z_m\) at all times from \(D_0+\cdots+D_{m-1}\) through \(D_0+\cdots+D_m-1\).

For any possibly \(N\)-dependent set of height sites \(B\), the expected time through \(N\) spent in \(B\) is bounded by \(C\sum_{m=0}^N\mathbb P(Z_m\in B)\), since the number of vertical jumps is at most \(N\). Hence for \(B\subset[-A\sqrt N,A\sqrt N]\) of size \(o(\sqrt N)\) this is \(o(N)\), by the elementary bound \(\sup_j\mathbb P(Z_m=j)\le C/\sqrt{m+1}\). Outside that interval, expected physical proportion is at most \(\mathbb P(\max_{m\le N}|Z_m|>A\sqrt N)\le C/A^2\). For fixed \(A\), there are \(O((\log N)^2)\) block boundaries within distance \(r_N\) of this interval: an annulus of index \(k\) has \(O(k)\) boundaries. The number of noninterior rows inside is \(O((\log N)^2(r_N+1))=o(\sqrt N)\). Letting \(A\to\infty\) shows that the total noninterior time is \(o(N)\) in expectation.

Along the times \(N_\ell\), time outside the active epoch is also \(o(N_\ell)\) in expectation: the central excluded interval has \(o(\sqrt{N_\ell})\) sites, and the outer excluded region begins beyond a diverging multiple of \(\sqrt{N_\ell}\). In a homogeneous epoch it follows that the type \(c_*\) dominates. In a mixed epoch, active-epoch leftovers over any fixed diffusive interval have \(O((\log N)^2)\) sites, so types \(a,b\) together dominate. Their relative physical-time proportions converge in probability and mean to
\[
 \frac{\gamma_a}{\gamma_a+\gamma_b},\qquad \frac{\gamma_b}{\gamma_a+\gamma_b},
 \qquad \gamma_a=1+a,\quad\gamma_b=1+b.
 \tag{5}
\]
Here is a direct proof respecting the random clock. The deterministic signed type function \(w_j\) above has cumulative sums \(o(r)\) on both halves. Solve the discrete Poisson equation
\((H(j+1)-2H(j)+H(j-1))/2=w_j\) by successive sums. Then on \([-R,R]\) the supremum of first differences is \(o(R)\) and the supremum of \(|H|\) is \(o(R^2)\), since the prefixes are \(o(r)\). The process \(H(Z_M)-\sum_{m<M}w_{Z_m}\) is a martingale. Stop on exit from \([-A\sqrt N,A\sqrt N]\). For fixed \(A\), its increments are \(o(\sqrt N)\), including the exit increment by enlarging the interval by one. The \(L^2\) maximal bound up to \(N\) is \(o(N^2)\), and the \(H\)-term is \(o(N)\). Letting \(A\to\infty\) proves \(\max_{M\le N}|\sum_{m<M}w_{Z_m}|=o_{\mathbb P}(N)\).

Conditional on the skeleton, the centered duration sums
\(\sum_{m<M}(D_m-\gamma(Z_m))\mathbf1_{\{c_{Z_m}=d\}}\), \(d=a,b\), have maxima \(o_{\mathbb P}(N)\) over \(M\le N\) by their uniform conditional variance bound and Doob. This holds in particular at the random number of complete durations by time \(N\). The last partial duration contributes at most \(\max_{m\le N} D_m=O_{\mathbb P}(\log N)\) by their uniform geometric tails. Thus if \(T_a,T_b\) count the physical times, \(T_a/\gamma_a-T_b/\gamma_b=o_{\mathbb P}(N)\) without conditioning on the terminal clock. On a mixed subsequence \(T_a+T_b=N+o_{\mathbb P}(N)\) by the above bounds. This proves (5) and convergence in mean of the bounded fractions.

## 5. Failure of convergence

By last visits,
\[
 \mathbb E R_N=\sum_{i=0}^N \mathbb E\,F_{X_i}(N-i).
\]
The last \(s_N\) positions contribute at most \(s_N+1=o(N/\log N)\). Earlier noninterior positions contribute \(o(N/\log N)\) by their \(o(N)\) expected count and the uniform \(C/\log N\) bound. On the remaining positions apply (4) and use their type occupation fractions; losing the last \(s_N\) or the noninterior positions changes each expected fraction by \(o(1)\). On homogeneous epochs this gives \(C_{\rm hom}=1/K(c_*)\). On mixed epochs the two terms in (5) weighted by \(1/K(a),1/K(b)\) give \(C_{\rm mix}\) in (1). Strict inequality is strict concavity of the square root.

Finally let \(I_i\) be the indicator that time \(i\) is a last visit through \(N\). For \(i<j\), \(I_iI_j\) is bounded by the product of \(I_j\) and the event of no return to \(X_i\) during times \(i+1,\ldots,j\). The latter event is measurable through \(j\). The Markov property at \(j\), then at \(i\), and the uniform renewal bound imply
\[
 \mathbb E[I_iI_j]\le
 \frac{C}{\log(N-j+2)\log(j-i+2)} .
\]
This remains valid at \(j=N\), where the conditional last-visit probability equals one, by increasing \(C\). Summing over the two nonnegative interval lengths uses \(\sum_{m\le N}1/\log(m+2)=O(N/\log N)\), and the diagonal contributes \(O(N)\). Thus \(\mathbb E R_N^2=O(N^2/\log^2N)\). The normalized ranges are uniformly integrable, so convergence in distribution would imply convergence of their expectations, contrary to (1).

The source question is open-ended, not a stated conjecture that a limit exists. This result rules out the means-only convergence extension even in a uniformly elliptic, reflection-symmetric example; it neither characterizes good additional hypotheses nor establishes a general law normalized by \(\mathbb E R_N\). Roerdink–Shuler and Nándori are credited for the periodic expectations and laws. Targeted searches located no previously published mean-preserving nonconvergence example.