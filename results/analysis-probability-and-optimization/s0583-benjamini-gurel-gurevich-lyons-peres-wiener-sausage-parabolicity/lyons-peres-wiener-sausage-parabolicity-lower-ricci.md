# Neumann parabolicity of Wiener sausages under a Ricci lower bound

Research draft. Let \(M\) be a complete connected smooth Riemannian manifold with a global Ricci curvature lower bound. Let \(X_t\) be Brownian motion on \(M\) and \(U_a=\bigcup_{t\ge0}B_M(X_t,a)\). Almost surely, **simultaneously for all \(a>0\)**, the Neumann form on \(W^{1,2}(U_a)\) is recurrent. The same holds for the domain defined as the closure of ambient smooth compactly supported restrictions. No positive lower bound on ball volumes, injectivity radius, or uniform decay of the Green kernel at infinity is assumed. The ambient-recurrent case follows simply by restriction of ambient recurrent cutoffs; the theorem below is for transient M.

This is a geometry-restricted affirmative answer to [Lyons–Peres, *Probability on Trees and Networks*, §9.6, p.337](https://rdlyons.pages.iu.edu/prbtree/book_pb.pdf#page=354), which asks the manifold version without a geometry hypothesis. The [companion four-manifold example](lyons-peres-wiener-sausage-nonparabolic-riemannian-counterexample.md) disproves that unrestricted version. The original Euclidean reflected-sausage question was posed by [Benjamini–Gurel-Gurevich (2005), arXiv v1 p.2](https://arxiv.org/pdf/math/0508270v1#page=2) and repeated by Benjamini–Gurel-Gurevich–Lyons (2007). The Green-weight perspective is related to the finite Green-potential and recurrence argument for expected trace conductances in [the 2007 paper, §2](https://rdlyons.pages.iu.edu/pdf/AOP0204.pdf#page=3); the new conclusion here is the reflected Wiener-neighborhood result on the stated Riemannian class. Targeted searches did not locate this form of the result.

## 1. Probability of membership is controlled by one equilibrium potential

Let \(o=X_0\). Use \(\mathcal E_M(u,w)=\tfrac12\int_M\langle\nabla u,\nabla w\rangle\,d\mathrm{vol}\), the Brownian Green kernel \(G\), and a fixed smooth compact domain K with \(o\in\operatorname{int}K\). Put \(v(x)=P_x(\tau_K<\infty)\), \(0<v\le1\), with v equal to 1 on K. For a smooth connected relatively compact increasing exhaustion \(D_n\) containing K, let \(v_n\) equal the hitting probability of K before exiting \(D_n\), extended by 0 off \(D_n\) and equal to 1 on K. Then \(v_n\uparrow v\) by continuous paths (a successful finite hitting trajectory is contained in some \(D_n\)). Green kernels \(G_{D_n}\uparrow G\) for the transient ambient process; these are the usual killed kernels normalized for \(\Delta/2\). The complete global Ricci lower bound also gives stochastic completeness (the standard volume-growth criterion, with Bishop–Gromov exponential upper growth).

Fix \(a>0\), and put \(p_a(x)=P_o(x\in U_a)\). We show
\[
  p_a(x)\le C_a v(x).
\tag{1}
\]
For \(x\) sufficiently far from o, choose a smooth compact target \(K_x\) with \(\overline B(x,a)\subset\operatorname{int}K_x\subset K_x\subset B(x,a+1/2)\). A smooth neighborhood exists by compactness, smooth cutoffs, and a regular value; it need not be a metric ball. On \(D_n\) containing \(\overline B(x,a+1)\), the probability to hit \(K_x\) before exit is the Green potential of its nonnegative finite-domain equilibrium charge. To see the normalization directly, that hitting function is the harmonic function equal to 1 on \(K_x\), 0 on \(\partial D_n\), with distribution \(-\Delta/2\) a positive boundary charge on \(\partial K_x\); integration by parts and the value 1 on that support give total charge equal to its Dirichlet energy. The finite-domain Dirichlet principle bounds that energy by the energy of the Lipschitz cutoff equal to 1 up to distance \(a+1/2\) from x and zero at distance \(a+1\). This is at most \(C\,\mathrm{vol}\,B(x,a+1)\le C_{a,M}\) uniformly in x by Bishop–Gromov (only an **upper** bound is used, so collapsed balls cause no difficulty). Consequently, as \(n\to\infty\),
\[
 p_a(x)\le P_o(\tau_{K_x}<\infty)
        \le C_{a,M}\sup_{y\in B(x,a+1)}G(o,y)
        \le C'_{a,M} G(o,x).
\tag{2}
\]
The last step is the fixed-scale local Harnack bound from [Cheng–Yau's gradient estimate](https://doi.org/10.1002/cpa.3160280303): apply it to the positive harmonic function \(G(o,\cdot)\) on \(B(x,2(a+1))\), away from the pole, and integrate the log-gradient along minimizing segments from x to points in the smaller ball. The constants depend only on dimension, radius and the Ricci lower bound; no noncollapse enters.

For \(x\) outside K, the maximum principle in \(D_n\setminus K\) gives \(G_{D_n}(o,x)\le C_0 v_n(x)\); the inner boundary values are dominated since \(G(o,\cdot)\) is bounded on \(\partial K\), and the outer boundary values are zero for both. Increase n to get \(G(o,x)\le C_0 v(x)\). On the remaining compact range of x (including K and the bounded region where the Harnack argument may meet the pole), v has a positive uniform lower bound, for example use the continuous positive \(v_N\) there for a fixed sufficiently large connected \(D_N\). Then \(p_a\le1\) finishes (1).

## 2. A logarithmic cutoff in the limiting potential, approximated by compact cutoffs

Let \(\operatorname{cap}_n=\mathcal E_M(v_n,v_n)\), decreasing to \(\operatorname{cap}(K)<\infty\). For \(m\ge n\), the competitor \(v_n-v_m\) vanishes on K and outside \(D_m\), so harmonicity of \(v_m\) on the condenser \(D_m\setminus K\) gives
\[
 \mathcal E_M(v_n-v_m,v_n-v_m)=\operatorname{cap}_n-\operatorname{cap}_m .
\tag{3}
\]
It follows from (3) and pointwise convergence (hence strong local \(L^2\) convergence) that \(\nabla v_n\to\nabla v\) strongly in global \(L^2\). If \(\Phi\) is smooth on \([0,1]\) with \(\Phi(0)=0\), test the harmonic equation for \(v_n\) against \(\Phi(v_n)-\Phi(1)v_n\), whose two Dirichlet traces are zero. Passing to the limit using bounded \(\Phi'\) and gradient convergence gives the flux identity
\[
  \frac12\int_M\Phi'(v)|\nabla v|^2\,d\mathrm{vol}
       =\Phi(1)\operatorname{cap}(K).
\tag{4}
\]

For \(0<\delta<1\), choose smooth \(\phi_\delta:[0,1]\to[0,1]\) given by \(\phi_\delta(u)=\psi(\log(u/\delta)/\log(1/\delta))\) for u>0, where \(\psi\) is 0 on \((-\infty,0]\) and 1 on \([1,\infty)\); set \(\phi_\delta(0)=0\). Its derivative is bounded by \(C/[u\log(1/\delta)]\) on \([\delta,1]\) and vanishes below \(\delta\). Applying (4) with \(\Phi'(u)=u(\phi_\delta'(u))^2\) gives
\[
  \frac12\int_M v|\nabla\phi_\delta(v)|^2\,d\mathrm{vol}
    =\operatorname{cap}(K)\int_0^1 u(\phi_\delta'(u))^2\,du
    \le \frac{C\operatorname{cap}(K)}{\log(1/\delta)} .
\tag{5}
\]
This need not be a compactly supported function: no properness of the level sets of v is assumed. Instead, for each fixed \(\delta\), the functions \(\phi_\delta(v_n)\) are compactly supported \(W^{1,2}(M)\) functions, and their gradients converge in **\(L^2(v\,d\mathrm{vol})\), with the limiting weight \(v\)**, to \(\nabla\phi_\delta(v)\). Indeed \(\phi_\delta'\) is bounded for fixed \(\delta\), \(\nabla v_n\to\nabla v\) strongly in ordinary \(L^2\), and \((\phi_\delta'(v_n)-\phi_\delta'(v))\nabla v\to0\) by dominated convergence; now \(v\le1\). Thus with \(\delta_j=\exp(-j^2)\), choose deterministic \(n_j\ge j\) sufficiently large that \(F_j=\phi_{\delta_j}(v_{n_j})\) has corresponding weighted energy at most \(C/(j^2)+j^{-2}\). These cutoffs approach 1 pointwise, because \(v_{n_j}\to v>0\) everywhere and their logarithmic argument tends to 1. In particular we did not replace the expected-membership weight by the possibly much smaller killed potential at the boundary of the exhaustion.

## 3. Reflected-form conclusion

Tonelli and (1) show
\[
  \sum_j E\,\mathcal E_{U_a}(F_j|_{U_a},F_j|_{U_a})
    \le C_a\sum_j \frac12\int_M v\,|\nabla F_j|^2\,d\mathrm{vol}<\infty .
\]
There is one full-probability event for every integer \(a\ge1\); monotonicity of these particular gradient integrals under inclusion of domains yields the same for every positive radius. The \(F_j\) are in the full \(W^{1,2}(U_a)\) form domain after restriction. They are also in the closure of ambient smooth restrictions (approximate the compactly supported ambient Sobolev functions in \(W^{1,2}(M)\) by smooth compactly supported functions before restricting). Hence \(0\le F_j\le1\), convergence to 1, and energy tending to zero imply recurrence for both reflected forms by the standard symmetric Dirichlet-form recurrence criterion (Fukushima–Oshima–Takeda, Theorem 1.6.3). This does not claim regularity on the Euclidean or manifold closure of the full Sobolev form on every boundary, nor a reflecting path law from every boundary point. The closure-of-restrictions form is regular on \(\overline U_a\) under the volume measure of \(U_a\), with its usual reflected diffusion interpretation.