# Continuous law dependence and uniform bounded-law convergence for Aldous lattice flow

Fix \(0<b<\infty\), and let \(\mathcal K_b\) be all probability laws on \([0,b]\), with the weak topology (equivalently \(W_1\) on this compact interval). In the setting of [Aldous 2007, Conjecture 23](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=40), the [full bounded-law equality](./aldous-disordered-lattice-flow-full-bounded-law-uncapped-limit.md) has the following joint form:
\[
 \kappa\longmapsto\gamma_\infty(\kappa)\text{ is continuous on }\mathcal K_b,
\]
\[
 \sup_{\kappa\in\mathcal K_b}
 \left|N^{-2}\mathbb E_\kappa\operatorname{cost}_{(N)}(\mathbf c,\infty)
              -\gamma_\infty(\kappa)\right|\longrightarrow0,\qquad
 \sup_{\kappa\in\mathcal K_b}
 \left|M^{-2}c_{M,\infty}(\kappa)-\gamma_\infty(\kappa)\right|\longrightarrow0.
 \tag{1}
\]
In particular there are no right jumps under zero-atom perturbations, even when the strictly positive costs accumulate at zero. This is a same-package strengthening, not a separate original conjecture. The support bound \(b\) is fixed; no assertion for unbounded laws is made.

Write \(G_N(\kappa)\) and \(C_M(\kappa)\) for the normalized expected uncapped torus and box values. Attach a superscript \(B\) for the corresponding capped values. A coordinatewise iid quantile coupling gives
\[
 |G_N^B(\kappa)-G_N^B(\lambda)|,\ 
 |C_M^B(\kappa)-C_M^B(\lambda)|
 \le 2B^2 W_1(\kappa,\lambda).
 \tag{2}
\]
Indeed the set of flows permitted by a fixed capacity is cost-independent, and for any one feasible flow the cost change is bounded by \(B^2\sum_e|c_e-c'_e|\); for the box also take the infimum over the same isotropic matrices. There are \(2N^2\) torus edges and \(2M^2\) paid box edges. For the box use (2) at the sizes where the fixed-capacity infimum is finite, as is guaranteed eventually by the fixed-capacity limit. We use [Aldous Theorem 2, printed p. 404](https://www.stat.berkeley.edu/~aldous/Papers/me113.pdf#page=8): for each \(B>1/4\), \(G_N^B(\kappa)\) and \(C_M^B(\kappa)\) both tend to \(\gamma(\kappa,B)\) along **all** side lengths.

## 1. Torus diagonal convergence and continuity

We show \(G_{N_i}(\kappa_i)\to\gamma_\infty(\kappa)\) whenever \(N_i\to\infty\) and \(\kappa_i\Rightarrow\kappa\). The upper bound follows from (2) at each fixed \(B\), then \(B\to\infty\). If \(\kappa(\{0\})\ge1/2\), the zero-phase theorem gives \(\gamma_\infty(\kappa)=0\), so nonnegativity gives the reverse bound immediately.

Otherwise choose \(a>0\) and \(p_*<1/2\) with \(\kappa([0,a])<p_*\). By Portmanteau, \(\kappa_i([0,a))\le p_*\) for all sufficiently large \(i\). Take a subsequence realizing the liminf \(g\) of these varying-law normalized costs. The translated \(L^q\) load bounds of the earlier box companion §3, for some fixed \(3/2<q<2\), apply uniformly in \(i\): the energy bound uses the common \(b\), the good-edge \(L^2\) bound the common \(a\), and all cheap-cluster radius tails are dominated by subcritical bond percolation of parameter \(p_*\), with the same torus truncation. For each fixed observed side \(m\), take a further local marked subsequential limit from this sequence. Its environment has product law \(\kappa\), because the finite observed environment marginal is a product of \(\kappa_i\) and converges. The cost bound is now \(m^2g\). The exact terminal, compatibility and drift bookkeeping, including the absence of a surviving terminal segment and the uniform drift projection, uses only the same uniform local \(q\)-moment and global annealed first moment, so goes through without any constant-law requirement.

Use these local observations as the source in the fixed-law global-to-local comparison of the full proof §4. Its input law for box concentration and the final expectation is now precisely \(\kappa\). This gives \(\limsup_M C_M(\kappa)\le g\). The full boxed theorem, or the fixed-box inequality \(\gamma_\infty(\kappa)\le C_M(\kappa)\) alone, shows \(g\ge\gamma_\infty(\kappa)\). This proves the claimed diagonal convergence.

For \(\kappa_i\Rightarrow\kappa\), choose \(N_i\ge i\) with \(|G_{N_i}(\kappa_i)-\gamma_\infty(\kappa_i)|<1/i\), by the full equality for each fixed law \(\kappa_i\). Applying diagonal convergence proves continuity. If uniform torus convergence in (1) failed, compactness of \(\mathcal K_b\) would give a subsequence of offending \(\kappa_i\) with a weak limit; diagonal convergence and continuity contradict the uniform error failure.

## 2. Box diagonal convergence

Again let \(M_i\to\infty,\ \kappa_i\Rightarrow\kappa\). If \(\kappa(\{0\})\ge1/2\), then for every fixed \(B>1/4\) use
\[
 \limsup_i C_{M_i}(\kappa_i)\le\limsup_i C_{M_i}^B(\kappa_i)
                           \le\gamma(\kappa,B)
\]
by (2) and the all-side-length Theorem 2. Send \(B\to\infty\) and use the exact zero phase and nonnegativity. This argument imposes no zero-atom restriction on the approximating sequence.

For a subcritical-zero weak limit, eventually the common \(a,p_*\) of §1 work. The estimates in full-proof §§1–4 have uniform constants over the class \(\{\lambda\in\mathcal K_b:\lambda([0,a))\le p_*\}\). Explicitly, the Kesten event uses the \(0/1\) cost law at parameter \(p_*\) by monotone coupling, and the block energy repair uses only \(a,b,D\). For any fixed collar fractions, trimming level and net tolerance, the local variance and bad-event errors therefore go to zero uniformly in that class. The translated \(q\)-moments used in the marked subsequential limit are uniform by the same \(a,p_*\). No uniform rate in the auxiliary torus subsequence is needed: for each source law the limiting observation has the exact mean energy bound \(m^2 g(\lambda)=m^2\gamma_\infty(\lambda)\). In the comparison final inequality the constants multiplying \(\delta T^{2-q}\), \(T^{1-q}/\delta\), and \(\delta\) are also uniform. Choose \(T\) then \(\delta=T^{-1/2}\), then the concentration precision, then \(M\), to see that \(C_M(\lambda)-\gamma_\infty(\lambda)\to0\) uniformly on this common class. The difference is nonnegative by the fixed-box local-to-global inequality. Continuity now yields \(C_{M_i}(\kappa_i)\to\gamma_\infty(\kappa)\) here as well. Compactness, as in §1, proves the uniform box conclusion.
