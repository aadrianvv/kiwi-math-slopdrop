# Fixed-boundary graphs attain linear-volume Steklov growth

Research draft, 18 December 2026; independently checked in draft; external novelty review pending. See the [companion extension to arbitrary smooth variable conductivities](steklov-fixed-boundary-programmable-conductivity.md).

**Theorem.** Let \(n\ge3\) and let \(\Omega\subset\mathbb R^n\) be any bounded connected smooth domain with nonempty boundary. There are smooth graphs \(G_H\subset\mathbb R^{n+1}\) over \(\overline\Omega\), \(H=1,2,\ldots\), agreeing with the flat copy in a neighborhood of the entire boundary and converging uniformly (hence in Hausdorff distance) to that copy, such that
\[
 \frac{\operatorname{Vol}_n(G_H)}H\longrightarrow c_n|\Omega|>0,\qquad
 \frac{\sigma_k(G_H)}H\longrightarrow \sigma_k(B,\Omega)
                          \quad(k=0,1,2,\ldots).                 \tag{1}
\]
Here \(c_n>0\) and the positive definite constant matrix \(B\) depend only on a fixed \(n\)-dimensional periodic construction below; \(\sigma_k(B,\Omega)\) is the Steklov min–max value of \(\int_\Omega \nabla u\cdot B\nabla u\) with unchanged Euclidean \(L^2(\partial\Omega)\) boundary measure. In particular \(\sigma_1(G_H)\asymp_\Omega \operatorname{Vol}_n(G_H)\to\infty\), attaining the sharp order of the fixed-boundary volume upper bound even among arbitrarily uniformly small codimension-one graphs of fixed topology.

**Prior scope.** [Colbois–Girouard–Gittins, arXiv:1711.06458](https://arxiv.org/abs/1711.06458), Theorem 1.1, gives \(\sigma_k\le A_\Sigma\operatorname{Vol}_n k^{2/(n-1)}\); their Remark 1.7 poses fixed-embedded-boundary unboundedness, reiterated in the 2024 survey as Open Question 4.52. That *existence question* has a prior broad claim: [Jin, *Large Steklov eigenvalues with a prescribed embedded boundary*, October 2026, Theorem 1.1 and Proposition 2.3](https://github.com/MColbrook/AIM/blob/24edaadc6bb272737d8da0745c662c992db07b22/research/solutions/112-fixed-embedded-boundary-steklov/paper/manuscript.tex) follows the [Girouard–Polymerakis 2023 relative Nash–Kuiper mechanism](https://ems.press/content/serial-article-files/47475) and proves existence via metric approximation by smooth embeddings. It does not supply graph preservation or sharp linear growth in volume. The present result concerns a more structured class and gives those extra constraints and the rescaled spectral limit; it does not claim another solution of the general unboundedness question. Intrinsic conformal enlargement is known, and the method here is distinct from homogenization of changing boundary measures or removing holes: **the scalar graph changes the bulk conductivity with fixed boundary measure**.

## 1. One periodic height with high conducting channels in every coordinate direction

Fix distinct \(a_1,\ldots,a_n\) in \((0,1)\). In \(\mathbb T^n\), the coordinate loop \(L_i\) consists of the points with every coordinate other than \(i\) fixed to \(a_i\). These loops are pairwise disjoint: for \(i\ne j\), select a coordinate other than \(i,j\), which exists since \(n\ge3\); the prescribed values differ. Choose pairwise disjoint product tubes about the loops. On each tube use a smooth function of the \(n-1\) transverse coordinates only, supported compactly in its transverse ball and agreeing on a smaller transverse ball with one transverse affine coordinate of derivative length 1. Sum those functions, extended by zero, to get a real smooth periodic \(\phi\). Thus on a product sub-tube \(T_i=\mathbb T^1_i\times D_i\) of fixed positive measure, \(\partial_i\phi=0\) and \(|\nabla\phi|=1\). Put \(c_n=\int_{\mathbb T^n}|\nabla\phi|>0\).

For a scalar graph with gradient \(v\), the Euclidean metric on its parameter domain is \(I+v\otimes v\), and the Dirichlet conductivity matrix is
\[
        A(v)=\sqrt{1+|v|^2}\,I-\frac{v\otimes v}{\sqrt{1+|v|^2}}.
\]
It has eigenvalues \(\sqrt{1+|v|^2}\) transversely and \((1+|v|^2)^{-1/2}\) along \(v\). Set \(b_H(y)=H^{-1}A(H\nabla\phi(y))\). For each fixed \(H\ge1\) this is smooth, periodic, and uniformly elliptic. Let
\[
 \xi\cdot B_H\xi=
   \min_{\chi\in H^1_{\rm per}(\mathbb T^n)}
       \int_{\mathbb T^n}(\xi+\nabla\chi)\cdot b_H(\xi+\nabla\chi).       \tag{2}
\]
On \(T_i\) the \(i\)-th direction is exactly perpendicular to \(\nabla\phi\) with conductivity \(\sqrt{1+H^{-2}}\ge1\). Integration around each full coordinate loop gives \(\int_{\mathbb T^1}(\xi_i+\partial_i\chi)^2\ge\xi_i^2\). Summing over the disjoint tubes yields \(B_H\ge cI\), uniformly \(H\ge1\). Taking \(\chi=0\) bounds \(B_H\le CI\). For fixed \(y\), \(b_H(y)\) decreases in matrix order with \(H\): its transverse eigenvalue is \(\sqrt{H^{-2}+|\nabla\phi|^2}\), and its longitudinal one is \(H^{-2}/\sqrt{H^{-2}+|\nabla\phi|^2}\), both decreasing. At a zero gradient this is \(H^{-1}I\). Thus \(B_H\) decreases by (2), so \(B=\lim_H B_H\) exists and satisfies \(cI\le B\le CI\).

## 2. The graphs and fixed-\(H\) estimates

Choose a smooth inward Euclidean collar \((s,t)\in\partial\Omega\times[0,t_0]\), with \(s\) the boundary point and \(t\) distance along the inward normal. Put \(\delta=\delta_H=c_0 H^{-3}\) with fixed small \(c_0>0\), and \(\Omega_a=\Omega\setminus\{0<t\le a\}\) for \(a<t_0\). A smooth \(\rho=\rho_H\) is zero at \(t\le\delta\), one at \(t\ge2\delta\) and in the remaining interior, with \(0\le\rho\le1\). For \(\varepsilon>0\) set
\[
        f_{H,\varepsilon}(x)=H\varepsilon\,\rho(x)\phi(x/\varepsilon)
\]
and let \(G_{H,\varepsilon}\) be its graph. It is smooth, connected, of the same topology, and agrees with the flat embedding near its entire boundary. Divide its Dirichlet energy by \(H\), putting
\[
              a_{H,\varepsilon}(x)=H^{-1}A(\nabla f_{H,\varepsilon}(x)),
       \qquad E_{H,\varepsilon}(u)=\int_\Omega \nabla u\cdot a_{H,\varepsilon}\nabla u.
\]
The quotient uses the exact unchanged boundary density. For every fixed \(H\) and all sufficiently small \(\varepsilon\),
\[
       cH^{-2}I\le a_{H,\varepsilon}\le CI,\qquad
       a_{H,\varepsilon}=b_H(x/\varepsilon)\text{ on }\Omega_{2\delta}, \tag{3}
\]
with \(c,C\) independent of \(H\); the envelope derivative contributes \(H\varepsilon\phi\nabla\rho\), bounded in length by \(H\) once \(\varepsilon\) is small at that \(H\). Write \(\lambda_k(H,\varepsilon)=\sigma_k(G_{H,\varepsilon})/H\). For each fixed \(k\) a smooth fixed variational test subspace and the global upper bound in (3) give an \(H,\varepsilon\)-independent upper bound.

We use the usual cell lower bound for weak \(H^1\) convergence on the core, with the following direct verification. If \(\chi_j\) minimizes (2) for \(\xi=e_j\), then \(q_j=b_H(e_j+\nabla\chi_j)\) is periodic, divergence free, and averages to \(B_H e_j\). Also the mean energy cross-products of the corrector fields are the entries of \(B_H\), by the cell equation. For a smooth compactly supported vector test \(\eta\) in the core, subtract the nonnegative square with field \(\sum_j\eta_j(x)(e_j+\nabla\chi_j(x/\varepsilon))\). Integration by parts in the mixed term differentiates only \(\eta_j\), since \(q_j\) is divergence free. Rellich strong \(L^2\) convergence and periodic averaging imply the lower bound
\[
  \liminf_{\varepsilon\to0} E_{H,\varepsilon}(u_\varepsilon)
    \ \ge\ 2\int_{\Omega_{2\delta}}\nabla u\cdot B_H\eta
                  -\int_{\Omega_{2\delta}}\eta\cdot B_H\eta .
\]
Here one can first discard the nonnegative collar energy in the left side. Smooth periodic correctors exist for fixed \(H\) by elliptic regularity. Supremizing over such \(\eta\), using \(L^2\) density, proves the lower bound by \(\int_{\Omega_{2\delta}}\nabla u\cdot B_H\nabla u\).

## 3. Lower spectral limit and the thin matching collar

At a fixed \(H\), take a subsequence in \(\varepsilon\) realizing \(L_H=\liminf_{\varepsilon\to0}\lambda_k(H,\varepsilon)\), and choose the first \(k+1\) eigenfunctions (including the constant), orthonormal for the boundary \(L^2\) trace. By (3) these are bounded in \(H^1(\Omega)\) for fixed \(H\), using the usual Poincaré inequality with boundary trace for the constant part. Extract simultaneous weak \(H^1\) and strong boundary \(L^2\) limits. The limit functions still have orthonormal traces. For any fixed coefficient vector \(z\in\mathbb R^{k+1}\), write their linear combination \(u_H\). The core lower bound just shown and diagonal energy for the prelimit eigenfunctions give
\[
 \int_{\Omega_{2\delta}}\nabla u_H\cdot B_H\nabla u_H\le L_H |z|^2.
\]
The global lower bound in (3), weak lower semicontinuity and Cauchy–Schwarz along the normal collar also give
\[
 \|u_H(s,2\delta)-u_H(s,0)\|_{L^2(\partial\Omega)}^2
          \le C\delta H^2 L_H |z|^2.                            \tag{4}
\]
For example \(|u_H(s,2\delta)-u_H(s,0)|^2\le 2\delta\int_0^{2\delta}|\partial_tu_H(s,t)|^2dt\), and the collar Jacobians are bounded uniformly.

A diffeomorphism \(\Psi_\delta:\Omega\to\Omega_{2\delta}\), moving \(t=0\) to \(2\delta\) along the collar and the identity away from a fixed collar, has \(D\Psi_\delta=I+O(\delta)\). Take \(t\mapsto t+2\delta \psi(t)\) with a fixed smooth bump \(\psi=1\) at the boundary. The combinations \(u_H\circ\Psi_\delta\) have trace norm at least \((1-C\sqrt{\delta H^2L_H})|z|\) by (4), and thus give a \((k+1)\)-dimensional test subspace for large \(H\). Since \(B\le B_H\) and \(cI\le B_H\le CI\), their \(B\)-energies on \(\Omega\) are at most \((1+C\delta)L_H|z|^2\) by change of variables. As \(L_H\) is bounded and \(\delta H^2\to0\), the min–max principle proves \(\sigma_k(B,\Omega)\le\liminf_{H\to\infty}L_H\).

## 4. Upper spectral limit and volume

Take any finite-dimensional smooth test space \(W\) with independent boundary traces for \(\sigma_k(B,\Omega)\). At fixed \(H\), use the recovery transformation
\[
       u^{\varepsilon}(x)=u(x)+\varepsilon\zeta(x)
               \sum_j\chi_j(x/\varepsilon)\partial_j u(x),
\]
where \(\zeta=0\) off \(\Omega_{2\delta}\) and \(\zeta=1\) on \(\Omega_{3\delta}\). Traces are unchanged. In \(\Omega_{3\delta}\), periodic averaging of the corrected energy gives the \(B_H\)-energy. Off \(\Omega_{2\delta}\) the regular test is unchanged, and (3) bounds energy there by \(O_W(\delta)\) on the unit boundary sphere of \(W\), uniformly in \(H\). In the intervening layer the leading gradient is the convex combination with weights \(1-\zeta,\zeta\) of the uncorrected and fully corrected gradients; its squared \(b_H\)-energy is bounded by the corresponding convex combination of their energies. Both averaged coefficients are uniformly bounded, respectively because \(b_H\le CI\) and \(B_H\le CI\). Hence the limiting layer contribution is also \(O_W(\delta)\), not a bound depending on sup norms of the correctors as \(H\to\infty\). The remaining terms tend to zero at fixed \(H,\delta\), uniformly for the finite-dimensional test space. This proves
\[
 \limsup_{\varepsilon\to0}\lambda_k(H,\varepsilon)
 \le \sup_{0\ne u\in W}\frac{\int_\Omega\nabla u\cdot B_H\nabla u}
                              {\|u|_{\partial\Omega}\|_2^2}
                    +O_W(\delta_H).
\]
Send \(H\to\infty\) and then choose the smooth space \(W\) arbitrarily close to the infimum for \(B\). Together with the lower bound this proves the desired iterated spectral limit.

On the core, periodic averaging gives normalized graph volume \(|\Omega_{2\delta}|\int_{\mathbb T^n}\sqrt{H^{-2}+|\nabla\phi|^2}\); the remaining collar contributes at most \(C|\Omega\setminus\Omega_{2\delta}|=O(\delta)\) after division by \(H\), by the same gradient bound. Choose \(\varepsilon=\varepsilon_H\) sufficiently small so that the normalized volume approaches \(c_n|\Omega|\), the first \(H\) spectral values lie within \(1/H\) of their respective fixed-\(H\) liminf/limsup intervals, and \(H\varepsilon_H\|\phi\|_\infty\to0\). This diagonal sequence proves (1), including the claimed sharp linear order in volume.