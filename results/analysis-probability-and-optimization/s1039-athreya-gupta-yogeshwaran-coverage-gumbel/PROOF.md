# Arbitrary fixed Hölder depths: the inhomogeneous Gumbel centering

This extends the [matched-depth Gumbel law](athreya-gupta-yogeshwaran-complex-coverage-gumbel.md) for the random complex polyhedra of [Athreya–Gupta–Yogeshwaran, Adv. Math. 2023](https://arxiv.org/pdf/2203.12444). It uses the same local Poisson cell and representative argument but allows an arbitrary fixed **positive Hölder** depth function. The minimum-intensity set need not be regular, have positive area, or possess any unique asymptotic distribution of mass. Exact critical centering then comes from a one-variable, geometry-dependent Laplace integral.

Let \(D,M,\sigma,d,f,L\) be as in the coupled matched theorem: \(D\) is bounded strongly \(\mathbb C\)-convex with \(C^{2,\alpha}\) boundary for \(\alpha>0\), \(d\ge2\), and \(f>0\) is a Hölder continuous probability density. Choose any positive Hölder \(g\) on \(M\), not necessarily the matched one. Set \(m=2d-1\), \(a(z)=c(z)f(z)g(z)^d\), \(A=\min_M a>0\), with the same AGY \(c\). At each \(z\) define the model source set \(K_z\), its normal-flux vectors \(a_z(p)\), and its convex cell \(\mathcal V_z\) exactly as in the matched theorem but using this \(g(z)\). In particular the deterministic local prefactor is
\[
 k(z)=\mathbb E[|\mathcal V_z|^{-1}]
   =\frac{f(z)^m}{m!}\int_{(\partial K_z)^m}
       |\det(a_z(p_1),\ldots,a_z(p_m))|
        \,\gamma\big(\operatorname{cone}(a_z(p_1),\ldots,a_z(p_m))\big)\,
                                \prod_{i=1}^{m}d\mathcal H^{m-1}(p_i).
\]
Here \(a_z(p)\) denotes the flux vector, not the scalar \(a(z)\). Let \(t_n\) be the unique sufficiently large solution of
\[
             n\,t_n^{m-1}\int_M k(z)e^{-a(z)t_n}\,d\sigma(z)=1 .          \tag{1}
\]
Define \(H_n\) as in the matched theorem, with the current \(g\), i.e. the smallest successful depth parameter \(T\) for depths \((T/n)^{1/d}g\).

**Theorem.** In both the Poisson-\(n\) and fixed-\(n\) sampling models,
\[
                     \mathbb P\{A(H_n-t_n)\le x\}
                               \longrightarrow e^{-e^{-x}}\qquad(x\in\mathbb R).
                                                                         \tag{2}
\]
More generally, for any thresholds \(T=T_n\sim(\log n)/A\) for which
\[
            \Lambda_n(T)=nT^{m-1}\int_M k(z)e^{-a(z)T}\,d\sigma(z)
                                      \longrightarrow \lambda\in(0,\infty),
                                                                         \tag{3}
\]
the coverage probabilities converge to \(e^{-\lambda}\).

The absolute normalization of (1) is consequential. For example, suppose \(a\) is \(C^2\) near its minimum set \(S\), which is a compact smooth submanifold without boundary of codimension \(r\) in \(M\), with positive-definite transverse Hessian \(D_\perp^2a\). This includes isolated nondegenerate minima (\(r=m\)), and can also allow finitely many disjoint minimum manifolds of the same codimension. With
\[
 q=m-1-r/2,\qquad
 C_S=(2\pi)^{r/2}\int_S\frac{k(z)}{\sqrt{\det D_\perp^2a(z)}}\,d\sigma_S(z),
\]
one has
\[
   A t_n=\log n+q\log\log n+\log(C_S A^{-q})+o(1).
                                                                         \tag{4}
\]
The Hessian and submanifold area are taken with the Riemannian metric induced by the ambient Euclidean metric on \(M\). For \(a\equiv1\), (4) gives the earlier matched law.

## Proof

**Uniform positive local prefactors.** The definition of \(\mathcal V_z\) and the deterministic inverse-volume formula depend only on the local model and do not require \(a(z)=1\). Smooth changes of variables identify all the model boundaries in each continuous local unitary frame: apply \(\xi\mapsto \sqrt{g(z)}Q_z^{-1/2}\xi\) in horizontal coordinates and the corresponding scale/shear in the last coordinate. In the determinant integral, on nonsingular normals the cone angle is continuous, and at singular normals its product with the bounded determinant tends to zero. Consequently \(k\) is continuous on \(M\), independently of the unitary frame choices. For every \(z\), the model has full dimension and nonzero extent of translations. The centroid argument gives a lower bound \(c|h|\) on the first-order uncovered-flux exponent uniformly in \(z\), by applying the model union bound to a displacement \(\varepsilon h\) and dividing by \(\varepsilon\) as it tends to zero. Hence \(\mathbb P(h\in\mathcal V_z)\le e^{-c|h|}\), uniformly. As in the matched proof the cell contains a neighborhood of zero almost surely. Therefore \(k(z)\) is positive and finite by the inverse-volume formula, and is bounded above and away from zero by compactness.

For fixed \(R,\rho>0\) let
\[
 k_{\rho,R}(z)=\mathbb E\left[\int_0^\rho
                                  e^{-u|\mathcal V_z\cap B_R|}\,du\right],
 \qquad
 k_\rho(z)=\mathbb E\left[\int_0^\rho e^{-u|\mathcal V_z|}\,du\right].
\]
The first is continuous: every finite joint inclusion probability is the exponential of a continuous boundary-flux integral in the model, so integration gives continuity of the bounded-volume moments. Uniformity then holds for the bounded exponential test (approximate it uniformly by polynomials). Moreover
\[
 0\le k_{\rho,R}(z)-k_\rho(z)
     \le \frac{\rho^2}{2}\mathbb E|\mathcal V_z\setminus B_R|
     \longrightarrow0
\]
uniformly by the exponential offset tail. Thus \(k_\rho\) is continuous, and it increases to the continuous \(k\). Dini's theorem on \(M\) gives uniform convergence for \(\rho\to\infty\).

**Representative estimate with spatial weights.** Put \(s=(T/n)^{1/d}\) and \(b_n=s^d/T^m\) (refined target-volume scale). The local matching requirement can be removed from all the geometric estimates of the matched theorem. In the anchor chart the model sets \(T_h K_z\) now have mass \(a(z)\) instead of one, and their barycenters still differ exactly by the target coordinates. As \(a(z)\) stays bounded above and below, the uniform estimates are
\[
 n\mu(R_z(s))=T a(z)+o(1),\qquad
 n\mu(R_z(s)\cup R_y(s))\ge T a(z)+cT\Delta_z(y)-o(1)
\]
for \(y\) in each needed bounded macro chart, with error \(O(Ts^\eta)=o(1)\). Here \(\mu=f\,d\sigma\), \(R_z(s)\) is the reverse source region, and \(\Delta_z\) is the scaled coordinate displacement of the matched proof. Conditional on the anchored target being uncovered, the refined hole-volume limit in \(B_R\) is still \(|\mathcal V_z\cap B_R|\): outside the conditioned anchor cap the first-order flux calculation is unchanged. For fixed \(R,\rho\), the convergence of its bounded exponential test is **uniform** in \(z\). Indeed in finitely many local frames the coefficients form a compact smooth-model family; first-order normal extrusions of a fixed finite collection of bounded offset vectors have uniform tubular Taylor remainder \(O(T^{-2})\) in the model, and the actual sets give \(o(T^{-1})\) extra normalized error uniformly. The limiting balls in the refined scaling differ from the actual symmetric-neighbor sets by a vanishing volume error uniformly. Integration of the bounded conditional joint probabilities gives uniform convergence of each fixed moment, and polynomial approximation then gives the exponential test uniformly.

Take auxiliary marks of intensity \(\rho/b_n\), uniform priorities, and the same mutual-neighborhood representatives as in the matched proof. Mecke's first formula now gives
\[
 \mathbb E N_{\rho,R,n}
  = b_n^{-1}\int_M e^{-Ta(z)}(k_{\rho,R}(z)+o(1))\,d\sigma(z),            \tag{5}
\]
with uniform \(o(1)\) for these fixed parameters. The total factor \(b_n^{-1}\int_M e^{-Ta(z)}d\sigma\) is \(O(1)\) under (3), by the positive minimum of \(k\). Each macro cell's representative probability is \(O(\rho T^m e^{-TA})=o(1)\), and their sum is bounded by the corresponding total expected empty mark count. The dependency graph remains bounded-degree. The close-pair Mecke estimate for distinct representatives, including those in the same or neighboring cells, is now at most
\[
 C\rho^2 b_n^{-1}\left(\int_M e^{-Ta(z)}\,d\sigma(z)\right)
         \int_{R/C'}^\infty e^{-cu}u^{m-1}\,du ,
\]
using the second estimate above with \(z\) as the first candidate anchor. This tends uniformly to zero as \(R\to\infty\) for fixed \(\rho\). Hence the dependency-graph bound identifies the no-mark probability, up to \(o(1)\) and an error tending to zero as \(R\to\infty\), with the exponential of minus (5). By the uniform \(R\)- and then \(\rho\)-limits of the local prefactors this probability, in the successive-limit sense, is \(e^{-\lambda}\). In particular it is unnecessary to assert a limit for the concentrating normalized spatial measure \(e^{-Ta(z)}d\sigma/\int e^{-Ta}\).

The true coverage event is contained in the no-empty-mark event. Conversely a hole at \(T+\varepsilon\) leaves a deterministic refined-volume neighborhood uncovered at \(T\), exactly as in the matched proof, because \(\inf g>0\); the chance that intensity-\(\rho/b_n\) marks miss such a neighborhood is at most \(e^{-c_\varepsilon\rho}\). Under (3), replacing \(T\) by \(T-\varepsilon\) changes the limit of \(\Lambda_n\) to \(e^{A\varepsilon}\lambda\): the bounded weights \(k(z)e^{-Ta(z)}\), normalized to total mass one, concentrate on \(a\) arbitrarily close to \(A\). This concentration follows since for each \(\delta>0\) the set \(a<A+\delta/2\) has positive area, whereas \(a\ge A+\delta\) contributes an exponentially smaller weight. Let \(\rho\to\infty\), then \(\varepsilon\downarrow0\), to prove (3) for unmarked coverage. Keeping depth fixed, the usual Poisson sandwich with means \(n\pm n^{3/4}\) has wrong-sided count error \(e^{-\Omega(\sqrt n)}\) and changes both \(T\) and the intensity exponent by \(o(1)\). Thus (3) holds in the fixed-size model as well.

Finally the logarithmic derivative in \(T\) of the left side in (1) is \((m-1)/T\) minus an \(e^{-Ta}k\)-weighted average of \(a\). It is at most \(-A/2\) for sufficiently large \(T\), giving the unique eventual root as \(n\) grows. The lower bound from every positive-area sublevel \(a<A+\delta\) and the upper bound with \(A\) show \(t_n\sim\log n/A\). The same concentration observation gives \(\Lambda_n(t_n+x/A)\to e^{-x}\), proving (2). In the Morse–Bott case, ordinary Laplace expansion in normal coordinates near \(S\) gives
\(\int k e^{-Ta}\,d\sigma\sim e^{-TA}T^{-r/2}C_S\): away from a small tubular neighborhood the contribution is exponentially small, and in the tube the quadratic transverse Taylor term, Jacobian tending to one, and uniform positive normal Hessian give the Gaussian limit by dominated convergence. Substituting into (1) yields (4).
