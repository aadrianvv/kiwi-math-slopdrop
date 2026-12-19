# The \( (2d-2)\log\log n\) coverage window for optimally weighted complex cuts

This is a refinement of the sharp coverage threshold underlying [Athreya–Gupta–Yogeshwaran (Adv. Math. 2023), Conjecture 1.1 and Proposition 2.6](https://arxiv.org/pdf/2203.12444#page=8). It concerns homogeneous leading coverage intensity with Hölder geometric data. The probability orders below are two-sided bounds, not an identification of a Gumbel limit.

Let \(D\subset\mathbb C^d\), \(d\ge2\), be bounded strongly \(\mathbb C\)-convex in the sense of that paper, with \(C^{2,\alpha}\) boundary for some \(0<\alpha\le1\). On \(M=\partial D\) use the positive Hölder probability density \(f\) with respect to surface measure \(\sigma\), and set
\[
 c(z)=\frac{h_d\kappa_{2d-2}}{(16\nu_D(z))^{1/2}},\qquad
 g(z)=[c(z)f(z)]^{-1/d},
\]
where \(h_d=2\int_0^{\pi/2}\cos^d\theta\,d\theta\) and \(\nu_D\) is the complex-restricted curvature. In particular \(g\) is positive and Hölder. For a sequence \(t_n\sim a\log n\), \(a>0\) fixed, put \(s_n=(t_n/n)^{1/d}\) and use depth \(s_n g(w)\) at each source point \(w\). Let \(P_n\) be the induced polyhedron in either the intensity-\(n f\,d\sigma\) Poisson model or the size-\(n\) independent model.

**Theorem.** With \(R_n= n t_n^{\,2d-2} e^{-t_n}\), there are constants \(0<c_0<C_0<\infty\), independent of \(n\), such that
\[
             e^{-C_0 R_n}\ \le\ \mathbb P(P_n\subset D)\
                          \le\ e^{-c_0 R_n}                 \tag{1}
\]
for all sufficiently large \(n\). In particular at
\(t_n=\log n+(2d-2)\log\log n+x\), with \(x\) fixed, the coverage probabilities have liminf at least \(\exp(-C_0e^{-x})\) and limsup at most \(\exp(-c_0 e^{-x})\), with constants uniform in fixed \(x\). The centered coverage threshold is tight at this scale. For \(a>1\), where \(R_n\to0\), the noncontainment probability is \(\Theta(R_n)\).

## 1. Uniform moving-target model

Use the authors' kernel \(L(y,w)=\ell_w(w-y)\) with normalized complex derivative \(\ell_w\). Containment is equivalent to coverage of \(M\) by the closed caps \(|L(y,w)|\le s g(w)\) (their Lemma 3.14). We use \(|y-w|^2\le C|L(y,w)|\) on \(M\times M\) (their strong \(\mathbb C\)-convexity estimate (2.2)). The symmetric quasimetric
\(d_0(y,w)=\max(|L(y,w)|^{1/2},|L(w,y)|^{1/2})\)
has ball areas comparable to \(r^{2d}\) at small radius \(r\); this follows either from their forward cap estimate and quasi-symmetry, or from the local model below. In particular maximal \(r\)-separated sets cover at radius \(r\) and have cardinality comparable to \(r^{-2d}\), by the upper area bound for covering balls and disjointness of balls of a sufficiently smaller multiple of \(r\).

Here is a local model for all moving targets and sources in a scaled box, not just for a fixed center. At an anchor \(z\), translate and take unitary coordinates with inner normal \(i e_d\). The boundary is the graph \(x_d+iF_z(\xi,x_d)\), with \(F_z(0)=0,\nabla F_z(0)=0\), where \(\xi\in\mathbb C^{d-1}\). The horizontal quadratic part \(Q_z(\xi)\) is positive definite, and its real matrix determinant is \(16\nu_D(z)\) in the paper's convention (Definition B.3, expanding the two normal rows and columns). Write \(\Phi_{z,s}(u,t)=(\sqrt s\,u,\ s t+i F_z(\sqrt s\,u,s t))\). There is some uniform \(\epsilon>0\) such that, for bounded \((u,t),(v,y)\),
\[
 \frac{L(\Phi_{z,s}(u,t),\Phi_{z,s}(v,y))}{s}
       = Q_z(v-u)+i\{y-t+B_z(v,v-u)\}+O(s^\epsilon),          \tag{2}
\]
where \(B_z\) is a real bilinear form. Indeed take defining function \(F_z-y_d\). The doubled complex derivative numerator is
\[
  2\sum_{j<d}(\partial_{\xi_j}F_z)(\xi_j^{\,\rm source}-\xi_j^{\,\rm target})
   +(F_{z,x}+i)\big[x_{\rm source}-x_{\rm target}
                               +i(F_{\rm source}-F_{\rm target})\big].
\]
The real leading term after division by \(s\) is
\(\nabla Q_z(v)\cdot(v-u)-Q_z(v)+Q_z(u)=Q_z(v-u)\); the imaginary part of the horizontal derivative term is \(B_z(v,v-u)\). The doubled normalization is \(1+O(s)\), and \(C^{2,\alpha}\) gives (2) with \(\epsilon=\alpha/2\) for the kernel. The source density in these coordinates is \(s^d[f(z)+O(s^\epsilon)]\,dv\,dy\), and \(g(\Phi_{z,s}(v,y))=g(z)+O(s^\epsilon)\), after reducing \(\epsilon\) if necessary for the density's Hölder exponent. All estimates are uniform by compactness.

For any target in a fixed bounded scaled box, its actual reverse source region is contained in a larger fixed scaled box. In fact (2.2) first puts it within \(O(\sqrt s)\) of the target in Euclidean distance. Then the imaginary part of the kernel shows the source's real last coordinate is \(O(s)\) from the anchor: in the unscaled formula it differs from \(x_{\rm source}-x_{\rm target}\) by \(O(s)\) on that initial Euclidean box. The model set from (2) is also in a fixed box by positivity of \(Q_z\) and boundedness of \(B_z\).

Thus after factoring \(s^d\), the actual reverse source region of \((u,t)\) differs in mass by \(O(s^\epsilon)\), even in symmetric difference, from the model with constant density \(f(z)\),
\[
 E_{u,t}=\{(v,y): Q_z(v-u)^2+[y-t+B_z(v,v-u)]^2\le g(z)^2\}.            \tag{3}
\]
The error follows by squeezing in levels \(g(z)\pm C s^\epsilon\) and using the model level-shell volume \(O(s^\epsilon)\), since the latter volumes are constants times level to power \(d\). In fact with \(\zeta=v-u\), change the vertical coordinate to \(y-t+B_z(u,\zeta)+B_z(\zeta,\zeta)\); its Jacobian is one. The resulting volume is \(c(z)g(z)^d\), so every \(E_{u,t}\) has mass exactly 1 under density \(f(z)\).

A useful quantitative fact is
\[
 \mu_z(E_{u,t}\cup E_{u',t'})
       \ge 1+c_1|(u,t)-(u',t')|,\qquad d\mu_z=f(z)\,dv\,dy,             \tag{4}
\]
uniformly on the fixed target boxes. The horizontal centroid of (3) is \(u\). Its vertical centroid is \(t\) minus an anchor-dependent constant: the linear \(B_z(u,\zeta)\) averages to zero by \(\zeta\mapsto-\zeta\), and the quadratic \(B_z(\zeta,\zeta)\) average is independent of the target. Thus the centroid difference is exactly the difference of the target parameters. As both unit-mass sets are in a fixed bounded box, their symmetric-difference mass is at least a constant times the centroid displacement. The union mass is 1 plus half that difference. Equations (3)–(4) hold for the actual masses after factoring \(s^d\), with absolute errors \(O(s^\epsilon)\).

## 2. Sufficient net events: the lower bound on coverage probability

Take \(s=s_n,\ T=t_n\). Use \(O(s^{-d})\) coarse anchors covering the boundary at quasimetric radius \(\sqrt s\). The corresponding quasimetric ball lies in a fixed scaled coordinate box: \(|y-z|=O(\sqrt s)\) by the quadratic estimate, and \(|L(y,z)|\le s\) controls the anchor chart's \(x_d\) by \(s\). In each such box take a grid of mesh \(1/T\) in the \(2d-1\) real coordinates \((u,t)\); every grid point corresponds to an actual boundary point. There are \(O(s^{-d}T^{2d-1})=O(nT^{2d-2})\) target sites in total.

A source of a grid target \(y'\) covers everything in its grid box if its depth test at \(y'\) is tightened by \(C_2 s/T\), with one uniform sufficiently large \(C_2\). Indeed neighboring targets \(y,y'\) differ by \(O(\sqrt s/T)\) in Euclidean distance, and their projections onto the complex normal at the anchor differ by \(O(s/T)\) since their last real coordinates differ by \(O(s/T)\) and the graph slope is \(O(\sqrt s)\). The source is within \(O(\sqrt s)\) of the anchor by the kernel's quadratic estimate. Replacing the source's normal by the anchor's thus adds at most \(O(s/T)\) to the kernel difference. This proves the claimed tightening.

The mass of a tightened source region is \(s^d[1+O(T^{-1}+s^\epsilon)]\) by (2)–(3) and the model shell bound, so the mean number of Poisson sources in it is \(T+O(1)\). Here \(T s^\epsilon=o(1)\). The chance of an empty tightened region is \(O(e^{-T})\). The finite family of hit events is positively associated, by partition into membership cells and association of independent Poisson counts. Therefore the probability of hitting them all is at least \((1-C e^{-T})^{C n T^{2d-2}}\ge e^{-C' R_n}\) for all large \(n\). Hitting them all suffices for coverage, proving the lower bound in (1).

## 3. Independent blocks: the upper bound on coverage probability

Choose \(\Omega(s^{-d})\) coarse anchors separated at quasimetric radius \(R\sqrt s\), where \(R\) is a sufficiently large fixed constant. At each anchor choose grid targets in a fixed nontrivial scaled box, at mesh \(1/T\), for \(\Theta(T^{2d-1})\) grid points per block. All their actual reverse source regions stay within a fixed \(d_0\)-radius multiple of \(\sqrt s\) of their anchor. Indeed \(|L|\) between any such target and the anchor is \(O(s)\) in both directions by the graph and (2), and the sources are within \(C\sqrt s\) in quasimetric distance of the targets by their covering test, quasi-symmetry and the bounded \(g\). With \(R\) large this makes the source regions of different blocks disjoint.

Within a block the probability that a given target is uncovered is \(e^{-T+o(1)}\). For two distinct grid sites at integer-grid displacement \(j\in\mathbb Z^{2d-1}\), (4) and its uniform error give a joint void probability at most \(C e^{-T}e^{-c_1|j|}\). If \(W\) counts uncovered grid targets in this block and \(M_T\asymp T^{2d-1}\) is the number of grid sites, then
\[
 \mathbb E W\asymp M_T e^{-T},\qquad
 \mathbb E W^2\le C M_T e^{-T}
\]
because \(\sum_{j\in\mathbb Z^{2d-1}} e^{-c_1|j|}<\infty\). Thus \(\mathbb P(W>0)\ge c M_T e^{-T}\). These block events are independent for Poisson input. Full coverage requires no block hole and hence has probability at most \(\exp(-c s^{-d} T^{2d-1}e^{-T})=\exp(-c R_n)\), as claimed.

## 4. Fixed sample count

At the same deterministic depth \(s_ng\), apply the Poisson proof with means \(n(1\pm n^{-\eta})\), where \(0<\eta<\min(a,1)/2\). The means \(T\) in the source regions become \(T+o(1)\), so (1) holds with the same orders. Poisson count tails cost \(\exp(-c n^{1-2\eta})\). Monotonicity in the number of sources then sandwiches the size-\(n\) coverage probability, up to these errors, between the two Poisson probabilities. The errors are negligible relative to \(e^{-C R_n}\) because \(R_n=n^{1-a+o(1)}\), and also relative to \(R_n\) if \(R_n\to0\). Absorbing them into a fixed change of \(c_0,C_0\) proves (1) in the binomial model.

Finally for \(T=\log n+(2d-2)\log\log n+x\) one has \(R_n\to e^{-x}\). The bounds are uniform for e.g. \(T/\log n\in[1/2,2]\) in the Poisson model and for \(T/\log n\) in a fixed sufficiently small neighborhood of 1 in the transfer; hence the same constants give the asserted window bounds. Monotonicity in depth gives tightness of the centered minimal covering depth parameter. Nothing here identifies an exact limiting distribution within that window.
