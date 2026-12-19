# Arbitrary convex windows and the exact simplex scan constant

**Research draft, 19 December 2026.** This is an extension of the [growing-sparse scan theorem](./aldous-growing-sparse-cluster-scan-exact-clump-law.md) for [Aldous, H1/H3](https://www.stat.berkeley.edu/~aldous/Book2/book.pdf#page=159), which proves a joint Poisson clump law for centrally symmetric windows. The proof of the array limit, overlap estimates, and mesh approximations in that note already works for arbitrary convex windows. The missing ingredient was the inverse lattice-count limit when the local cell is not the zero cell of a stationary hyperplane mosaic. Here we resolve it and compute the constants and volume marks exactly for any simplex. This is the same scan problem, not another closure.

## 1. Statement

Let \(B\) be any fixed compact convex body with interior in fixed dimension \(d\ge2\), without a symmetry assumption. Under the Poisson or iid fixed-count hypotheses of the main scan theorem, on the unit torus or with windows contained in the unit cube, let \(k\to\infty\), \(r\to0\), \(\mu=n|B|r^d=o(k)\) and \((k/r)^d\Pr(\operatorname{Poi}(\mu)\ge k)\to s\in(0,\infty)\). As there let \(S_n\) be the set of occupied centers.

Put \(\nu(du)=S_B(-du)/|B|\), the reflected and normalized surface area measure. If \((u_i,h_i)\) is Poisson with intensity \(\nu(du)\,dh\) on \(S^{d-1}\times[0,\infty)\), define
\[
  C=\bigcap_i\{z:u_i\cdot z\le h_i\},\qquad
  \chi_B=\mathbb E|C|^{-1},\qquad
  Q_B(dv)=\chi_B^{-1}v^{-1}\Pr(|C|\in dv).
\]
Then \(0<\chi_B<\infty\), and
\[
 \Pr(S_n=\varnothing)\to e^{-s\chi_B},\qquad
 (k/r)^d|S_n|\ \Rightarrow\ \sum_{j=1}^N V_j,\quad
 N\sim\operatorname{Poi}(s\chi_B),\quad V_j\stackrel{\rm iid}{\sim} Q_B,
 \tag{1}
\]
with independent marks. For \(B\) centrally symmetric these are exactly the previous determinant intensity and stationary typical-cell volumes. For a simplex \(B\) they are
\[
       \boxed{\quad\chi_B=\frac{d^d}{d!\,|B|},\qquad
        V_j\ \stackrel{\mathrm d}=\ |B|(E/d)^d,\quad E\sim\operatorname{Exp}(1).\quad}
        \tag{2}
\]
In particular a planar triangular window of area \(A\) has \(\chi_B=2/A\) and clump area mark \(A(E/2)^2\).

## 2. Directed cell and a dominating stationary zero cell

At a fixed occupied test center, the main proof's relative-coordinate calculation is unchanged through its finite-translation first variation. Specifically the conditional joint membership probability for any finite list of relative centers \(z_j\) tends to
\[
 \exp\left[-\frac1{|B|}\int\max(0,\max_j[-u\cdot z_j])\,S_B(du)\right].
\]
This is the joint membership law of \(C\) as displayed, now **without** replacing the normal measure by an even measure. The even replacement would be incorrect for a nonsymmetric window. The ball-inclusion comparison for inflating the radius is still valid after translating \(B\) to contain an interior ball about zero; shifts in the location of that fixed center do not change the homogeneous scan.

The support of \(\nu\) positively spans \(\mathbb R^d\): its centroid integral is zero by the divergence theorem, so confinement to any closed halfsphere would force confinement to the corresponding equator, which is impossible since the projected area of the full-dimensional body in that direction is positive. Thus take finitely many sufficiently small directional neighborhoods of support vectors that positively span, and in each use its first Poisson halfspace. They bound \(C\) in a finite random ball. Also the first distance over all normals is positive almost surely, so \(C\) contains a ball about \(0\).

On the same probability space, supplement its halfspace process by an independent reflected copy of normal intensity \(\nu(-du)\,dh\). Their intersection \(D\) is contained in \(C\). It is the ordinary zero cell of the stationary hyperplane mosaic obtained by pushing forward \(\nu(du)\,dh\) for **signed** \(h\in\mathbb R\): its positive half supplies \(C\), and rewriting the negative half with outward normal flips \(u\). This stationary mosaic has finite cell intensity \(\lambda_D\) by the minimum-height vertex argument of the main proof. Continuous mass transport, distributing one unit per cell with density \(1/(\text{cell volume})\) and sending it to the cell's representative, gives \(\mathbb E|D|^{-1}=\lambda_D\).

For each \(a>0\) put \(N_a(A)=\#(a\mathbb Z^d\cap A)\) for either cell \(A=C,D\). The lattice-to-cell mass transport of the main proof gives \(a^{-d}\mathbb E[1/N_a(D)]\to\lambda_D\) as \(a\downarrow0\): it is the intensity of cells hit by a random shifted grid, and each cell containing an interior ball is eventually hit for every shift. Also \(a^dN_a(D)\to|D|\) almost surely by Riemann sums. Nonnegative random variables converging almost surely with convergence of means converge in \(L^1\), so the inverse counts \((a^dN_a(D))^{-1}\) are uniformly integrable along every \(a\downarrow0\). Since \(D\subset C\), they dominate the inverse counts for \(C\). And \(a^dN_a(C)\to|C|\) almost surely. Therefore for \(f\equiv1\) and for \(f(v)=1-e^{-\zeta v}\),
\[
  a^{-d}\mathbb E\left[\frac{f(a^dN_a(C))}{N_a(C)}\right]
             \longrightarrow \mathbb E\frac{f(|C|)}{|C|}.
 \tag{3}
\]
This also proves \(0<\chi_B\le\lambda_D<\infty\). Substitute (3) for the stationary identification at the fine-grid step of the main proof. The pair bound, Poisson marked grid law, continuum sandwich, boundary deletion and same-radius de-Poissonization remain unchanged. In the retained-point Laplace exponent (3) is exactly \(\chi_B\int f\,dQ_B\), giving (1).

## 3. Simplex calculation

For a simplex, write \(u_0,\ldots,u_d\) for the outward facet normals of the reflected simplex \(-B\), \(A_i\) for its face areas, and \(b_i=h_{-B}(u_i)\). The first offsets \(h_i\) of the directed halfspaces in these directions are independent exponentials of rates \(A_i/|B|\); all later offsets in a direction are redundant. The normals span, and \(\sum_i A_i u_i=0\) is their unique linear relation up to scalar. Moreover \(\sum_i A_i b_i=d|B|\). Thus the prescribed support numbers \(h_i\) are the support numbers of a unique translate of \(t(-B)\), with \(t=\sum_i A_i h_i/(d|B|)>0\): subtracting \(t(b_i)_i\) gives a vector in the image of the translation map \(x\mapsto(u_i\cdot x)_i\). Hence \(C\) is that translated simplex,
\[
 t=\frac1d T,\qquad T\sim\operatorname{Gamma}(d+1,1),\qquad |C|=|B|(T/d)^d.
\]
We have \(\mathbb ET^{-d}=1/d!\), and reweighting the gamma density by \(T^{-d}\) and normalizing gives an exponential density. Formula (2) follows. This illustrates why nonsymmetric windows cannot in general be substituted into the symmetric determinant formula.
