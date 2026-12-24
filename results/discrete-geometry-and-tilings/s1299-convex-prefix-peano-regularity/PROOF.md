# A surface-area budget bounds the Hölder exponent of convex-prefix Peano curves

**Theorem.** Suppose \(f:[0,1]\to\mathbb R^d\), \(d\ge2\), is continuous, every \(K_t=f([0,t])\) is convex, and \(K_1\) has nonempty interior. Then its modulus of continuity satisfies
\[
                 \omega_f(h)\ \ge\ c(f)\,h^{1/(d+1)}
                          \qquad(0<h<h_0(f)).
\]
In particular any Hölder exponent of \(f\) is at most \(1/(d+1)\). In the plane this gives the upper bound \(1/3\) even for the prefix-only version of the convex Peano problem; it does not reach \(1/4\).

**Primary scope.** The existence of fully convex planar Peano curves (all subintervals, and positive interior image on each nondegenerate interval when the full target has interior) is already [Paszkiewicz, *The Convex Peano Curve Does Exist*, arXiv:2407.03016 (2024), Theorem A](https://arxiv.org/pdf/2407.03016); this affirms Mihalik–Wieczorek / CFG A37. His **separate** proposed optimal regularity on printed p. 6 is possible at all Hölder exponents below \(1/4\), impossible above \(1/4\). The present upper bound is partial and needs no construction or all-subinterval convexity. The Hölder exponent \(1/d\) is attainable without convexity of footprints, e.g. by the [Hilbert construction in He–Owen (2016), Section 2](https://academic.oup.com/jrsssb/article/78/4/917/7040647). [Bochi–Milet 2014](https://arxiv.org/abs/1407.5204) construct convex smooth prefixes, not the claimed modulus bound. Focused searches did not find this local surface-budget bound in their or Paszkiewicz's scope; priority provisional. The separate companion on continuum fibers and critical variation assumes all-interval convexity.

## 1. Local cap energy estimate without smoothness

Let \(B(0,\rho)\subset K\subset L\subset B(0,R)\) be compact convex bodies in \(\mathbb R^d\). Write \(S\) for surface area. Suppose \(L\setminus K\subset B(z,r)\), where \(z\in K\) and \(0<r<\rho/8\). Then
\[
        |L|-|K|\ \le\ C_{d,\rho,R}\,
                r^{(d+1)/2}\sqrt{S(L)-S(K)}.                       \tag{1}
\]
To prove this, use \(e=z/|z|\) as vertical axis; if \(z=0\) no difference is possible. The projections of \(L\) and \(K\) to \(e^\perp\) are identical, since every new point projects into the radius-\(r\) disk about \(0\), already in the projection of the common inball. Their lower fiber endpoints are identical: in that disk the common inball gives an available height at most \(-\sqrt{\rho^2-r^2}<-r\), while any new point has height at least \(|z|-r\ge-r\); elsewhere there are no new points. Their upper fiber endpoints are concave functions \(u,v\) on the common projection, with \(v\ge u\) and \(\psi=v-u\) supported in the radius-\(r\) disk. On the radius-\(\rho/2\) disk both are uniformly Lipschitz with bound depending only on \(\rho,R\), by their range \([-R,R]\), concavity, and the larger included projection disk of radius \(\rho\). For instance directional one-sided slopes in the central disk are bounded by comparing the two farther points along that direction up to distance \(\rho/4\).

Every boundary portion other than the graph of the upper endpoint over the radius-\(\rho/2\) disk is unchanged, including the bottom and all side portions (outside the disk all fibers are equal, and inside it the changed heights are only at the top). The area formula and Fubini therefore give, over the central disk,
\[
    S(L)-S(K)=\int[\Phi(\nabla v)-\Phi(\nabla u)],\qquad
    |L|-|K|=\int\psi,\qquad \Phi(p)=\sqrt{1+|p|^2}.
\]
On the bounded gradient range \(\Phi\) is uniformly strictly convex. The cross term in its quadratic supporting inequality is nonnegative:
\[
                     \int \nabla\Phi(\nabla u)\cdot\nabla\psi\ge0 .
\]
For smooth concave \(u\), this follows by integration by parts: \(\psi\ge0\) is compactly supported in the disk and
\(\operatorname{div}(\nabla\Phi(\nabla u))=\operatorname{tr}(D^2\Phi(\nabla u)D^2u)\le0\).
For general \(u\), convolve it in a slightly smaller disk that still contains the support of \(\psi\). Mollification preserves concavity and the local gradient bound; a.e. convergence of gradients and dominated convergence give the signed inequality. Thus \(S(L)-S(K)\ge c_{\rho,R}\|\nabla\psi\|_2^2\). On the \((d-1)\)-dimensional radius-\(r\) support of \(\psi\), Cauchy–Schwarz and the zero-extension Poincaré bound give
\(\int\psi\le C_d r^{(d-1)/2}\|\psi\|_2\le C_d r^{(d+1)/2}\|\nabla\psi\|_2\). This proves (1).

## 2. Sum the cap estimates along time

The prefix bodies are nested and Hausdorff continuous, and volume varies continuously from zero to a positive value. Choose fixed \(0<t_0<t_1\le1\) with \(0<|K_{t_0}|<|K_{t_1}|\). They all contain one inball of \(K_{t_0}\) and lie in one fixed outer ball with the same center (translate it to \(0\)). Partition \([t_0,t_1]\) into \(N\) equal steps of length \(h=(t_1-t_0)/N\). On one step from \(t_i\) to \(t_{i+1}\), every new point is an image at a time in that step and hence belongs to the closed ball of radius \(r=\omega_f(h)\) about \(z=f(t_i)\in K_{t_i}\). The proof of (1) is unchanged for closed balls. For all sufficiently large \(N\), the modulus is below \(\rho/8\). Sum (1) and use Cauchy–Schwarz and the telescoping surface increment:
\[
  0<|K_{t_1}|-|K_{t_0}|
       \ \le\ C r^{(d+1)/2}
          \sqrt{N\,[S(K_{t_1})-S(K_{t_0})]}.
\]
The bracket is finite and must be positive by this same inequality. Thus \(r\ge c N^{-1/(d+1)}\) along these meshes, and monotonicity of the modulus yields the same bound at every sufficiently small scale (use \(N=\lceil(t_1-t_0)/h\rceil\)). The proof uses only convex **prefix** footprints.
