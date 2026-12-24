# Exact upper-tail constants for halfsphere hulls and isotropic hyperplane zero cells

This is a distributional companion to the [halfsphere envelope](barany-hug-reitzner-schneider-halfsphere-hausdorff-envelopes.md) and [two-sided upper-tail](barany-hug-reitzner-schneider-halfsphere-sharp-upper-tail.md) theorems answering the envelope gaps of [Bárány–Hug–Reitzner–Schneider (2016), Theorems 8.4–8.7](https://arxiv.org/pdf/1505.04672#page=16). In fixed dimension \(d\ge2\), for the Hausdorff error \(D_n\) of the spherical convex hull of \(n\) uniform halfsphere points and the analogous Poisson error \(D(t)\) at mean \(t\), we have
\[
\begin{split}
 \Pr(D_n>\delta)&\sim \frac{2^{2-d}}{(d-1)!}(n\delta)^{d-1}(1-\delta/\pi)^n,\\
 \Pr(D(t)>\delta)&\sim \frac{2^{2-d}}{(d-1)!}(t\delta)^{d-1}e^{-t\delta/\pi},
\end{split}                                                     \tag{1}
\]
along every sequence with \(\delta\to0\) and \(n\delta\to\infty\), respectively \(t\delta\to\infty\). The exact binomial void factor matters even when \(n\delta^2\) is not small.

More generally let \(Z=\bigcap_{(u,b)}\{y:u\cdot y\le b\}\), where the points \((u,b)\) form a Poisson process of intensity \(\lambda\,\sigma(du)\,db\) on \(\mathbb S^{d-1}\times(0,\infty)\), \(\sigma\) uniform probability and \(\lambda>0\). Write \(R_0=\sup_{y\in Z}|y|\) for the circumradius **centered at the origin**, and \(a=\lambda\,\mathbb E(U\cdot e)_+\) for any unit \(e\). Then
\[
              \Pr(R_0>r)\sim
        \frac{2^{2-d}}{(d-1)!}(\pi a r)^{d-1}e^{-ar}.             \tag{2}
\]
The weak zero-cell limit of the halfsphere model is already a consequence of [Kabluchko–Marynych–Temesvari–Thäle (2019), Theorem 2.1](https://arxiv.org/abs/1801.08008); that does not transfer diverging-tail equivalents. [Calka (2002), DOI 10.1239/aap/1037990949](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/distributions-of-the-smallest-disks-containing-the-poissonvoronoi-typical-cell-and-the-crofton-cell-in-the-plane/D2C529E153C403C6D3E3CA3BAB130509) gave the full planar zero-cell radius distribution, so (2) in \(d=2\) is not offered as a new distribution result. [Hug–Schneider, *Poisson Hyperplane Tessellations*, Theorem 6.1.2 and Notes to §6.1](https://link.springer.com/book/10.1007/978-3-031-54104-9) give a general exponential upper bound and record Calka's planar formula; neither is an exact all-dimensional tail equivalent.

## 1. Radial-maximum count

In the two halfsphere models let \(s=n\) or \(s=t\) and intersect the halfspaces \(U_i\cdot y\le sT_i\), with \(T=\tan(\text{latitude})\) as in the envelope proof. Write \(R\) for the supremum of \(|y|\) over this polar polyhedron, \(+\infty\) if unbounded. The cap criterion says \(D>\delta\) exactly when \(R>r=s\tan\delta\) for \(0<\delta<\pi/2\). The independent direction \(U_i\) is uniform and \(T_i\) has continuous density \(f(0)=\lambda_d=2|\mathbb S^{d-1}|/|\mathbb S^d|\) at zero. The probability for one sample point to exclude a fixed \(y=\rho e\) is \(p_s(\rho)=\arctan(\rho/s)/\pi\), by the spherical lune area. Thus the fixed-point inclusion probabilities are
\[
 S(\rho)=e^{-a\rho}\quad\text{for }Z,\qquad
 S_s(\rho)=(1-p_s(\rho))^s\quad\text{or}\quad e^{-s p_s(\rho)}
\]
for the binomial or spherical Poisson models. In the last two cases \(a=1/\pi=\lambda_d\,\mathbb E(U\cdot e)_+\). Denote the relevant expression in all cases by \(S(\rho)\).

The polyhedron has the origin in its interior almost surely and is a.s. simple at every vertex: only finitely many offsets meet each fixed ball, and reducing to nonzero determinants and no \(d+1\) simultaneous equalities uses the absolutely continuous directions and offsets, then a countable union. The zero cell is bounded a.s., for instance by choosing one finite-offset point in each of finitely many regularly placed angular neighborhoods whose directions positively span \(\mathbb R^d\). At any global farthest point \(y\ne0\) of a bounded polyhedron, strict convexity of \(|\cdot|^2\) forces \(y\) to be a vertex. Write \(e_y=y/|y|\). Its radial direction belongs to the interior of the normal cone \(C_y\), the positive hull of its active normals: a nonzero feasible tangent with \(e_y\cdot v\ge0\) would make \(|y+h v|^2>|y|^2\) for small \(h>0\). A vertex with \(e_y\in\operatorname{int}C_y\) will be called a radial maximum. Call it \(\epsilon\)-good if \(e_y+\epsilon B^d\subset C_y\).

For \(e\) fixed, put
\[
 J_\epsilon=\mathbb E\big[|\det(U_1,\ldots,U_d)|
  1\{U_i\cdot e>0\ \forall i,\ e+\epsilon B^d\subset
      \operatorname{pos}(U_1,\ldots,U_d)\}\big],\qquad
 J=\lim_{\epsilon\downarrow0}J_\epsilon.                          \tag{3}
\]
Here the \(U_i\) are iid uniform, and \(J\) uses the indicator of \(e\) in the interior positive hull. For fixed \(\eta>0\), let \(N_\epsilon\) and \(N\) count the good and all radial maxima, respectively, in \(r<|y|\le(1+\eta)r\). Mecke's identity (or the binomial tuple formula) over the unordered \(d\) active planes yields, with \(\lambda=\lambda_d\) in the spherical cases,
\[
 \frac{\mathbb EN_\epsilon}{r^{d-1}S(r)}
             \longrightarrow
        \frac{|\mathbb S^{d-1}|\lambda^d J_\epsilon}{d!\,a},
 \qquad
 \frac{\mathbb EN}{r^{d-1}S(r)}
             \longrightarrow
        \frac{|\mathbb S^{d-1}|\lambda^d J}{d!\,a}.                \tag{4}
\]
Indeed, for fixed independent normals the map \(y\mapsto (U_i\cdot y)_{i=1}^d\) has Jacobian \(|\det(U_1,\ldots,U_d)|\), and positive offsets require all \(U_i\cdot y>0\). The intersection is a vertex of the surviving polyhedron exactly when no other point excludes \(y\), up to a null extra-plane equality. In the zero cell the offset-density factors are \(\lambda^d\) and the void factor is \(S(\rho)\). In the finite Poisson case the factors are \(\prod_i f((\rho/s)U_i\cdot e_y)\), and in the binomial case these are also multiplied by \((s)_d/s^d\) (where \((s)_d=s(s-1)\cdots(s-d+1)\)); the latter void factor is \(S(\rho)(1-p_s(\rho))^{-d}\). In the spherical regime \(\rho/s\le(1+\eta)r/s\to0\), so the density factors and the binomial adjustments converge uniformly to the stated constants. Integration in polar coordinates reduces to \(\int_r^{(1+\eta)r}\rho^{d-1}S(\rho)\,d\rho\). For fixed \(\eta>0\), \(-(\log S)'(\rho)\to a\) uniformly on this shell, trivially in the zero cell and directly by differentiation in the spherical cases. With \(\rho=r+h\), exponential domination and \((1+h/r)^{d-1}\to1\) give the factor \(1/a\) in (4).

## 2. Close maxima do not lead to double counting

For two distinct radial maxima \(y,z\) in the same realized polyhedron, write \(\Delta=z-y\). If \(y\) is \(\epsilon\)-good, the support property throughout \(e_y+\epsilon B^d\) gives \(e_y\cdot\Delta\le-\epsilon|\Delta|\); the support at \(z\) gives \(z\cdot\Delta\ge0\). Hence
\[
                    |\Delta|^2\ge\epsilon|y|\,|\Delta|.
\]
Fix \(0<\epsilon<1/2\) and choose \(\eta=\epsilon/4\). Two good maxima in the shell \(r<|y|\le(1+\eta)r\) have distinct unit directions separated by at least \((\epsilon-\eta)/(1+\eta)\), by the triangle inequality after radial normalization. Thus \(N_\epsilon\le M_\epsilon<\infty\) deterministically by spherical packing. Since the origin is in the polyhedron, the two points in those directions at exactly radius \(r\) then survive as well.

For separated directions \(u,v\) the exclusion sets at radius \(r\) have union intensity at least \(ar+c_\epsilon r\) in the zero cell and at least \(p_s(r)+c_\epsilon r/s\) in the *unscaled one-point probability measure* in the finite models. In fact their difference is controlled below by a constant times \(r|u-v|\), or \((r/s)|u-v|\) respectively, by integrating the difference of the positive support values: antipodal symmetry gives \(\mathbb E|(U\cdot u)_+-(U\cdot v)_+|=\tfrac12\mathbb E|U\cdot(u-v)|\), and the offset density is bounded below near zero in the finite cases. Replacing the two directions by a fixed angular net of sufficiently small mesh depending on \(\epsilon\), trim the two exclusion thresholds by that mesh in the scalar product. The trimmed sets are contained in the original exclusions, and lose at most a controllably small constant times \(r\) or \(r/s\), by the upper density bound. A finite union bound therefore gives
\[
             \Pr(N_\epsilon\ge2)\le C_\epsilon S(r)e^{-c_\epsilon r}.
                                                                    \tag{5}
\]
The analogous one-net argument at radius \((1+\eta)r\) gives \(\Pr(R>(1+\eta)r)\le C_\epsilon S(r)e^{-c_\epsilon r}\): the untrimmed mass increment from \(r\) is \(\ge c_\epsilon r\) or \(\ge c_\epsilon r/s\), and choose the mesh small enough to preserve half this increment. For binomial void probabilities, \((1-p-q)^s/(1-p)^s\le e^{-s q}\), so none of these bounds use a Poisson replacement for the exact binomial void factor.

Every farthest point, when \(R\) belongs to this shell, is among the counted radial maxima. Consequently
\[
 \mathbb EN_\epsilon-M_\epsilon\Pr(N_\epsilon\ge2)
 \ \le\ \Pr(R>r)\ \le\ \mathbb EN+\Pr(R>(1+\eta)r).
\]
Using (4)–(5), then \(\epsilon\downarrow0\) with \(J_\epsilon\uparrow J\), gives the exact common equivalent \(r^{d-1}S(r)|\mathbb S^{d-1}|\lambda^d J/(d!a)\).

## 3. Evaluation of the angular integral

Write \(U_i=(V_i,h_i)\) relative to \(e^\perp\oplus\mathbb Re\), and condition on all \(h_i>0\). Almost surely the \(d\) tangential vectors \(V_i\) have rank \(d-1\) and each \((d-1)\)-minor is nonzero. The event \(e\in\operatorname{int}\operatorname{pos}(U_i)\) is precisely that the unique dependence of the \(V_i\)'s has all coefficients of one sign after an overall sign choice. On that event the determinant expanded by its last row has all terms of the same sign, so its absolute value is \(\sum_i h_i|\det(V_j:j\ne i)|\). Under independent tangential sign flips \(V_i\mapsto\pm V_i\) the law is unchanged conditional on the heights; the absolute minors are unchanged, and exactly two of the \(2^d\) choices give that one-sign dependence. The indicator can therefore be averaged out at cost \(2^{1-d}\) on the latter sum. If \(m_d=\mathbb E(U\cdot e)_+\) and \(Q_d=\mathbb E|\det(V_1,\ldots,V_{d-1})|\) with unconditioned projections, this proves
\[
                         J=d\,2^{2-2d}m_d Q_d.                    \tag{6}
\]
Indeed for a chosen term, \(h_i1_{\{h_i>0\}}\) contributes \(m_d\); for the other \(d-1\) vectors the independent signs of their heights give \(2^{1-d}\).

Project independent standard \(d\)-dimensional Gaussian columns onto \(e^\perp\); their lengths separate from their uniform \(d\)-dimensional directions. On the other hand their projected absolute determinant has expectation \(\prod_{j=1}^{d-1}\mathbb E\chi_j\) by successive orthogonalization in \(e^\perp\). Writing \(\chi_j\) for the Euclidean length of \(j\) independent standard real Gaussians gives
\[
 m_d=\frac{\Gamma(d/2)}{2\sqrt\pi\,\Gamma((d+1)/2)},\qquad
 Q_d=\frac{\prod_{j=1}^{d-1}\mathbb E\chi_j}{(\mathbb E\chi_d)^{d-1}}
     =\frac{\Gamma(d/2)}{\sqrt\pi}\,(2\sqrt\pi m_d)^{d-1}.
\]
Substitution into (6), with \(a=\lambda m_d\), yields
\[
             \frac{|\mathbb S^{d-1}|\lambda^dJ}{d!\,a}
             =\frac{2^{2-d}}{(d-1)!}(\pi a)^{d-1}.
\]
This proves (2). In the spherical regimes \(r=s\tan\delta\sim s\delta\), \(S(r)\) is the displayed exact lune void factor, and \(a=1/\pi\), proving (1).
