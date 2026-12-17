# Sharp local Banach–Mazur stability exponent for every product of cross-polytopes

Research addendum, 17 December 2026. The [existing product theorem](slicing-cross-products.md) proves local maximality and stationary isolation, with a local estimate in terms of the containing polytope. This addendum gives the sharp intrinsic Banach–Mazur exponent for the same bodies.

Let \(R=\prod_{i=1}^k R_{d_i}\) be a product of crosses of total dimension \(n=\sum d_i\ge2\), allowing interval factors. Put each cross in isotropic covariance-\(I\) normalization \(\alpha_d^{1/2}B_1^d\), \(\alpha_d=(d+1)(d+2)/2\); hence \(\operatorname{Cov}(R)=I\). Then for all sufficiently Banach–Mazur-close origin-symmetric \(K\),
\[
 2n\log(L_R/L_K)\ \ge\ c_R\bigl(d_{\rm BM}(K,R)-1\bigr)^n. \tag{1}
\]
The exponent \(n\) is sharp, even within polytopes obtained by truncating one antipodal pair of vertices of \(R\).

## Existing estimate implies the intrinsic power

In the normalization from the referenced proof, \(K\subseteq P\), \(d_H(P,R)\le C_R\epsilon\) with \(\epsilon\) the norm of the normalized plane motion, and
\[
 2n\log(L_R/L_K)\ge c_1\epsilon^2+c_2 E_{\pi_P}g,
 \qquad g=\|\cdot\|_K-1\ \hbox{ on }\partial P.
\]
Here \(\pi_P\) is normalized cone measure. Since \(0\le g\le o(1)\), radial integration gives \(|P\setminus K|/|P|=E_{\pi_P}[1-(1+g)^{-n}]\asymp_n E_{\pi_P}g\). If \(\eta=d_H(K,P)\), choose a unit direction with support gap \(\eta\), and a point \(p\in P\) attaining the higher support. The affine copy of a fixed inball \(rB_2^n\subseteq P\) given by \((1-\theta)p+\theta rB_2^n\), with \(\theta=c_R'\eta\) sufficiently small, lies entirely beyond the supporting plane of \(K\) in that direction. Indeed its minimum support coordinate differs from that of \(p\) by at most \(\theta(\|p\|+r)\le\eta/2\). Its volume is \(\gg_R\eta^n\). Therefore the existing deficit controls \(\epsilon^2+\eta^n\). In the same linear normalization \(d_H(K,R)\le\eta+C_R\epsilon\); the uniform inradius gives \(d_{\rm BM}(K,R)-1\le C_R'(\eta+\epsilon)\) by inclusions between close homothetic dilates of \(R\). For small \(\epsilon\), \(\epsilon^2+\eta^n\gg_n(\epsilon+\eta)^n\), which proves (1).

## Matching truncations

Take any vertex \(v\) of \(R\), \(u\) in the interior of its normal cone, and \(h=u\cdot v>0\). Set \(R_t=R\cap\{|u\cdot x|\le h-t\}\). In the tangent cone \(C_v\) based at zero at \(v\), the section
\[
 S=\{z\in C_v:u\cdot z=-1\}
\]
is compact and affinely spans the hyperplane \(u\cdot z=-1\), since \(R\) is full-dimensional and \(u\) is in the interior of the normal cone. The removed caps are two translates of opposite height-\(t\) scaled copies of the fixed positive-volume cone cap; for small \(t\) only the tangent-cone facets bind. Hence the removed volume fraction is exactly \(\kappa t^n\) for a constant \(\kappa>0\), and all its points tend uniformly to \(v\) or \(-v\). Using \(\operatorname{Cov}(R)=I\), the first variation by removing this mass gives
\[
 2n\log(L_R/L_{R_t})\sim \kappa\bigl(\|v\|^2-(n+2)\bigr)t^n .
\]
In detail, the normalized removed raw moment is of norm \(O(t^n)\), so its logdet expansion is its trace with remainder \(O(t^{2n})\), and its trace divided by the volume fraction tends to \(\|v\|^2\). The log-volume term's first coefficient is \(n+2\). Centering is exact by symmetry. The coefficient is positive: \(\|v\|^2=\sum_i \alpha_{d_i}\ge3\sum_i d_i=3n>n+2\), since \((d-1)(d-2)\ge0\) for integral \(d\ge1\) and \(n\ge2\).

Finally \(d_{\rm BM}(R_t,R)-1=\Theta_R(t)\). The upper bound comes from a small homothetic shrinkage. For the lower bound choose a nonzero vector \(w\) not parallel to \(u\) sufficiently small that \(u\pm w\) are still in the interior of the same normal cone; \(\max_S w-\min_S w>0\). For the three fixed directions \(a=u,u\pm w\), every maximizer on \(R_t\) is near \(v\) for small \(t\) (compactness and exposure on \(R\)). Those points lie in the tangent cone and can be written \(v+\lambda z\) with \(z\in S\), \(\lambda\ge t\). Since \(a\cdot z<0\) on \(S\), and the entire \(v+t S\) is feasible for small \(t\), the maximum is attained on this truncation slice. Consequently the second difference of the support values \(h_{R_t}(u+w)+h_{R_t}(u-w)-2h_{R_t}(u)\) equals \(t(\max_S w-\min_S w)\).

If the Banach–Mazur deficit were \(o(t)\) along a sequence, normalize linear maps \(T_t\) so \(T_tR\subset R_t\subset(1+o(t))T_tR\); then \(d_H(T_tR,R_t)=o(t)\). Fixed radius bounds on the images give uniformly bounded maps and inverses. Pass to a subsequence converging to an automorphism of \(R\), and compose with its inverse on the right to arrange \(T_t\to I\) while preserving the images. Then all three directions expose the same vertex \(T_tv\) for small \(t\), so the support stencil on \(T_tR\) is exactly zero. This contradicts its positive order-\(t\) value on \(R_t\) under \(o(t)\) Hausdorff error. This completes the sharpness proof.
