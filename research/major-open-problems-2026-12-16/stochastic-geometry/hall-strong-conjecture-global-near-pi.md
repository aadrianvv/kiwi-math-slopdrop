# Strong Hall conjecture near the collinear endpoint

**Theorem.** For each \(d\ge2\) there is \(\beta_d>0\) such that for every \(0<\beta<\beta_d\) and every convex body \(K\subset\mathbb R^d\), the probability that the largest angle of three independent uniform points in \(K\) exceeds \(\pi-\beta\) is at least the corresponding probability for a Euclidean ball, with equality only for balls. The interval is independent of \(K\). Thus the ball globally maximizes the largest-angle CDF on \((\pi-\beta_d,\pi)\) in each dimension.

This is an endpoint interval of [Gabriel Khan, *Hall's conjecture on extremal sets for random triangles*, §1.5, Conjecture 5](https://arxiv.org/pdf/1704.05913#page=6), the Strong Hall conjecture. Khan's [§2, p.15](https://arxiv.org/pdf/1704.05913#page=15) discusses a weak-local planar calculation for these thresholds and reports numerical Fourier verification. The theorem below is global over bodies, in all dimensions, and gives an interval uniform over the bodies. It does not assert the original \(\pi/2\) global claim or any non-endpoint thresholds. A targeted search for the Strong Hall conjecture, nearly collinear tails, and uniform near-\(\pi\) optimality found no exact earlier theorem.

Write \(B=B_1(0)\), \(\kappa_d=|B|\), \(\omega=d\kappa_d\), and \(\sigma\) for probability surface measure. We may normalize \(|K|=\kappa_d\). Let \(P_\beta(K)\) be the probability in the theorem. For \(0<\beta<\pi/4\), let \(H_\beta(x,y,z)\) be \(\beta^{-(d-1)}\) times the sum of the three indicators of angle \(>\pi-\beta\), taking degenerate triples of repeated points to have value zero. The events are disjoint off null sets, so
\[
 F_\beta(K):=\int_{K^3}H_\beta=\kappa_d^3\beta^{-(d-1)} P_\beta(K).
\]

## 1. The angle spindle and its boundary-pair limit

For \(x\ne y\), \(L=|x-y|\) and \(e=(y-x)/L\), write \(z=x+tLe+w\), \(w\perp e\). The region \(S_\beta(x,y)\) where the angle at \(z\) exceeds \(\pi-\beta\) has \(0<t<1\) and \(|w|<La_\beta(t)\), where
\[
 a_\beta(t)=\frac{\sqrt{\cot^2\beta+4t(1-t)}-\cot\beta}{2}.
\tag{1}
\]
In fact the dot product at \(z\) is \(|w|^2-L^2t(1-t)\) and the area of the edge parallelogram is \(L|w|\); the ratio for the tangent of the supplementary angle gives (1). Uniformly on \([0,1]\), \(a_\beta(t)/\beta\to t(1-t)\) and \(a_\beta(t)/\beta\le 2t(1-t)\) for small \(\beta\), by rationalizing (1). Therefore
\[
 \beta^{-(d-1)}|S_\beta(x,y)|\longrightarrow \gamma_d |x-y|^d,
 \qquad \gamma_d=\kappa_{d-1}\mathrm B(d,d)>0 .
\tag{2}
\]
The normalized volume in \(t<\theta\) or \(t>1-\theta\) is \(O_d(L^d\theta^d)\), uniformly in small \(\beta\). The other two angle tests cut solid cones of angular radius \(\beta\) at \(x,y\), with axes pointing away from the other endpoint. Thus for \(x,y\in 2B\) the integral of \(H_\beta(x,y,z)\) over \(z\in2B\) is bounded by \(C_d\), uniformly in \(\beta\); each cone has solid angle \(O_d(\beta^{d-1})\) and only bounded radial length can meet \(2B\).

For \(u,v\in S^{d-1}\), \(x=ru,y=r'v\), \(|r-1|,|r'-1|\le\delta\), put \(J(u,v)=\gamma_d |u-v|^d\). Uniformly over \(|u-v|\ge\alpha>0\), as \(\beta+\delta\to0\),
\[
 \int_B H_\beta(x,y,z)\,dz\longrightarrow J(u,v),
 \qquad
 \int_{B_{1+\delta}\setminus B_{1-\delta}}H_\beta(x,y,z)\,dz\longrightarrow0 .
\tag{3}
\]
For the cones, \((x-y)\cdot u\ge 1-u\cdot v-2\delta\ge\alpha^2/2-2\delta\), and the analogous bound holds at \(y\). After normalization these axes point radially out by a uniformly positive amount depending on \(\alpha\), as do all directions in the cone for small \(\beta\). A point \(x+sq\) of such a cone in \(B_{1+\delta}\) must satisfy \(s=O_\alpha(\delta)\), by taking its dot product with \(u\); similarly at \(y\). Hence normalized cone volume is \(O_\alpha(\delta^d)\). For the spindle, on \(t\in[\theta,1-\theta]\) the axis point \((1-t)x+ty\) has squared norm \((1-t)|x|^2+t|y|^2-t(1-t)L^2\), which is bounded away from 1 for fixed \(\theta,\alpha\) and small \(\delta\). Its full transverse slice is then in \(B_{1-\delta}\) for small \(\beta,\delta\). The omitted two tips have normalized volume \(O_d(\theta^d)\), and \(\theta\downarrow0\) proves (3) using (2). Including the diagonal cap by the preceding uniform bound, both radial-uniform absolute errors in (3) have \(\sigma\)-row integrals \(o_{\beta+\delta\to0}(1)\), uniformly in \(u\). All these kernels are symmetric in the two slots.

## 2. Local control uniform as \(\beta\downarrow0\)

The degree-\(l\) Funk–Hecke eigenvalues \(\lambda_l\) of \(J\) use measure \(\sigma\). The Jacobi calculation in [the acute-threshold companion, §2](hall-acute-triangle-strong-local-all-dimensions.md) applies to the pure power \(J=\gamma_d2^d s^{d/2}\), \(s=(1-u\cdot v)/2\). Explicitly with \(a=(d-1)/2,b=d/2\) the eigenvalues of \(s^b\) are
\[
 (-1)^l (b)_{\underline l}\frac{\mathrm B(a+b,a+l)}{(a)_l\mathrm B(a,a)}.
\]
This follows by integrating \(l\) times by parts in the normalized Jacobi Rodrigues formula (at \(d=2\), the normalized index \(-1/2\) polynomials are cosines). Thus \(\lambda_1<0\) and \(|\lambda_l|/(-\lambda_1)\le(d-2)/(3d)\) for \(l\ge2\), since this ratio is the product of \(|b-j|/(2a+b+j)\) for \(1\le j<l\). In particular \(h=-\lambda_1>0\) and \(\lambda_l-\lambda_1\ge g>0\) for all \(l\ge2\).

Let \(G_\beta(x)=\int_{B^2}H_\beta(x,y,z)dy\,dz\), a radial function. For each fixed \(\beta\) it is \(C^1\) and
\[
 \nabla G_\beta(x)=-2\omega\int_{S^{d-1}}u\int_B H_\beta(x,u,z)dz\,d\sigma(u).
\tag{4}
\]
To verify (4), replace \(G_\beta(x+h_0)\) by the integral with \(x\) fixed and both \(B\) factors translated by \(-h_0\), using translation invariance. The volume-coordinate signed shell mass of \(B-h_0\) is \(-h_0\cdot u+O(|h_0|^2)\) uniformly. The first-order terms follow by dominated convergence: the pair integral is continuous for \(x\ne y\), since for such pairs the equality sets of all three angle thresholds in the remaining variable are null cone surfaces or the spindle boundary. Only \(u=x\), if \(|x|=1\), can be exceptional on the sphere. The term quadratic in the two translated indicators is \(O_\beta(|h_0|^2)\) from the bounded kernel for fixed \(\beta\). The same domination gives continuity of the derivative in (4). By (3), the radial derivative in (4) converges uniformly to \(-2\omega\lambda_1\) on \(|r-1|\le\delta\), as \(\beta+\delta\to0\).

Now let \(E\) be any measurable set of volume \(\kappa_d\) with centroid 0 and \(B_{1-\delta}\subseteq E\subseteq B_{1+\delta}\) a.e. Use \(t=(|x|^d-1)/d\) so \(dx=\omega\,dt\,d\sigma(u)\), and \(\Delta(u,t)=\mathbf1_E((1+dt)^{1/d}u)-\mathbf1_{\{t<0\}}\). Set \(w(u)=\int\Delta\,dt\), \(a_*(u)=\int|\Delta|dt\), \(m(u)=\int |t||\Delta|dt=\int t\Delta\,dt\), and \(M=\int m\,d\sigma\). As in the acute-threshold proof, \(\int w=0\), \(\|w\|_2^2\le2M\), \(\|a_*\|_2^2\le4M\) by filling the positive/negative rays closest to zero. Also
\[
 \|\Pi_1w\|_2^2\le C_d\delta^2 M.
\tag{5}
\]
Indeed centering gives \(\int u w\,d\sigma=O_d(M)\) by replacing \((1+dt)^{1/d}\) by 1 in the first moment, and \(M\le C_d\delta\|a_*\|_1\le C_d'\delta\sqrt M\).

Expand \(F_\beta(E)\) with \(\mathbf1_E=\mathbf1_B+\Delta\) in the three slots. The linear contribution is \(-6\omega^2\lambda_1M+o_{\beta+\delta}(M)\), from (4), radial differentiation in the volume coordinate (whose radial derivative tends to 1), and \(\int w=0\). By the first row estimate in (3), the quadratic term is \(3\omega^2\langle w,Jw\rangle+o_{\beta+\delta}(M)\): bound the integral error by \(o(1)\|a_*\|_2^2\) using symmetry and \(2a_*(u)a_*(v)\le a_*(u)^2+a_*(v)^2\). For the cubic term, integrate the absolute third indicator difference over the entire shell, and then use the second row estimate in (3) and the same bound \(o(1)\|a_*\|_2^2\). This step avoids the nonuniform pointwise bound \(H_\beta=O(\beta^{-(d-1)})\).

Consequently
\[
 F_\beta(E)-F_\beta(B)
 =3\omega^2\{h(2M-\|w\|_2^2)+\langle w,(J-\lambda_1 I)w\rangle\}+o_{\beta+\delta}(M).
\]
By the spectral gap and (5), the braces are at least \(2\min(h,g)M-C_d\delta^2 M\). There exist \(\beta_0,\delta_0>0\) depending only on \(d\) for which every \(0<\beta<\beta_0\), \(0<\delta<\delta_0\) has \(F_\beta(E)>F_\beta(B)\) unless \(E=B\) a.e. In particular, for volume-normalized convex bodies Hausdorff-close to a unit ball up to translation, this applies with a uniform geometric neighborhood: the Hausdorff distance implies two-sided ball inclusions and moving to the centroid increases the shell thickness only by a dimensional constant times the distance.

## 3. Compactness of any competing bodies and strict global comparison

Let \(K\) have volume \(\kappa_d\) and let an inscribed John ellipsoid \(E\) have semiaxes \(L_1\ge\cdots\ge L_d>0\); up to translation \(E\subseteq K\subseteq dE\) and \(|E|/|K|\ge d^{-d}\). There is a constant \(c_d>0\) such that for all sufficiently small \(\beta>0\),
\[
 \beta^{-(d-1)}P_\beta(K)\ \ge\
 c_d\prod_{j=2}^d\min(\beta^{-1},L_1/L_j)
 \ \ge\ c_d\min(\beta^{-1},L_1/L_d).
\tag{6}
\]
To see the first inequality, condition the samples to lie in \(E\), at cost at least \(d^{-3d}\). In its unit-ball coordinates, take \(\tilde x,\tilde y\) in the fixed radius-\(1/16\) balls around \(+e_1/2,-e_1/2\). For these endpoints take \(\tilde z=(1-t)\tilde x+t\tilde y+(0,q_2,\ldots,q_d)\), \(1/3<t<2/3\), \(|q_j|<c\min(1,\beta L_1/L_j)\), where \(c>0\) is sufficiently small depending on \(d\). This box is contained in the unit ball and its parametrization in \(t,q\) has Jacobian \(|\tilde x_1-\tilde y_1|\ge7/8\). In physical coordinates \(|x-y|\ge7L_1/8\) and the added vector has norm at most \(c\sqrt d\,\beta L_1\). Thus the orthogonal foot differs from \(t\) in relative chord parameter by \(O_d(c\beta)\), and the transverse distance is less than \(La_\beta(t')\) at this new parameter \(t'\in[1/4,3/4]\) if \(c\) is small enough, by (1). These triples all contribute. Multiplying the box lengths and dividing by \(\beta^{d-1}\) proves (6); all other factors in its last product are at least 1.

If the theorem fails, there are \(\beta_j\downarrow0\) and volume-normalized nonballs \(K_j\) with \(P_{\beta_j}(K_j)\le P_{\beta_j}(B)\). The right side after division by \(\beta_j^{d-1}\) is bounded by (2), since symmetry counts three equal spindle contributions. By (6) the John eccentricities \(L_1/L_d\) remain bounded. The products \(\prod L_i=|E|/\kappa_d\in[d^{-d},1]\) then give common lower and upper radii after translating ellipsoid centers, so a subsequence converges in Hausdorff distance to a convex body \(K_*\) with volume \(\kappa_d\).

For a.e. \(x,y\), either at least one is outside \(K_*\) and then outside \(K_j\) eventually, or both are interior and their segment has a fixed positive distance from the complements of \(K_j\) eventually. In the latter case (1) shows that the whole spindle lies in \(K_j\) for large \(j\). Formula (2) and dominated convergence on a common bounded region give exactly
\[
 F_{\beta_j}(K_j)\longrightarrow 3\gamma_d\int_{K_*^2}|x-y|^d\,dx\,dy.
\tag{7}
\]
For \(B\) the same limit holds with \(K_*=B\). Here the factor 3 counts the three possible vertices with nearly straight angle; the domination for the integrated spindle is \(C_d|x-y|^d\) by (1).

By the Riesz rearrangement inequality applied at every distance \(s>0\) to \(\mathbf1_{K_*},\mathbf1_{sB},\mathbf1_{K_*}\), the distance tail \(\Pr_{K_*}(|X-Y|>s)\) is pointwise at least the ball tail. Thus the energy in (7) is minimized by the ball. If equality holds for the \(d\)-th moment, the nonnegative tail difference vanishes for a.e. \(s>0\), which also forces equality for the second moment. After centering, the second moment of \(|X-Y|\) is twice that of \(|X|\); the ball uniquely minimizes \(\int_K |x|^2dx\) at fixed volume by comparing \(|x|^2\) on \(K\setminus B\) and \(B\setminus K\). So \(K_*\) is a ball. Hausdorff convergence to it puts the \(K_j\) eventually in the uniform neighborhood of §2, contradicting their being nonball competitors. This proves the theorem.
