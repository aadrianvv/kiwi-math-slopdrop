# A Gumbel limit for the Hausdorff error of smooth Poisson–Voronoi reconstruction

**Scope and priority.** [Heveling–Reitzner, 2009, p.722](https://projecteuclid.org/journals/annals-of-applied-probability/volume-19/issue-2/PoissonVoronoi-approximation/10.1214/08-AAP561.pdf#page=4) ask how well the union of cells of nuclei in a convex body approximates it in Hausdorff distance. [Calka–Chenavier, Corollary 2](https://arxiv.org/pdf/1304.0170#page=15) and [Lachièze-Rey–Vega, Theorem 4](https://arxiv.org/pdf/1501.04724#page=25) give bounds at the correct logarithmic order. The [first-order companion](heveling-reitzner-voronoi-reconstruction-exact-hausdorff.md) identifies exact leading constants, including a strictly smaller inward constant for \(C^1\) convex \(K\). The present assertion gives the second-order centering and limiting law for the **fixed smooth reconstruction**. The typical-cell tail and extremal index of [Calka–d’Errico–Enriquez, Theorems 1 and 3](https://arxiv.org/abs/2511.11189) and Calka–Chenavier's circumscribed-radii Gumbel concern cell radii from their own nuclei, not the outward error at a prescribed population boundary. No nonsmooth or boundary-to-boundary second-order assertion is used.

## 1. Statement

Let \(K\subset\mathbb R^d\), \(d\ge2\), be a convex body with \(C^2\) boundary and surface area \(S(K)\). The full-space homogeneous Poisson process has intensity \(\lambda\); the reconstruction \(K_\lambda\) is the union of the closed Voronoi cells of nuclei in \(K\). Write \(D_\lambda^+=\sup_{x\in K_\lambda}\operatorname{dist}(x,K)\) and \(D_\lambda=d_H(K_\lambda,K)\). Put
\[
 b=\frac{d-1}{d},\qquad \beta=\frac{d-3}{2}+\frac1d,\qquad
 A_d=\frac{2^{(d+1)/2}\kappa_{d-1}\,\Gamma((d+3)/2)}
              {(d+1)d!\,d^{(d+3)/2}\,\kappa_d^{d+1/d}} I_d ,
\]
where \(\sigma\) is ordinary surface measure on \(S^{d-1}\), \(v_i\) is the first \(d-1\) coordinates of \(\theta_i\), and
\[
 I_d=\int_{(S^{d-1})^d}
          |\det[(v_i,1)]_{i=1}^d|\
          \mathbf1_{\{0\in\operatorname{conv}(v_1,\ldots,v_d)\}}
          \,d\sigma(\theta_1)\cdots d\sigma(\theta_d).
\]
The determinant and indicator are simultaneously positive on an open set (take the tangential vectors near a regular simplex centered at zero). For either \(D=D_\lambda^+\) or \(D=D_\lambda\),
\[
 \Pr\{\kappa_d\lambda D^d-b\log\lambda-\beta\log\log\lambda\le u\}
 \ \longrightarrow\ \exp[-S(K) A_d b^\beta e^{-u}].
 \tag{1}
\]
In dimension two \(I_2=8\pi,\ A_2=1/\pi,\ \beta=0\). The proof also gives the binomial version with \(\lambda=n/|W|\) for i.i.d. uniform nuclei in any fixed bounded window \(W\) containing a neighborhood of \(K\).

## 2. A flat calculation: count red sites, not multiple witnesses

Temporarily put the blue process of intensity \(\lambda\) in \(z>0\), potential red points \(R=(u,z_R)\) in \(z_R\le0\), and target hyperplane \(P_\tau=\{z=\tau\}\). A red candidate succeeds if it can beat the nearest blue point at at least one target location, irrespective of other red points. For \(x\in P_\tau\) its margin against blue is
\[
 f_R(x)=\min_{B\ {\rm blue}}\{|x-B|^2-|x-R|^2\}.
\]
It is locally a finite minimum of affine functions of the tangential location. It tends to \(-\infty\) tangentially at infinity: finitely many blue sites with projected convex hull containing \(u\) strictly in its interior already give this. Such sites exist almost surely for each fixed \(u\) by using \(d\) suitable disjoint unbounded regions. Thus a maximum exists. The projected red point \(u\) must lie in the convex hull of the projected blue minimizers there, since otherwise a strictly ascending direction is given by separation. Almost surely the blue process is in general position relative to the plane (no more than \(d\) exact minimizers anywhere, and any \(d\) blue projections are affinely independent). For Lebesgue-a.e. candidate red point, fewer than \(d\) minimizing blue sites, or \(u\) on the boundary of their projected simplex, is impossible at a maximum: such \(u\)'s lie in a countable union of lower-dimensional affine spaces. With \(d\) sites and \(u\) in the interior, the \(d\) active affine functions make every nonzero displacement strictly decrease at least one of them. The maximum is therefore unique. This is the essential no-multiplicity point. Red success is counted exactly once by \(d\) unordered blue anchors and the straddling condition just described.

Write anchors as \(B_i=(x,\tau)+r\theta_i\), \(x\in\mathbb R^{d-1}\), \(r>0\). Tangential differences of squared distances determine \(x\) uniquely for a.e. anchor tuple; then \(r\) is fixed. The change-of-variables Jacobian is
\[
 r^{d(d-1)}|\det[(v_i,1)]_{i=1}^d|.
\]
Indeed the \(d\) angular coordinate groups produce \(r^{d(d-1)}\) on the tangent spaces of their spheres. In the remaining \(d\) normal coordinates the \(d-1\) location derivatives and one radius derivative give precisely the displayed matrix. Denote the two cap volumes at circle-center height \(\tau\) by \(V_\pm(r,\tau)=|B((0,\tau),r)\cap\{\pm z>0\}|\). Applying the Poisson factorial moment identity to the \(d\) anchors and multiplying by red intensity, the mean red success intensity per unit tangential area is
\[
 M(\lambda,\tau)=
 \frac{\lambda^{d+1}}{d!}\int_\tau^\infty r^{d(d-1)}
     e^{-\lambda V_+(r,\tau)}
      \int |\det[(v_i,1)]|\,
       \mathbf1_{\{\tau+r\theta_{i,d}>0\ \forall i\}}
       \int_{B((0,\tau),r)\cap\{z_R\le0\}}
       \mathbf1_{\{R_{\rm tan}/r\in\operatorname{conv}(v_i)\}}dR\,d\sigma^d\,dr .
 \tag{2}
\]
The formula holds for red points whose tangential locations lie in any measurable region of finite area, with the RHS multiplied by that area. Indeed the red tangential offset from \(x\) appears in the inner integral, and integrating \(x\) against the indicator that \(x+\text{offset}\) lies in the region yields its area. A cap boundary can be included or excluded here by Lebesgue-null sets. The \(1/d!\) divides ordered anchor multiplicity, not possible repetitions of a successful red point.

Let \(L_\tau=\kappa_d\lambda\tau^d\to\infty\) and put \(r=\tau(1+s/L_\tau)\). For fixed \(s>0\),
\[
 V_-(r,\tau)\sim \frac{2^{(d+1)/2}\kappa_{d-1}}{d+1}
                   \tau^d(s/L_\tau)^{(d+1)/2},\qquad
 \lambda V_+(r,\tau)=L_\tau+ds+o(1).
\]
The cap formula is the integral of the \((d-1)\)-ball sections for depth from 0 to \(r-\tau\). All tangential red offsets divided by \(r\) tend uniformly to zero at fixed \(s\), and the all-blue condition tends to full angular measure. The limiting angular factor is \(I_d\): the projected origin being on a simplex boundary is an angular null condition (any \(d-1\) projected vectors are linearly independent a.e.). For domination, \(V_+(r,\tau)\ge\kappa_d\tau^d+\kappa_d(r^d-\tau^d)/2\) because at least half the increasing sphere is blue. Also \(V_-(r,\tau)\le C_d r^{(d-1)/2}(r-\tau)^{(d+1)/2}\). After removing the leading factors, these bound the integrand by a fixed polynomial in \(1+s\) times \(s^{(d+1)/2}e^{-ds/2}\). Dominated convergence therefore gives
\[
 M(\lambda,\tau)\sim A_d\,\lambda^{b}L_\tau^{\beta}e^{-L_\tau}.
 \tag{3}
\]
In particular the powers are obtained from \(\lambda^{d+1}\tau^{d^2+1}L_\tau^{-(d+3)/2}\). The \(s\)-integral is \(\Gamma((d+3)/2)/d^{(d+3)/2}\).

We will also count *truncated* successes, requiring a witness at distance from \(R\) at most \(\tau(1+\Delta)\), where \(\Delta\to0\) and \(L_\tau\Delta\to\infty\). They have the same mean equivalent: they are bounded by all successes, and include all whose maximizing blue anchor radius is at most \(\tau(1+\Delta)\). The discarded tail in (2) is bounded by the same integrable envelope over \(s>L_\tau\Delta\). The truncation need not bound the nearest-blue radius at every successful location. For \(d=2\), integrate directly over the two opposite-sign semicircles of \(v_1,v_2\), where \(|v_1-v_2|=|v_1|+|v_2|\) and each one-sided integral of \(|v|\) is 2. This gives \(I_2=8\pi\) and the stated simplification.

## 3. Averaging the conditional intensity: why nearby anchors do not cluster red points

Now fix \(u\in\mathbb R\), \(L=b\log\lambda+\beta\log\log\lambda+u\), \(t=(L/(\lambda\kappa_d))^{1/d}\), and \(\Delta=M_0\log L/L\) for any sufficiently large fixed \(M_0\). We will compare to flat models with heights \(\tau=t+o(t/L^2)\), truncation constants between \(\Delta/2\) and \(2\Delta\), and with nearby normal fields as described below. Use a single full-space blue Poisson field before restricting to each flat halfspace. Conditional on it, eligible candidate sets are deterministic; write the sum of their red intensities as \(\Lambda=\lambda\sum_i\int_{D_i} I_i(R)\,dR\). Here each \(D_i\) is a thin flat slab over a patch projection, and \(I_i(R)\) a truncated flat success indicator. The patch cover needed below has bounded spatial multiplicity, total projected area \(S(K)+o(1)\), and lies within \(O(\Delta t)\) of the fixed smooth boundary. Each \(I_i\) depends only on the common blue field in \(B(R,3t)\). Thus pairs of red sites separated by more than \(6t\) are independent. Equation (3) and translation invariance give \(\mathbb E\Lambda=O(1)\) for these patch families.

For any red location \(R\), the volume of the other slab sites with \(|R-R'|\le C t\sqrt\Delta\), counted with multiplicity, is \(O(\Delta t(t\sqrt\Delta)^{d-1})\): use the fixed boundary charts and thickness \(O(\Delta t)\). For these pairs bound the joint probability by \(\Pr(I_i(R)=1)\). Their covariance contribution is bounded above by \(\mathbb E\Lambda\) times \(O(\lambda t^d\Delta^{(d+1)/2})=o(1)\) since \(d\ge2\).

For intermediate separations from \(C t\sqrt\Delta\) to \(6t\), any witnesses in their target planes are separated by at least \(c t\sqrt\Delta\), for large enough fixed \(C\). In fact a successful witness lies at \(R+\tau n_i+O(t\sqrt\Delta)\); the nearby patch normals have difference \(O(\ell)\) on a mesh \(\ell=o(\sqrt\Delta)\) below. Net each possible witness disk at mesh \(t/L^2\), giving at most \(O(L^{2(d-1)})\) choices per site. The blue-void tests then force two empty **full-process balls** of radius \(\widehat r=t(1-O(1/L^2))\) at the net centers, with \(\widehat r<\tau\) in both local models, so each entire ball lies in its own blue halfspace. Their union has volume at least \(\kappa_d\widehat r^d+c t^d\sqrt\Delta\). To see this lower bound, take the axis between centers and integrate over transverse coordinates of norm at most half the radius: parallel cross-sections are two intervals of the same length \(\ge \widehat r\), whose union adds at least the minimum of their displacement and \(\widehat r\). This yields an additive gain \(c t^{d-1}\min(\text{displacement},t)\). Hence the intermediate joint probability is at most \(C L^{4(d-1)}e^{-L-c'L\sqrt\Delta}\). The pair-domain volume is \(O((\Delta t)^2 t^{d-1})\) by the same layer geometry. Multiplying by \(\lambda^2\) and the joint bound tends to zero: \(\lambda^2t^{d+1}e^{-L}\) is only a power of \(L\), whereas \(e^{-c'L\sqrt\Delta}\) wins over all powers. Summing these bounds proves
\[
 \operatorname{Var}(\Lambda)\longrightarrow0 .
 \tag{4}
\]
This handles overlaps between neighboring flat-model patches as well as a single flat chart: the two empty balls are for the same underlying Poisson field, even when their parent halfspaces differ.

## 4. Flattening the actual classification event

Let \(K_t=K+tB\) for the deterministic parallel body in this section only. A red cell reaches \(\partial K_t\) if and only if the reconstruction has outward error at least \(t\) (use a segment in the cell back to its nucleus). Given the actual blue field outside \(K\), success of a red point \(R\in K\) at any target in \(\partial K_t\), with witness distance at most \(t(1+\Delta)\), depends only on \(R\) and blue, not on competing red points. If a red point wins against blue, the nearest red point wins in the true diagram. Thus the conditional probability of *no such truncated witness* is \(e^{-\Lambda_K}\), with \(\Lambda_K\) the intensity of the eligible red locations in \(K\). The target is compact and nearest-blue distance is continuous, so this is a Borel set (project a closed graph on the compact target).

The cutoff loses probability \(o(1)\): if some site reaches the shell but there is no truncated witness, some location on the shell has nearest-nucleus distance at least \(t(1+\Delta)\). An \(O((L^2/t)^{d-1})\)-point \(t/L^2\)-net of the shell produces an empty full-process ball of radius \(t(1+\Delta)-t/L^2\). The union bound tends to zero for \(M_0\) large since the void probability is \(e^{-L} L^{-dM_0+o(1)}\). The shell net order follows from the convex tube-volume estimate in the first-order note.

Here are explicit deterministic upper and lower brackets on \(\Lambda_K\). Divide the \(C^2\) boundary into pieces of diameter \(O(\ell)\), \(\ell=\lambda^{-3/(4d)}\), with boundedly many pieces touching any \(O(\ell)\)-ball. Choose one supporting tangent chart for each piece, with vertical coordinate \(z\) pointing out, and write its boundary height as \(g(v)\). On an \(O(t)\)-enlargement of the piece, \(-e\le g(v)\le0\) for common \(e=C_K\ell^2=o(t/L^2)\), by the uniform second derivative bound and \(t=o(\ell)\). On the corresponding projection neighborhood the parallel shell has height in \([t-e,t]\): \(g(v)+t\) is attained as a vertical point of the parallel body, and the whole body lies below the plane \(z=t\). The chart identifies \(K\) with the lower side throughout the small neighborhood used by witnesses.

For an actual truncated red witness, \(R_z\le0\) and all flat blue points \(B_z>0\) are actual blue. At fixed tangential coordinate, the difference \(|(v,s)-B|^2-|(v,s)-R|^2\) is nonincreasing in \(s\), because \(B_z\ge R_z\). Lowering the test height from its actual value to \(t-e\) therefore gives a flat success against at least this restricted blue process, with no increase of distance to red. Use height \(\tau_-=t-e\) above plane 0 and cutoff factor \(1+2\Delta\). Conversely, red candidates with \(R_z\le-e\) in the local neighborhood belong to \(K\); all actual blue points in that neighborhood lie above \(z=-e\). Success against the full flat blue process above \(z=-e\), at the absolute height \(t\) (relative height \(\tau_+=t+e\)) and cutoff \(1+\Delta/2\), implies actual success by lowering to the true shell height. The decreased red distance is still within the actual cutoff because \(e=o(t\Delta)\). All possibly competing points are within \(3t\) of red, so only the local halfspace-to-actual comparison is needed. Complete the actual blue process to a full-space homogeneous field by an independent fill inside \(K\); both upper and lower flat comparisons can then use restrictions of that single field.

For completeness, assign actual red points to pieces by their nearest boundary point. This projection is unique in a fixed collar for the compact \(C^2\) boundary; a truncated witness implies distance to the boundary \(O(\Delta t)\), since the witness point has outside distance \(t\) and the segment back to red crosses \(\partial K\). Inflate each tangent projection of a piece by \(C t\) in the upper slab and trim by \(C t\) in the lower slab. Projected actual red points are contained in the inflated projection, and lower-slab points have their nearest boundary point in the corresponding piece, so the lower subsets are disjoint. Indeed the projection moves by \(O(\Delta t+e)\) in the local coordinates, and all cutoff points stay within the local chart; this is smaller than the \(Ct\) buffer. A slab includes only the depth \(O(\Delta t)\) that can contribute to its truncated flat model. Thus \(\Lambda_K\) lies between the sums \(\Lambda^-,\Lambda^+\) of lower and upper flat eligible intensities.

One construction of the mesh is to cover the boundary by finitely many compact graph rectangles whose interiors cover, assign their overlaps in order, and intersect each chart portion with a coordinate grid of mesh \(\ell\). The assigned chart boundaries lie on finitely many piecewise smooth edges, and their surface \(s\)-neighborhood has measure \(O(s)\). The added grid boundaries have \(s\)-neighborhood measure \(O(s/\ell)\) for \(s=o(\ell)\), by the chart's uniform Lipschitz distortion. Each local tangent projection is one-to-one with area factor \(1+O(\ell^2)\), since the outward normals vary by \(O(\ell)\) and the projection is a smooth graph chart. Inflation and trimming therefore change the sum of projected areas by \(O(t/\ell)+o(1)\). Both sums tend to \(S(K)\), and all slab multiplicities are uniformly bounded: only boundedly many cells of any one grid are near a point, and there are finitely many charts. Nearby normals in §3 differ by \(O(\ell)\) since their basepoints are within \(O(\ell)\) and the global \(C^2\) normal is Lipschitz at small distances. The thickness \(O(\Delta t)\) and uniform local layer-volume bounds there now hold for these slab families.

Both flat sums therefore converge in probability to \(S(K) A_d b^\beta e^{-u}\), by (3), (4), and \(\lambda\kappa_d\tau_\pm^d=L+o(1)\). The bracket gives the same limit for \(\Lambda_K\). Averaging \(e^{-\Lambda_K}\) and using the \(o(1)\) cutoff loss proves (1) for the outward error, first with a strict inequality at each test threshold and then with either convention by continuity of the limiting distribution. The inward error has a strictly smaller leading constant by the first-order companion, so it does not change this limit for the ordinary set Hausdorff distance.

For the binomial result the same proof is uniform when red and blue intensities differ from \(\lambda\) by relative \(O(\lambda^{-1/4})\): in (2) one uses \(\lambda_{\rm red}\lambda_{\rm blue}^d\) and blue intensity in the void probability, and this replaces \(L\) by \(L+o(1)\); the same small changes preserve all bounds. All localized tests work unchanged in \(W\). At Poisson arrival counts below and above \(n\), using intensities \(\lambda_\pm=(n/|W|)(1\pm n^{-1/4})\), the \(n\)-point sample is bracketed with probability tending to one. For the lower outward event take only red sites at the earlier time and all blue sites at the later time; for the upper event reverse the roles. The red success event is monotone in those two opposite directions by its nearest-color characterization. The mixed fields on the disjoint red and blue regions are independent and have the just-treated intensities. The first-order inward separation is already available in the binomial model from the companion. This gives the binomial statement with the displayed centering.
