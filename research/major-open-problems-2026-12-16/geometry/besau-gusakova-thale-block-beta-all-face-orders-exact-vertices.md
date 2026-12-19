# Exact expected vertices and all face-count orders for block-beta polytopes

*Research draft. Independently checked; no external peer review.*

**Original question.** Besau–Gusakova–Thäle [Conjecture 5.2, arXiv:2411.19163 (2024), p. 34](https://arxiv.org/pdf/2411.19163#page=34) states that every expected face count has the same order as the expected facet count, including the low-dimensional faces missing from their corollary at general beta parameters. In the stated \(\beta_i\ge0\) scope the order assertion is already a consequence of [Pafis, *Random polytopes under wet-part doubling* (1 December 2026), Theorem 1.3](https://arxiv.org/html/2612.01179v1#Thmtheorem1.3), since the product beta distributions are log-concave. We give a direct proof of that order and a new exact positive leading constant for vertices. This is genuinely a beta-mass calculation, not an application of an unweighted volume T-functional. The expected facet order and the uniform-case face orders were already in the original paper; the [exact facet equivalent](besau-gusakova-thale-block-beta-facet-exact-constant.md) is a separate companion in this package. The exact constants for intermediate faces are not claimed here.

Use \(m\ge1,\ d_i\ge1,\ d=\sum d_i\), and independent block densities \(c_i(1-|x|^2)^{\beta_i}\) on \(B^{d_i}\), where \(c_i=\Gamma(d_i/2+\beta_i+1)/(\pi^{d_i/2}\Gamma(\beta_i+1))\). Let \(P_n\) be the convex hull of \(n\) independent samples. Set
\[
 q_i=(d_i+1)/2+\beta_i,\quad
 \delta_i=(d_i-1)/(2q_i),\quad
 \delta=\max_i\delta_i,\quad
 I=\{i:\delta_i=\delta\},\quad J=[m]\setminus I,\quad
 \ell=|I|,\quad \gamma=1-\delta .
\]

## 1. Statement and the constant

Define \(w_i(s)\) for \(0<s<1\) by
\[
 w_i(s)=\frac{\omega_{d_i-1} c_i}{q_i}
      (1-s^{1/q_i})^{d_i-1}(2-s^{1/q_i})^{\beta_i}s^{-\delta_i},
 \qquad
 A_i=\frac{\omega_{d_i-1} c_i\,2^{\beta_i}}{q_i},
\]
where \(\omega_{j-1}=\operatorname{area}(S^{j-1})\), including \(\omega_0=2\). For \(s_J\in(0,1)^J\), put \(\Delta_i^*=0\) on \(I\) and \(\Delta_i^*=s_i^{1/q_i}\) on \(J\). Consider independent orthogonal blocks with coordinates \((r_i,y_i)\in\mathbb R\times\mathbb R^{d_i-1}\), domains and densities
\[
 D_i^*=\{r_i\ge0:\ |y_i|^2\le2r_i-\Delta_i^*r_i^2\},\qquad
 \psi_i^*(r_i,y_i)=c_i(2r_i-\Delta_i^*r_i^2-|y_i|^2)^{\beta_i}1_{D_i^*}.
\]
Thus \(D_i^*\) is an unbounded solid paraboloid for \(i\in I\) and a bounded block for \(i\in J\); the density is one times \(c_i\) on the domain if \(\beta_i=0\). Let \(\Pi_{z,s_J}\) be the Poisson point process with intensity \(z\prod_i\psi_i^*\) for \(z>0\). Put \(o=(r_i=1,y_i=0)_i\), and
\[
                  p(z,s_J)=\mathbb P\{o\notin\operatorname{conv}\Pi_{z,s_J}\}.
\]
The convex hull here is the set of finite convex combinations, with no closure needed. The answer is
\[
\boxed{\displaystyle
 \mathbb E f_0(P_n)\sim C_0 n^\delta(\log n)^{\ell-1},
 \qquad C_0=
 \frac{\prod_{i\in I}A_i}{(\ell-1)!}
 \int_{(0,1)^J}\int_0^\infty z^{\gamma-1}p(z,s_J)\,dz
                 \prod_{j\in J}\bigl[s_j^{-\gamma}w_j(s_j)\,ds_j\bigr].
}\tag{1}
\]
For \(J=\varnothing\) the outside integral is omitted. In particular for every \(0\le j\le d-1\),
\[
                        \mathbb E f_j(P_n)\asymp n^\delta(\log n)^{\ell-1}.
\tag{2}
\]
For \(d=1\), the single face count is \(f_0=2\) almost surely for \(n\ge2\); the proof also covers (1) with zero tangent dimension.

## 2. An elementary direct route to the order

Let \(x=(x_i)_i\) be a possible independent sample, set \(\Delta_i=1-|x_i|\), and take \(u_i=x_i/|x_i|\) for \(x_i\ne0\), with arbitrary unit choice at zero. Choose the supporting direction of a cap **through \(x\)** to have block weights proportional to \(1/\Delta_i\) in these directions. In terms of the block deficits \(Z_i=1-u_i\cdot X_i\), the cap then requires \(\sum_i Z_i/\Delta_i\le m\). Its probability is bounded by the product of block cap probabilities of heights \(m\Delta_i\), hence by \(C\prod_i\Delta_i^{q_i}\). Conversely, any cap through \(x\), with directions and positive block weights \(v_i\), has depth \(\sum_i v_i(1-u_i\cdot x_i)\ge\sum_i v_i\Delta_i\). It contains a product of block caps with individual depths \(\Delta_i\) (ignore any zero-weight restrictions if desired). Thus its probability is at least \(c\prod_i\Delta_i^{q_i}\). The elementary block cap bounds are obtained by integrating the axial marginal density proportional to \([z(2-z)]^{q_i-1}\) over its cap interval.

The independent variables \(s_i=\Delta_i^{q_i}\) have densities \(w_i(s)\) by polar integration. Their smallest at-zero exponents are \(-\delta\), with multiplicity \(\ell\). Integrating a product tail using logarithms, or the calculation in §4 with a fixed cutoff in place of \(p\), gives
\[
                 \mathbb P\{\textstyle\prod_i s_i\le1/n\}\asymp n^{-\gamma}(\log n)^{\ell-1}.
\]
On that event the explicit cap is empty of \(n-1\) further samples with probability bounded below by a positive constant, so the anchor lies outside their convex hull (its hyperplane has zero measure). Efron's identity now gives the lower bound \(n^\delta(\log n)^{\ell-1}\) for the mean number of vertices. For a full-dimensional simplicial polytope, \(f_0\le f_{d-1}\), since each vertex lies in at least \(d\) facets and every facet has exactly \(d\) vertices. Every vertex lies in at least one \(j\)-face and every \(j\)-face lies in some facet, so \(f_0/(j+1)\le f_j\le\binom d{j+1}f_{d-1}\). The original expected facet order supplies the upper bound. General position is automatic from absolute continuity. This proves (2) independently of the exact limit below.

## 3. Local Poisson limit and absence of nonlocal separating planes

Condition on \(x\) and rotate each nonzero block radial direction to its first coordinate. Use normalized variables \(1-u_i\cdot X_i=\Delta_i r_i,\ X_i^\perp=\sqrt{\Delta_i}\,y_i\); the anchor becomes exactly \(o\). The image probability measure is
\[
       \left(\prod_i\Delta_i^{q_i}\right)\ \prod_i \psi_i^{(\Delta_i)}(r_i,y_i)\,dr_i\,dy_i,
\]
with \(\psi_i^{(\Delta_i)}\) given by the formula in §1 replacing \(\Delta_i^*\) by \(\Delta_i\). If the leading \(\Delta_i\) tend to zero, the others tend to fixed positive values, and \(n\prod_i\Delta_i^{q_i}\to z\in(0,\infty)\), then the cloud of \(n\) further points converges on every fixed bounded window to \(\Pi_{z,s_J}\). Indeed the densities over that window after multiplication by \(n\) converge in \(L^1\), by their explicit form and dominated convergence, and the binomial Laplace functional tends to the Poisson one.

Let \(N\) be a unit candidate normal, with separation meaning \(N\cdot(X-o)>0\) for all sample points. In the limiting cloud, almost surely every normal with some axial component \(N_i^r\le0\) for \(i\in I\) has at least one point with **strictly negative** dot product. The required witnesses are simultaneous for all normals:
* If \(N_i^r<0\), use points with \(r_i\to\infty\), \(y_i\) in a fixed bounded small box and every other block in fixed interior boxes about the anchor. Such points exist almost surely because for every lower cutoff on \(r_i\) this region has infinite intensity.
* If \(N_i^r=0\) but some tangent coefficient \(N_{ik}^y\ne0\), use \(y_{ik}\to\infty\) with the opposite sign, all remaining tangent and other block coordinates bounded, and \(r_i>|y_i|^2+1\). These regions also have infinite intensity. These two witnesses can be imposed simultaneously by using the finitely many block/axis/sign choices and countably many integer cutoffs.
* If the entire \(i\)-th normal block is zero, the projection of the Poisson cloud to the other coordinates is dense in a neighborhood of the other anchor coordinates: each rational open subbox there times the whole \(i\)-th paraboloid has infinite intensity. The remaining normal is nonzero and is negative on some open subbox of that neighborhood. If no other block exists this case is impossible.

For clarity, countable unions of bounded pieces exhaust the infinite-intensity sets in these arguments; the probability of no point is the limit of their exponentially small void probabilities. By compactness of the bad set of normals, the strictly negative witnesses have a **finite** subcollection, which still works with a strictly negative common margin for all normals whose minimum leading axial coefficient is sufficiently close to zero. Consequently for any prescribed error probability one can pick a deterministic box and positive tolerance \(\epsilon\) and margin so that, with probability exceeding one minus that error, witnesses in the box rule out all normals with \(\min_{i\in I}N_i^r\le\epsilon\). This follows by increasing the box and decreasing the two positive tolerances to zero. The same witness property then holds with asymptotically at least that probability for the finite cloud, by local Poisson convergence and openness of strict finite witness inequalities over the compact normal set.

For remaining normals, all leading axial coefficients are at least \(\epsilon\). Their nonpositive halfspaces about \(o\) are contained, within the normalized support, in a **uniformly bounded** window: the \(i\)-th leading contribution is bounded below by \(\epsilon r_i-C\sqrt{r_i}-C\) using \(|y_i|^2\le2r_i\), the other leading contributions have uniform finite lower bounds, and the nonleading blocks are uniformly bounded for their fixed positive limiting depths. Thus on the witness event, membership in the hull of a large bounded window is equivalent to membership in the full hull. Indeed an anchor outside the window hull has a strict separating plane; its halfspace cannot contain any additional support point outside the window. An anchor in the window hull already is a finite convex combination. The window hull test is almost surely continuous at the limiting finite Poisson configuration: no tuple of at most \(d\) continuous random points has an affine span containing the fixed anchor, so it is not on the hull boundary or in a lower-dimensional hull. Local convergence followed by arbitrarily small witness error proves convergence of the nonmembership probability to \(p(z,s_J)\). Whole-space hull membership is measurable, being a countable union of bounded-window membership events.

Uniformly in **all** the finite positive \(\Delta_i\in(0,1]\), there is the upper bound
\[
             \mathbb P\{x\notin P_n\}\le (d+1)\exp(-c n\textstyle\prod_i\Delta_i^{q_i}). \tag{3}
\]
Take \(d+1\) fixed disjoint normalized subballs around a small nondegenerate simplex enclosing \(o\), inside a fixed ball around \(o\) where all density factors have a uniform positive lower bound. If they all receive a sample, the normalized hull contains \(o\). The same bound holds in the limiting Poisson model with \(z\). Also \(p(z,s_J)>0\): the bounded cap \(\sum_i r_i\le m\) through \(o\) has finite intensity and can be empty, excluding \(o\) from all finite convex combinations. This also proves positivity of the integrand in (1).

## 4. Integrate the anchor

In Efron's identity \(\mathbb E f_0(P_n)=n\mathbb P(x\notin P_{n-1})\), condition on all the independent \(s_i\) (rotational invariance removes the directions). Fix \(s_J\) and put \(P=\prod_{j\in J}s_j\). Write \(s_i=e^{-y_i}\) for \(i\in I\), \(S=\sum y_i\), \(y_i=S U_i\), with \(U\) uniform on the coordinate simplex and with weight \(S^{\ell-1}/(\ell-1)!\). The leading radial densities are \(e^{-\gamma S}\) multiplied by bounded factors tending to \(\prod_{i\in I}A_i\) when all leading \(s_i\to0\). Set \(z=(n-1)P e^{-S}\). This removes the factor \((n-1)^{-\gamma}P^{-\gamma}\), leaving \(z^{\gamma-1}dz\). For each fixed \(z>0,\ s_J\) and almost every \(U\), \(S/\log(n-1)\to1\), all the leading depths vanish, and the conditional nonmembership probability tends to \(p(z,s_J)\) by §3.

After division by \((\log(n-1))^{\ell-1}\), we have the uniform factor bound \((S/\log(n-1))^{\ell-1}\le(1+\log_+(1/z))^{\ell-1}\). With (3), the integrable \(z\)-majorant is a constant times \(z^{\gamma-1}(1+\log_+(1/z))^{\ell-1}e^{-c z}\). The outside factor is \(\prod_{j\in J}s_j^{-\gamma} w_j(s_j)\), integrable at zero since \(-\gamma-\delta_j=-1+\delta-\delta_j>-1\), and bounded near one. Dominated convergence gives (1), with \(0<C_0<\infty\). The equivalent also Poissonizes by elementary count concentration and the deterministic polynomial bound on face numbers.
