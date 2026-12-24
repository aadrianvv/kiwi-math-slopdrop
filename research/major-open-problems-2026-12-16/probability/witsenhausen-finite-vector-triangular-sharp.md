# The sharp two-dimensional finite-vector Witsenhausen constant

Fix the vector dimension \(m\ge1\). Let \(G,Z\) be independent standard Gaussians in \(\mathbb R^m\), with \(X=\sigma G\), and define the **total** optimal cost (not divided by \(m\))
\[
 J_m(k,\sigma)=\inf_{f,g}
 \left[k^2\,\mathbb E\|X-f(X)\|^2+\mathbb E\|f(X)-g(f(X)+Z)\|^2\right].
\]
The maps are Borel, the noise covariance is \(I_m\), and the squared first-effort weight is \(k^2\). This is the finite-vector model; the dimension is not sent to infinity.

**Theorem.** In dimension two, for \(k\downarrow0\) and \(\sigma/\sqrt{\log(1/k)}\to\infty\), at any relative rates satisfying that limit,
\[
             \boxed{\ J_2(k,\sigma)\ \sim\ \frac{20}{9}\,k^2\log(1/k).\ }           \tag{1}
\]
A suitably spaced triangular lattice and nearest-lattice decoding attain the equivalent. The **per-coordinate** constant is \(10/9\) in this convention (\(5/9\) if the formula uses the effort weight \(\rho=k^2\) times \(\log(1/\rho)\)). In every fixed dimension the same method identifies the total constant as \(16\Theta_m\), where \(\Theta_m\) is the infimum of the mean squared distance to a periodic minimum-gap-one codebook over its fundamental cell. This note evaluates \(\Theta_2=5/36\); \(\Theta_1=1/12\) is the high-source endpoint of the scalar companion. We do not evaluate \(\Theta_m\) for \(m\ge3\), claim a planar lattice solution at a fixed finite source-to-gap ratio, or address the infinite-dimensional coding limit.

**Primary prior.** [Grover–Park–Sahai, *Approximately Optimal Solutions to the Finite-Dimensional Witsenhausen Counterexample*, arXiv:1003.0514, Fig. 2, §III and §§V–VI](https://arxiv.org/pdf/1003.0514) explicitly use the hexagonal Voronoi lattice in dimension two and prove constant-factor comparisons; their Fig. 4 comparison is not the limit (1). Their earlier [ConCom handout, p. 4](https://users.ece.cmu.edu/~pgrover/papers/ConCom09Handout.pdf#page=4) also discusses the planar lattice. The familiar packing-area and polygon-moment bounds used here are classical Fejes Tóth geometry, not a new lattice extremizer theorem ([modern primary statement and proofs in Bourne–Cristoferi, §2, Lemma 2.3](https://link.springer.com/content/pdf/10.1007/s00220-021-04216-6.pdf)). The new step is a sharp **converse against arbitrary nonlinear controllers** in the stated joint limit by extracting minimum-distance codebooks, and a uniform local reduction of that converse to packing plus polygon moments. No exact earlier \(20/9\) law was found in the bounded search.

## 1. All fixed dimensions: localized periodic codebook comparison

A periodic codebook is a nonempty discrete set invariant under a full-rank period lattice, with finitely many points modulo that lattice. We use \(\mathcal C\) for arbitrary closed minimum-gap-one sets, and \(\Gamma\) for periodic codebooks. The number \(\Theta_m\) is the infimum over periodic minimum-gap-one codebooks \(\Gamma\) of
\[
        \frac1{|T|}\int_T \operatorname{dist}(x,\Gamma)^2\,dx
\]
where \(T\) is any full fundamental cell for the periods. One may restrict the infimum to saturated codebooks (covering radius at most one): on the period torus add points at distance at least one from all current centers, after first enlarging the periods to a sublattice if necessary so every nonzero period has length \(>4\). The maximal extension exists after finitely many additions, since the packing of disjoint open half-unit balls on the compact period torus gives a finite cardinality bound. Lifting this set preserves separation; distances only decrease. In particular \(\Theta_m<\infty\) and \(\Theta_m>0\). Indeed on any such torus the unit-gap packing bounds the fraction covered by radius \(1/4\) balls by \(2^{-m}\) (ratio to the disjoint radius \(1/2\) balls), giving the universal mean-square lower bound \(16^{-1}(1-2^{-m})\).

For a cube \(S\) of side \(b>4\), the following estimate is uniform in arbitrary \(\mathcal C\):
\[
 \frac1{|S|}\int_S \min\{\operatorname{dist}(x,\mathcal C)^2,1\}\,dx
                  \ge \Theta_m-O_m(b^{-1}).                   \tag{2}
\]
To see it, retain the code points in the closed \(S=[0,b]^m\), whose number is finite, and put them on the flat cubic torus of side \(b+1\). They remain one-separated in torus distance: for two representatives \(x,y\in S\), any nonzero period shift of their difference has some coordinate with absolute value at least \((b+1)-b=1\). Saturate on this torus as above (starting from any one point if necessary), let \(\Gamma\) be the lifted periodic extension, and cut a width-one collar from \(S\). In the inner cube \(S^-=[1,b-1]^m\), outside code points are at least distance one, and all inside points were retained. Thus
\[
 \min\{\operatorname{dist}(x,\mathcal C)^2,1\}\ge
       \operatorname{dist}(x,\Gamma)^2\qquad(x\in S^-),
\]
because the latter distance is at most one. Integrating over \(S^-\) loses at most \((b+1)^m-(b-2)^m=O_m(b^{m-1})\) from the torus moment, by the same distance bound. This proves (2) after division by \(b^m\).

Consequently for \(\tau\to\infty\),
\[
 \liminf_{\tau\to\infty}\ \inf_{\mathcal C}
    \mathbb E\,\min\{\operatorname{dist}(\tau G,\mathcal C)^2,1\}
                       \ \ge\ \Theta_m .                       \tag{3}
\]
Partition into side-\(b\) cubes, and use only cubes contained in \([-M\tau,M\tau]^m\). For fixed \(b,M\), the ratio of minimum to maximum Gaussian density on every such cube tends uniformly to one, since \(\|\nabla\log p_\tau(x)\|\le \sqrt m M/\tau\) there. Thus (2) lower-bounds the sum by \((1-o(1))(\Theta_m-O_m(1/b))\) times the probability of their union, which tends to \(\mathbb P(G\in[-M,M]^m)\). Send first \(\tau\), then \(b,M\), to infinity. Conversely for any fixed periodic \(\Gamma\) its bounded periodic distance function averages in the limit \(\tau\to\infty\) to the fundamental-cell mean: the periodized Gaussian tends uniformly to the flat probability density, since its Fourier coefficients at nonzero dual periods are \(\exp(-2\pi^2\tau^2\|\ell\|^2)\). This also follows by the same slowly varying density argument applied to fixed cells.

## 2. The controller reduction and its sharp logarithmic scale

Put \(H=\log(1/k)\), and choose
\[
   d_\pm=4\sqrt{H\pm H^{3/4}},\qquad
   \epsilon=e^{-H/2}\sqrt H,\qquad
   b_0=k^2H e^{H^{3/4}} .
\]
A feasible policy of cost \(O_m(k^2 H)\) is obtained by nearest-neighbor encoding and decoding for any fixed periodic saturated codebook dilated by \(d_+\). The displacement of the first state is at most \(d_+\). For any codebook of minimum gap \(d\), the decoding error of nearest-neighbor decoding is zero when \(\|Z\|<d/2\). Otherwise it is at most \(2\|Z\|\), since the sent center was an available competitor to the selected center. Thus the second-stage squared cost for the \(d_+\) code is at most
\[
    4\,\mathbb E\big[\|Z\|^2 1_{\{\|Z\|\ge d_+/2\}}\big]
       =O_m\big[(1+d_+^m)e^{-d_+^2/8}\big]
       =o(k^2H).                                             \tag{4}
\]
The fixed-dimensional Gaussian radial integral gives the bound, or one integration by parts followed by the standard polynomial tail estimate. Taking fixed periodic patterns with mean-square as close to \(\Theta_m\) as desired, the averaging in §1 shows
\(\limsup J_m/(k^2H)\le16\Theta_m\) when \(\sigma/\sqrt H\to\infty\).

For a converse let \(f,g\) be any pair of cost \(O(k^2H)\) with a fixed bound on the constant. Put \(r(y)=\mathbb E\|g(y+Z)-y\|^2\), and call \(y\) good when \(r(y)\le b_0\). Markov gives bad first-state probability \(O(e^{-H^{3/4}})\). For two good points separated by \(h>0\), distance-to-estimate classification as in the scalar proof has each conditional error probability \(\le4b_0/h^2\). The optimal equal-prior classifier for two unit-covariance Gaussian shifts observes only their difference direction and has error \(\Phi(-h/2)\). Thus \(h^2\Phi(-h/2)\le4b_0\). On \(\epsilon\le h\le1\) the left-hand side is at least \(\Phi(-1/2)e^{-H}H\), and on \(1\le h\le d_-\) it is at least \(cH^{-1/2}e^{-2H+2H^{3/4}}\); both are larger than \(4b_0\) for large \(H\). The relation distance \(<\epsilon\) is transitive among good points, since any two consecutive such links have total length \(<2\epsilon<d_-\) and the forbidden band cannot occur. Choosing one center per class gives a \(d_-\)-separated codebook \(\mathcal C\), with each good point within \(\epsilon\) of a center.

On the good event the encoder square error is at least
\(\min\{(\operatorname{dist}(X,\mathcal C)-\epsilon)_+^2,d_-^2\}\).
Dropping the bad event costs at most \(d_-^2 O(e^{-H^{3/4}})=o(H)\). Undoing the \(\epsilon\) displacement after clipping costs at most \(2d_-\epsilon=o(H)\) by Lipschitz continuity of the clipped square. Thus
\[
  \mathbb E\|X-f(X)\|^2\ \ge\
      d_-^2\,\mathbb E\min\{\operatorname{dist}((\sigma/d_-)G,\mathcal C/d_-)^2,1\}
         -o(H).
\]
The expectation on the right has liminf at least \(\Theta_m\) uniformly over codebooks by (3), since \(\sigma/d_-\to\infty\). A near-minimizing sequence is in the stated bounded-cost class, by the upper strategy; no optimizer existence is required. Since \(d_-^2/H\to16\), this gives \(\liminf J_m/(k^2H)\ge16\Theta_m\).

## 3. Evaluation in the plane

It suffices to consider saturated periodic packings, as in §1. Pass if necessary to a larger period cell whose shortest period has length \(>4\). Lift the planar Voronoi cells. Every center's Euclidean cell contains the disk of radius \(a=1/2\) about the center, and is contained in the closed disk of radius one, by saturation. It is a bounded convex polygon: only centers at distance at most two can contribute active inequalities, and separation bounds their number. Thus each cell projects injectively into the torus as a disk. The periodically projected face-to-face decomposition has \(F=N\) faces for the number \(N\) of centers modulo periods, every vertex has degree at least three, and each edge belongs to two faces. Euler on the torus gives \(V-E+N=0\) and \(3V\le2E\), hence \(E\le3N\). The mean number \(m_i\) of polygon sides is at most six, since \(\sum_i m_i\le2E\) even if some straight edges were subdivided. The same argument allows arbitrary cocircular multiple-site vertices without a generic perturbation.

Here are both classical polygon estimates with the exact normalizations. A convex \(j\)-gon \(P\) containing a radius-\(a\) disk centered at \(o\) satisfies
\[
 |P|\ge a^2 j\tan(\pi/j).                                    \tag{5}
\]
Move each supporting line to be tangent to that disk. The resulting polygon is contained in \(P\); if the consecutive outward unit normals have angle gaps \(\theta_i\in(0,\pi)\), its area is \(a^2\sum_i\tan(\theta_i/2)\). The gaps lie strictly below \(\pi\) because otherwise all normals lie in a closed half-plane and \(P\) is unbounded. Jensen, with sum of the gaps \(2\pi\), proves (5). The function \(j\tan(\pi/j)\) of real \(j\ge3\) is decreasing and convex, by differentiation or the perspective of the convex function \(\tan x\) through zero. Summing (5) and using the mean-side bound therefore gives
\[
               A/N\ge 6a^2\tan(\pi/6)=\sqrt3/2,             \tag{6}
\]
where \(A\) is total area of the period cell and \(a=1/2\).

For its moment about \(o\), split the polygon into triangles with apex \(o\) and two consecutive vertices of radii \(r,s\), opening angle \(\theta\in(0,\pi)\) and area \(B=rs\sin\theta/2\). The mean squared distance on such a triangle is \((r^2+s^2+rs\cos\theta)/6\), by uniform barycentric second moments. Consequently its integral of squared distance is at least \(B^2(2+\cos\theta)/(3\sin\theta)\). Cauchy–Schwarz over the triangles and the concavity of
\[
       g(\theta)=\frac{3\sin\theta}{2+\cos\theta},
       \qquad g''(\theta)=\frac{6\sin\theta(\cos\theta-1)}{(2+\cos\theta)^3},
\]
give
\[
           \int_P\|x-o\|^2\,dx\ \ge\ \frac{|P|^2}{F(j)},\qquad
           F(j)=j\,g(2\pi/j).                               \tag{7}
\]
The perspective \(F(j)\) is increasing and concave for \(j\ge3\): with \(x=2\pi/j\), \(F'=g(x)-xg'(x)\ge0\) since \(g\) is concave and \(g(0)=0\), and \(F''=x^2g''(x)/j\le0\). By Cauchy–Schwarz over the cells and Jensen on their side counts,
\[
   \frac1A\sum_i\int_{P_i}\|x-o_i\|^2\,dx
     \ \ge\ \frac{A}{\sum_i F(m_i)}
     \ \ge\ \frac{A/N}{F(6)}
     \ \ge\ \frac{\sqrt3/2}{18\sqrt3/5}=\frac5{36}.          \tag{8}
\]
The gap-one triangular lattice generated by \((1,0)\), \((1/2,\sqrt3/2)\) realizes equality: its cells are regular hexagons of inradius \(1/2\). The six shortest neighbor vectors have length one, and all other lengths are at least \(\sqrt3\), so their bisectors lie outside the hexagon of circumradius \(1/\sqrt3\). These cells realize equality in both elementary bounds. Thus \(\Theta_2=5/36\) and \(16\Theta_2=20/9\). In dimension one every one-separated periodic cell partition by consecutive gaps \(g_j\ge1\) has mean square \(\sum g_j^3/(12\sum g_j)\ge1/12\), with equality for the unit lattice. This recovers the scalar far-source constant without assuming any periodicity of an optimizer in the original controller problem.
