# Feder–Pomeau–Swendsen random parking: two rigorous lower bounds from isolated cavities

19 December 2026. Research manuscript; independent check requested. This is a one-sided result, not a proof of either predicted equivalent.

## Statement and exact prior

Run continuum random sequential adsorption (RSA) in \(\mathbb R^d\), \(d\ge2\), from the empty state: the input is a unit-intensity Poisson process on space–time and a proposed center is accepted if its distance from every earlier accepted center is \(>1\). Write \(X_t\) and \(X_\infty\) for the centers at time \(t\) and at saturation, \(\rho_t,\rho_\infty\) for their number intensities, and \(Q=[-1/2,1/2]^d\). There are dimension-dependent \(c>0,t_0<\infty,h_0>0\) such that
\[
 \rho_\infty-\rho_t\ \ge c\,t^{-1/d}\qquad(t\ge t_0).
\tag{1}
\]
Moreover, if the radial excess pair measure of the saturated process is
\[
 \nu(J)=\mathbb E\sum_{x\in X_\infty\cap Q}
       \sum_{p\in X_\infty\setminus\{x\}}{\bf1}\{|p-x|-1\in J\},
\]
then for every Borel \(J\subset(0,h_0)\),
\[
 \nu(J)\ \ge c\int_J \log(1/s)\,ds.
\tag{2}
\]
In particular the annular excess is at least \(c h\log(1/h)\); the usual dimensionless radial pair correlation function has a version satisfying \(g_2(1+s)\ge c\log(1/s)\) almost everywhere near zero. The physical coverage deficit for balls of radius \(1/2\) is \((2^{-d}|B^d|)(\rho_\infty-\rho_t)\). Null distance-one contacts do not change the process.

**Prior and scope.** [Feder (1980), *J. Theoret. Biol.* 87, 237–254](https://doi.org/10.1016/0022-5193(80)90358-6) pp. 248–250 and 253 report the hard-disk simulations, the inverse-square-root approach, and the apparent divergence of the radial pair distribution. [Pomeau (1980), pp. L194–L196, especially (3)–(6)](https://www.electronicsandbooks.com/edt/manual/Magazine/J/Journal%20of%20Physics%20A%20Mathematical%20and%20Theoretical/1980%20Volume%2013/0305-4470_13_6_006.pdf#page=3) and [Swendsen (1981)](https://doi.org/10.1103/PhysRevA.24.504) give the small-cavity explanation in general dimension. Pomeau explicitly uses the same near-threshold \(d+1\)-neighbor Voronoi cavity, assumes the effective end of configuration building, and extrapolates a positive cavity density at the threshold. Neither the isolated-cavity mechanism nor its predicted exponents are claimed as new. Here both lower sides follow rigorously in the actual infinite stationary dynamics by a positive-density protected family of early cavities. Neither a matching upper bound nor a full equivalent is proved. [Baule (2017)](https://doi.org/10.1103/PhysRevLett.119.028003) explicitly distinguishes the analytical monodisperse one-dimensional solution from the observed general coverage exponents; his exact nonspherical results concern one-dimensional substrates. [Penrose (2001)](https://doi.org/10.1007/s002200100387) gives a standard infinite-volume construction and spatial jamming limit; the estimate here concerns decay in physical Poisson time.

## 1. Strict guards around a near-degenerate cavity

Choose \(d+1\) independent generic directions \(u^0_1,\ldots,u^0_{d+1}\) in small spherical patches about the vertices of a regular simplex. In these patches their convex hull contains \(0\) in its interior, they are affinely independent, and all pair distances are strictly greater than 1. Independently sample a dense sequence of directions with uniform law, adding a direction if its distance from each previously chosen direction is \(>1\). Sphere packing bounds the number accepted. The eventual finite set \(S\) covers the sphere by closed chordal balls of radius 1: a direction missed by all closed balls would have an open neighborhood met by candidates arbitrarily late. Consequently \(\min_{v\in S^{d-1}}\max_{u\in S}v\cdot u\ge1/2\).

In fact the inequality is strict almost surely. The left side is the centered inradius of \(\operatorname{conv}S\), thus is the smallest positive distance from zero to one of its facet hyperplanes. Each facet contains \(d\) affinely independent chosen points. For every fixed \(d\)-tuple of distinct candidate indices (including indices of the initial independent patched directions), the hyperplane of such a tuple almost surely does not have distance \(1/2\) from zero. Condition on the first \(d-1\) directions, which almost surely span an affine \((d-2)\)-plane. The possible unit normals of hyperplanes through that plane form a unit circle in a two-dimensional space. Orient a putative normal to give offset \(1/2\); the resulting nonzero linear level restricts this circle to at most two points. Each resulting hyperplane has zero surface measure on the sphere for the remaining independently sampled direction. Take the countable union over tuples. Fix a deterministic successful realization, and write \(S=(u^0_1,\ldots,u^0_M)\).

For some \(\eta>0\), the open unit balls centered at \(S\) cover \(0<|x|\le1+\eta\): with \(x=rv\) choose a center \(u\) maximizing \(v\cdot u\), then \(|x-u|^2=1+r^2-2rv\cdot u<1\). Let \(a>0\) be a common positive lower bound for \(\min_v\max_{i\le d+1}v\cdot u_i\) on small closed patches about the chosen first \(d+1\) directions. Fix \(0<r_0<\min(a,1/10)\). By compactness, the covering of \(r_0\le |x|\le1+\eta\) and all strict separations persist if the extra guards \(u_i^0\), \(i>d+1\), are moved radially to \((1+\epsilon)u_i^0\) for a sufficiently small fixed \(\epsilon>0\). They persist under sufficiently small perturbations of all centers, and on the corresponding shifted annulus \(r_0\le |x-z|\le1+\eta\) for sufficiently small \(z\), by applying the same stability to the shifted centers. Fix disjoint small open candidate boxes about these guard positions and the original simplex positions. Choose small compact patches \(U_i\) of positive surface measure inside the earlier direction patches, and a small compact box \(Z\) about zero of positive volume. Restrict the first \(d+1\) centers to
\[
 p_i=z+(1+\delta)u_i,\qquad z\in Z,\quad u_i\in U_i,\quad 0<\delta<\delta_0.
\tag{3}
\]
Choose all patches, \(\delta_0\), and boxes small enough that (3) lands in the stipulated boxes, all center distances remain \(>1\), the annular cover holds, and all the extra centers are at distance \(\ge1+\epsilon/2\) from \(z\).

There is a subset of the early Poisson input of fixed positive density in these parameters: require exactly one input in each box during \([0,1]\), and no other input during that interval in a fixed bounded buffer containing the closed 1-neighborhood of all the boxes and every \(B(z,1+\eta)\), \(z\in Z\). In particular no earlier input is allowed in the eventual pocket. This has a fixed positive probability. Conditional on it all the specified centers are accepted, irrespective of past/exterior input or their relative arrival times, and their locations have independent constant densities in the boxes. The map (3) is a smooth coordinate map in local spherical charts, also at \(\delta=0\): the inverse recovers the circumcenter by the nonsingular linear system supplied by the affinely independent tuple, then its positive radius and directions. After shrinking patches it has Jacobian bounded above and below by positive constants down to \(\delta=0\) in the product of Lebesgue and spherical measures. Thus the early event with parameter restrictions has joint density uniformly bounded above and below in \((z,u_1,\ldots,u_{d+1},\delta)\) and extra-center locations in smaller fixed boxes. In particular every interval of allowed \(\delta\)'s carries at least constant times its length in probability, uniformly over the later process.

## 2. First arrivals in a protected pocket

Conditional on the chosen early template, consider
\[
 F_\delta=\{x:|x-z|<r_0,\ \ |x-p_i|>1\ \text{for all }i\le d+1\}.
\]
It contains \(B(z,\delta/2)\). On the other hand, if \(r=|x-z|\le r_0\), positivity of the spanning directions supplies \(u_i\cdot(x-z)\ge ar\) for some \(i\). Hence for \(\delta\le1\),
\[
 |x-p_i|^2-1\le 3\delta+r^2-2(1+\delta)ar
 \le 3\delta-ar.
\]
It follows that \(F_\delta\subset B(z,C\delta)\), with \(C=4/a\). Choose \(\delta_0\) so small that \(2C\delta_0<1\), \(C\delta_0<\min(r_0,\eta,\epsilon/4)\), and \(B(z,C\delta_0)\subset Q\) for all \(z\in Z\). The extra guards cannot block any point of \(F_\delta\), and the permanent early guards exclude all other centers in \(B(z,1+\eta)\) outside the pocket. Every possible competitor within distance 1 of any pocket point is in this ball. Consequently the first input in \(F_\delta\) after time 1 is accepted, regardless of the exterior process, and blocks its entire pocket. The waiting time is exponential with rate \(|F_\delta|\); its position is uniform in \(F_\delta\) and independent of that waiting time. In particular \(c\delta^d\le |F_\delta|\le C_d\delta^d\).

The unique point has not arrived by time \(t\) with probability \(\exp(-(t-1)|F_\delta|)\). It is counted in \(X_\infty\setminus X_t\) inside \(Q\). Integrating the lower density of templates gives
\[
 \mathbb E\#\big((X_\infty\setminus X_t)\cap Q\big)
 \ge c\int_0^{\delta_0} e^{-C_d(t-1)\delta^d}\,d\delta
 \ge c' t^{-1/d}.
\]
This is (1) by stationarity. Every count used is integrable by hard-core packing.

## 3. A contact density from the same pockets

Fix one early simplex blocker, say \(p_1\). Use coordinates \(x=z+\delta(su_1+w)\), \(w\perp u_1\), with \(|w|<\zeta\) and \(|s-1|<2\zeta\) for a fixed sufficiently small \(\zeta>0\). For all \(i\ne1\) among the simplex blockers, \(u_i\cdot(su_1+w)\) is uniformly bounded below 1 since at \(s=1,w=0\) the original directions have uniformly positive separation. Thus \(|x-p_i|>1\) in the patch: exactly,
\[
 |x-p_i|^2-1=2\delta(1-u_i\cdot(su_1+w))+\delta^2|su_1+w-u_i|^2.
\]
The remaining scalar excess is
\[
 b(s,w)=|x-p_1|-1=\sqrt{(1+\delta-\delta s)^2+\delta^2|w|^2}-1.
\]
It crosses zero at \(s_0=(1+\delta-\sqrt{1-\delta^2|w|^2})/\delta=1+O(\delta\zeta^2)\). In the patch it decreases with derivative magnitude between \(\delta/2\) and \(\delta\) when \(\delta_0\) is small. Therefore for every \(w\) in the patch and every \(b\in(0,c_0\delta)\), with \(c_0>0\) fixed, there is a corresponding \(s\) in the patch. Those points are in \(F_\delta\), by these inequalities and smallness of \(\delta\). For any Borel \(J\subset(0,c_0\delta)\), their volume is at least \(c\delta^{d-1}|J|\) by changing variable from \(s\) to \(b\) and restoring the spatial Jacobian \(\delta^d\). The uniform pocket point therefore produces a pair with \(p_1\) of excess in \(J\) with probability at least \(c|J|/\delta\).

Count the pocket point as the first member of the pair (it lies in \(Q\)); the blocker need not lie in \(Q\). Conditional uniformity, the fixed positive early density, and Tonelli give
\[
 \nu(J)\ge c\int_0^{\delta_0}\frac{|J\cap(0,c_0\delta)|}{\delta}\,d\delta
       =c\int_{J\cap(0,c_0\delta_0)} \log(c_0\delta_0/s)\,ds.
\]
Shrink \(h_0\) to obtain (2). For any null Borel \(J\), the input PPP has no such pair in any bounded space–time box by its second factorial moment measure; a countable union handles all input pairs. Thus \(\nu\) is absolutely continuous, locally finite by packing, and its radial density equals \(d|B^d|\,\rho_\infty^2(1+s)^{d-1}g_2(1+s)\) in the standard isotropic normalization. This proves the claimed almost-everywhere bound. No assumption on the full distribution of late chambers, or on its contact regularity, was used.
