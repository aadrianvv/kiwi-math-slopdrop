# An exact mean-scale upper rate for three-dimensional polytopal boundary hulls

Let \(K\subset\mathbb R^3\) be a full-dimensional convex polytope sampled on its boundary, with positive bounded densities continuous on individual facets. Let \(Q_n\) denote either the Poisson hull of intensity \(n\mu\) or the fixed-\(n\) hull, and put \(X_n=n(V_2(K)-V_2(Q_n))\), \(M=\log n\). This manuscript builds on the geometric and exponential-order estimates in [mean-scale concentration](random-polytope-wall-surface-mean-scale.md). It is about fixed positive mean-scale deviations, not the larger-threshold vacancy rate.

**Theorem.** There is an explicit stationary two-wall process, defined below, with positive pressure \(\Lambda(\theta)\). For some \(\theta_0>0\), in both sampling models,
\[
 \lim_{n\to\infty}M^{-1}\log\mathbb E e^{\theta X_n}
     =\Lambda(\theta)\qquad(0<\theta<\theta_0). \tag{1}
\]
Writing \(m=\lim\mathbb E X_n/M>0\), there is \(\eta_0>0\) such that, for \(m<x<m+\eta_0\),
\[
 \lim_{n\to\infty}M^{-1}\log\Pr(X_n>xM)=-I(x),
 \qquad
 I(x)=\sup_{0<\theta<\theta_0}\{\theta x-\Lambda(\theta)\}>0. \tag{2}
\]
Equivalently \(I\) is the upper-tail block rate of the stationary process. The result does not assume differentiability of \(\Lambda\). It does not identify a negative-deviation rate, or an exact rate for all fixed \(x>m\).

## 1. The ideal block and its upper rate

Index the finitely many vertex–edge halves by \(j=(v,F)\). In each of its two incident walls let \(x\) be distance along the axial line from \(v\), and \(z\ge0\) the distance from that line, measured on the unit transverse ray in that wall. For each \(j\) use two **independent** Poisson processes on \(x,z\ge0\) with intensities \(g_i(v)\,dx\,dz\), where \(g_i(v)\) is the wall density at \(v\); take all the pairs independent. In the fixed projection plane \(E\) exposing \(F\), let \(d_i(E)\in[0,1]\) be minus the scalar product of the exposing unit normal with ray \(i\), and let \(J(E,F)\in[0,1]\) be the length projection factor. Define \(H_j(E,u)\) to be \(u\) times the infimum of \(\sum_i w_i d_i(E) z_i\) over finite convex combinations of points of these two processes with \(\sum_i w_i x_i\le u\). This is the limiting relaxed programme from the mean-scale companion; it has the same value with equality in that constraint. Define
\[
 S_T=c_{3,2}\sum_j\int_{E:F\ {\rm visible}} J(E,F)
                 \int_0^T H_j(E,e^s)\,ds\,dE.
\]
Write \(S_{T,\beta}\) if only retained planes from the mean-scale companion are used (every visible edge has margin and projection factor at least \(\beta\)). The same point process is used simultaneously for all the angles for a given \(j\).

For each \(j\), changing variables to \((s,t)=(\log x,xz)\) makes the Poisson intensities constant in these coordinates. Translation in \(s\) is therefore stationary and ergodic, and the respective pointwise log integrands are measurable shift-equivariant functions. On a log cell \([a,r_0 a]\), \(1<r_0<6/5\), all the \(H_j(E,u)\) are bounded by \(r_0 a\) times the minimum of \(z\) among points of a single wall in \(x\in[a/2,3a/4]\), since this point alone is feasible in the relaxed programme and \(d_i(E)\le1\). This bound has a uniform positive exponential moment. A fixed finite residue coloring gives independence within colors of the leaf strips. Hölder across colors and the finitely many halves gives a uniform constant \(t_0>0\) with
\[
 \log\mathbb E e^{t_0 S_T}\le C(T+1).
 \tag{3}
\]
In particular the pointwise field is integrable; its mean yield is \(m=\mathbb E S_1/2\), by the bulk mean formula in the mean-scale companion and exhaustion in the retained angles.

The Poisson positive association inequality applies to this loss: insertion of points only decreases the scores. For integer \(T,U\), the two factors \(e^{\theta S_T}\) and \(e^{\theta(S_{T+U}-S_T)}\) are decreasing functions of the same independent Poisson points (approximate by finite windows, then truncate the factors; the inequality passes by bounded/dominated convergence or monotone truncation). Stationarity gives superadditivity of \(\log\mathbb E e^{\theta S_T}\). The same reasoning with indicator events \(\{S_T>2Tx\}\) and \(\{S_{T+U}-S_T>2Ux\}\) gives
\[
 \Pr(S_{T+U}>2(T+U)x)\ge
 \Pr(S_T>2Tx)\Pr(S_U>2Ux).
\]
Thus Fekete gives the exact limits \(\Lambda(\theta)=\lim(2T)^{-1}\log\mathbb E e^{\theta S_T}\) and \(I(x)=-\lim(2T)^{-1}\log\Pr(S_T>2Tx)\), along integers. To see the association directly for scores without high-window assumptions, the programme using a finite local window decreases pointwise to the full relaxed programme as that window increases; clip the resulting cost, with empty window cost interpreted as infinity before clipping. Atoms at the thresholds cause no difficulty for strict events: approximate the indicator from below by continuous increasing functions of the bounded cost and then use monotone convergence in that approximation. The pressure of a retained set satisfies \(\Lambda_\beta(\theta)\uparrow\Lambda(\theta)\) as \(\beta\downarrow0\), since the superadditive pressure is the supremum of its finite integer length values, which increase by monotone convergence.

The rate \(I\) is finite for every finite \(x\): for one half and a positive-measure compact set of visible angles both \(d_i(E)\) and \(J\) are bounded below. Vacate all two-wall points with \(x\le2e\) and \(z\le C_x\). For all \(u\in[1,e]\) any feasible convex combination has at least half its weight on \(x\le2e\), so this event makes \(S_1>2x\) when \(C_x\) is large. Using different thresholds in the preceding association coupling and concatenating integer lengths gives convexity at rational mixing coefficients; monotonicity of \(I\) gives the same inequality at a real coefficient by rational approximation from the side with a weakly larger mixed threshold. In particular \(I\) is continuous on \(x>0\). Monotone bounding between adjacent integer lengths extends the pressure and upper rate limits to real \(T\to\infty\). The ergodic theorem gives \(I(x)=0\) for \(x<m\) and then for \(x=m\). Tail integration, (3), and a finite grid on each bounded normalized range give the Laplace identity
\[
 \Lambda(\theta)=\sup_{x\ge0}\{\theta x-I(x)\}\qquad(0<\theta<t_0).
 \tag{4}
\]
Indeed the portion \(S_T/(2T)>L\) is exponentially negligible as \(L\to\infty\) using (3) at \(t_0>\theta\); bound each other subinterval by its left-end tail, then decrease grid mesh, using continuity of \(I\) at positive arguments.

One also has \(I(m+\eta)\le C\eta^2\) for small \(\eta>0\). Here is a finite-intensity likelihood argument avoiding a mixing assumption under a tilted law. In a chosen half thin both walls by a factor \(1-\epsilon\) only in the mark region \(0\le xz\le K_0\), \(-4\le\log x\le T+4\), where \(K_0\) is fixed. For any \(s\in[0,T]\) use normalized \(x/e^s,e^sz\). On a fixed positive-measure angle set as above, consider the event that there is exactly one cheap point in a fixed rectangle with \(1/4<x/e^s<1/2\), \(e^sz\) very small, and no other point of either wall with \(x/e^s\le2\) and \(e^sz\le C_1\) (use a fixed \(C_1>0\)). The event has fixed positive probability. If thinning deletes that unique cheap point, every feasible combination must spend half its weight at heights at least a fixed positive constant; before thinning the cheap point alone was feasible. The resulting increase is at least a fixed positive constant, uniformly over the angles, on an event of probability \(c\epsilon\). Other thinning changes only increase loss. Consequently the thinned mean of \(S_T/(2T)\) is at least \(m+c'\epsilon\) for all \(T\). The second moments of \(S_T/(2T)\) are uniformly bounded under thinning, by the guard bound with intensity at least half the original and Jensen over time. Cauchy–Schwarz then gives a positive lower bound (possibly depending on \(\epsilon\)) on the thinned probability of \(S_T/(2T)>m+c'\epsilon/2\). The log likelihood of the thinned law relative to the original is an affine function of the Poisson count in the altered region; its thinned mean is \(O(\epsilon^2T)\) and variance \(O_\epsilon(T)\). Thus with thinned probability tending to one it is at most \(C\epsilon^2 T\), for each fixed \(\epsilon\). Intersect with the positive-probability event and change measure, obtaining the quadratic rate upper bound.

Finally, if \(\omega_\beta\) is the measure of excluded projection planes then
\[
   S_T-S_{T,\beta}\le C\omega_\beta
                  \sum_j\sum_{O(T+1)\ {\rm cells}} G_{j,\rm cell}, \tag{5}
\]
where the guard variables are as used for (3). In particular for every fixed \(a>0\) the normalized log probability of difference \(>aT\) tends to \(-\infty\) in the iterated limit \(T\to\infty,\beta\downarrow0\). The bound is uniform over plane degeneracies because \(d_i,J\le1\).

## 2. Geometry, division into independent pieces, and useful observations

We first work in the Poisson model. We use the notation and geometry of §§1–3 of the mean-scale companion. For a retained plane and a half-edge, \(H_n(E,u)=n u h\,\delta_n(E,y)\) is the exact radial programme value with mean \(Y=1\); \(D=-\nu\cdot Z\) and \(Z=n u z\), with vector transverse displacement \(z\). Uniformly for those angles,
\[
 |Y-x/u|\le C_\beta D/(n u^2),\quad D\ge\beta n u|z|,
 \quad x\ge-C_K |z|. \tag{6}
\]
Here \(x\) denotes signed axial position in all of \(K\), even away from the tube, and the last bound follows from a positive vertex-cone functional. The first is (2) of the companion with its margin. On an event of failure \(O(e^{-c_\beta M^2})\) the radial formula holds and all its factors \(1-\delta_n/2\) are \(1-o(1)\), by the interior-ball and Hausdorff bounds of that companion. At \(u_0=n^{-1/2}M\), the contribution of the endpoint intervals \(u<u_0\) on this event is bounded by the missing boundary mass in balls \(B(v,C_\beta u_0)\), times \(C n\). For an upper bound this missing mass may be computed from just the local samples in the enclosing wall boxes of that proof. The two-dimensional vacancy grid (minimum side \(1/(C_\beta n u_0)\), fixed inner mesh) gives their total bound \(D_{\rm end}\) the tail
\[
       \Pr(D_{\rm end}>t)\le\min(1,\exp[C_\beta\log M-c t]).
 \tag{7}
\]
The coefficient \(c>0\) can be taken independent of \(\beta\): \(C_\beta\) scales the box sizes, not the fraction of a large missing mass that its inner vacancy staircase captures. A constant change in minimum side ensures a bounded discarded normalized mass. Density bounds and the projection-to-old-wall constant are fixed.

There are deterministic log cells of ratio \(r_0\) covering \(u_0\le u\le L_F/2\). The two real strip minima in §2 of the companion give a common angular upper guard \(G_{j,\rm cell}\) for \(H_n(E,u)\) throughout a cell after success: with small enough transverse cutoff \(c_\beta a\), their axial occupancies genuinely bracket the radial programme by (6). The maximum of their two suitably scaled depths has a uniform exponential moment, even when outputting zero on failure. The tail coefficient is independent of \(\beta\): the strip intensity below depth \(t/(n a)\) is at least \(c t\) up to the cutoff. The joint failure probability is \(O(e^{-c_\beta M^2})\) and fixed coloring gives
\[
 \Pr\!\left(\sum G_{j,\rm cell}> B_0 M\right)\le e^{-K M}
 \tag{8}
\]
for any prescribed \(K\), on choosing \(B_0\) large. Subsets of \(k\) cells have small positive log moments \(O(k)\); the constants in the log moment **parameters** are independent of \(\beta\). The upper bound for cell integrals uses \(d_i,J\le1\), fixed log length and a convex interpolation between the two guard points.

Fix parameters \(0<\delta<1/12\) and a large separation \(R\). For each half choose left and right cut locations \(A,B\) respectively from
\[
 [n^{-1/2+\delta},n^{-1/2+2\delta}],
            \qquad [n^{-2\delta},n^{-\delta}],
\]
on the deterministic log grid, using candidate centers separated by \(4\log R+O(1)\). There are \(\Omega_{\delta,R}(M)\) candidates in each band and each seam \([A/R,RA]\), respectively \([B/R,RB]\), meets \(O_R(1)\) cells. On the good event in (8) one can select cuts so the sum of guards of the seam cells is \(O_{\delta,R,B_0}(1)\), separately in each band, by averaging across disjoint enlarged seams. We never condition a point law on the random choice of cuts: take a union bound, or sum upper bounds for the moments, over the at most \(O(M^{2\#j})\) deterministic vectors of cut choices. Their log cardinality is \(o(M)\).

For fixed cuts, the core interval is \([RA,B/R]\). The core samples of each half are only the two-wall rectangles
\[
          A\le x\le B,\qquad 0\le |z|\le z_*=\frac{\Gamma M}{n R A}. \tag{9}
\]
For \(u\) in the core, any discarded point of normal distance \(>z_*\) has \(D\ge \beta\Gamma M\). In a convex combination of normalized cost at most \(C_0M\), these points carry weight at most \(C_0/(\beta\Gamma)\). Points \(x>B\) carry at most \(2/R\) weight if the mean actual \(Y\) is at most 1, by the two mean bounds of (6); for ideal means the same bound follows directly. Deleting these points and renormalizing raises the mean \(x/u\) by at most \(O(C_0/(\beta\Gamma)+1/R)+o(1)\), because the total negative normalized \(x\) is \(O_\beta(M/(nu^2))=o(1)\) by (6). The cost rises by at most the reciprocal of the retained weight. A useful point with \(x<A\) must have \(-C_K z_*\le x<A\), \( |z|\le z_*\). The full-model sampling intensity of this useful zone is at most
\[
            C n(A z_*+z_*^2)\le C\Gamma M/R+o(1). \tag{10}
\]
Indeed it is a thin strip of axial length \(O(A+z_*)\) on the incident walls. On a nonincident wall through \(v\), solving its wall equation for \(x\) bounds the area by \(C z_*^2\); other walls stay away. The same bound in the ideal two-wall model uses only the incident-wall term. All core boxes in (9) are independent for fixed cut choices: \(z_*/A=o(1)\) uniformly, so boxes near a common vertex lie in disjoint narrow angular wedges about distinct edge rays (the two sides of one edge are in different wall interiors). For the lower comparisons use a common deterministic \(A,B\) across halves. Then the actual useful zones with \(x<A\) are also disjoint from all core boxes. A zone is disjoint from its own core. Near a different edge ray the angle separation rules out a point on any of its core boxes, since along that ray the point is at axial distance at least \(A\) and its distance to the first ray's line is bounded below by \(cA\). Distinct edges at a vertex cannot be opposite rays, since the vertex cone is pointed; other vertices have disjoint neighborhoods.

Exterior intervals \(u_0\le u\le A/R\), \(RB\le u\le L_F/2\) use only strip guards outside all core boxes. For their own half the strips have \(x<A\) or \(x>B\). Where they approach a common vertex, choose the cutoff \(c_\beta a\) also smaller than a fixed multiple of the separation of edge directions, so the strips of different halves cannot meet a core box. Otherwise the core boxes are too close to the vertices to meet the strips, including near the midpoint of the same edge from the other endpoint. The boxes in (7) are likewise outside all the core inputs. The exterior cells number \(O(\delta M+\log M+1)\) across the fixed edge list, uniformly in cut choices. Thus a common upper bound \(D_{\rm out}\) from these cells and (7) is independent of the core inputs and for some fixed \(t_1>0\),
\[
       \log\mathbb E e^{t D_{\rm out}}
          \le C\delta M+O_{\beta,R}(\log M+1),\qquad 0<t\le t_1.
 \tag{11}
\]
Use the finite coloring, then Hölder with (7). The parameter \(t_1\) is independent of \(\beta,\delta,R,\Gamma\).

## 3. Exact positive pressure by upper comparison

For each fixed cut vector form the core surrogate \(Z_{\rm core}\) by integrating, with the same \(c_{3,2}J\,du/u\,dE\), the **relaxed** cost restricted to (9), requiring mean \(x\le(1-\gamma)u\), capped at \(C_0 M\). Here \(0<\gamma<1/20\); choose \(C_0\) sufficiently large depending on \(B_0\), and later \(\Gamma\gg C_0/(\beta\gamma)\), \(R\gg1/\gamma\). On the good events in (7)–(8) and the radial event, this surrogate upper-bounds the actual core contribution up to \(o(M)\), uniformly in cut vectors. The left guard point has \(x\le3u/4\) and its scaled height is at most a fixed multiple of \(B_0M\); it lies in (9) by the choice of \(\Gamma,R\) and \(u\ge RA\). Thus the cap on the core surrogate is not binding. Equation (6) makes the true average \(Y\le1-\gamma/2\) for any such near-minimizer. For equality append a very remote guard point on the same wall, with axial position in a fixed interval strictly inside the edge and with \(|z|\le n^{-1+\delta}\). Such a point for every half exists except with probability \(O(e^{-c n^\delta})\); this interval can be chosen away from core boxes at either endpoint. At \(u\le B\le n^{-\delta}\), its normal cost is bounded and its \(Y\) is at least \(c/u\). Mixing with weight \(O(u)\) restores mean 1 at cost increment \(O(u)\), uniformly. This proves the claimed upper bound on the actual core. The nonnegative upper envelope, (11), and the chosen seams thus bound the retained-angle \(X_{n,\beta}\) by \(Z_{\rm core}+D_{\rm out}+O_{\delta,R,B_0}(1)+o(M)\) on the good event for its chosen cuts.

For each fixed cut vector couple the actual core to independent homogeneous pairs of lower densities \(n(1-\epsilon)g_i(v)\) inside (9), with fixed \(\epsilon>0\), legitimate for all sufficiently large \(n\) by facetwise continuity at the finitely many vertices. Extend each lower-density pair independently outside (9) to the ideal full quadrant. Require it to have no points with \(x<A,\,z\le z_*\), of joint probability at least \(\exp(-C\Gamma M/R)\), independently of the actual core (and the actual exterior). For every normalized ideal core coordinate compare the full relaxed programme at \(u'=(1-4\gamma)u\). If its cost at \(u'\) is \(\le C_0 M\), remove from a near-minimizing combination the high and right points as in §2; no low left points exist under the conditioning. Choose the removed weight \(\le\gamma\) by the order of parameters above. After renormalization its mean \(x\) is \(\le(1-\gamma)u\), it is a combination of actual core points, and the cost at scale \(n u\) is at most \((1+C\gamma)\) times the ideal cost at \(n u'\). If the ideal cost exceeds \(C_0M\), the capped surrogate already satisfies this upper bound. The shift \(\log(1-4\gamma)\) does not change the stationary block distribution. Individual core lengths are at most \(M/2\); by nonnegativity they can be extended to that length, independently by half. Rescale \(z\) to absorb the lower-density factor \(1-\epsilon\). Therefore
\[
 \mathbb E e^{\theta Z_{\rm core}}
 \ \le\ e^{C\Gamma M/R}
 \mathbb E\exp\!\left[\frac{\theta(1+C\gamma)}{1-\epsilon}
                                S_{M/2,\beta}\right]. \tag{12}
\]
For clarity, (12) multiplies the actual expectation by the probability of the independent ideal emptiness event, compares pointwise on it, then drops the event on the ideal expectation. It does not assert an exponentially negligible coupling error.

Globally \(0\le X_n\le C nU_n\) by the projection argument for the missing boundary mass \(U_n\). The fixed mesh vacancy grid of the surface tail theorem gives
\[
       \Pr(nU_n>s)\le\min(1,\exp(CM-c s)),\qquad
       \log\mathbb E e^{t_2 X_n}\le CM                   \tag{13}
\]
for some \(t_2>0\). This follows from the same fixed-mesh argument for the whole wall list and entropy \(O(M)\); thresholds of \(O(1)\) may be absorbed into the constants. By Hölder at such a \(t_2\), the total contribution of the exceptional sets in (8) and its superexponential companions to the small positive exponential moment is negligible: choose \(K\) as large as needed, and hence \(C_0\) and then \(\Gamma,R\). For each fixed cuts use independence of (11) and the core moment; summing over cut choices costs \(o(M)\) in logarithms. Equations (11)–(12) give
\[
 \limsup M^{-1}\log\mathbb E e^{\theta X_{n,\beta}}
 \le \Lambda_\beta\!\left(\frac{\theta(1+C\gamma)}{1-\epsilon}\right)
                                  +C\delta+C\Gamma/R .
\]
Hold \(\beta\) fixed, take \(\delta\downarrow0\), \(R\to\infty\) after \(\Gamma\) is fixed for the desired \(\gamma\), then \(\gamma,\epsilon\downarrow0\); all intermediate constants are fixed while \(n\to\infty\). The pressure is convex and finite, hence continuous in this small positive interval. For the omitted planes use \(X_n-X_{n,\beta}\le C\omega_\beta nU_n\) as in §1 of the companion. Apply Hölder with exponents \(p,q\) with \(p>1\) close to 1, and use (13) and Jensen at \(\theta q C\omega_\beta\). The omitted-angle log cost divided by \(M\) is \(O(\theta\omega_\beta)\), for fixed \(p\) and small \(\beta\). Then take \(\beta\downarrow0\), \(p\downarrow1\). This proves the desired pressure upper bound for some \(\theta_0>0\) independent of \(\beta\).

## 4. Lower comparison and identification of the exact range

Use the deterministic \(A=n^{-1/2+\delta}\), \(B=n^{-\delta}\) for every half, so each core has log length \(T_n=(1/2-2\delta)M-2\log R\). Couple the actual core points as subsets of the quadrants of homogeneous upper densities \(n(1+\epsilon)g_i(v)\) inside (9), extending the comparison process outside independently. Force no **actual** useful left points in (10), probability at least \(\exp(-C\Gamma M/R-o(1))\), independently of the actual core and the whole ideal extension. At every retained angle and core \(u\), if the actual radial cost is at most \(C_0 M\), take a near-minimizing actual convex combination with mean \(Y=1\). With the margin choices of §3, remove high and right points by §2. The residual is a combination of core points, with cost at most \((1+C\gamma)\) times the actual one, and mean \(x\le(1+C\gamma)u\) by (6). It uses the two incident walls: any nonincident wall containing \(v\) has \(|x|\le C_K |z|\), impossible in (9) for large \(n\), and any other wall stays away. The ideal full relaxed score at \((1+C\gamma)u\), with its own normalization, is thus at most \((1+C'\gamma)\) times the actual cost. On the event that the ideal scores stay below \(C_0 M\) throughout these cores, also actual costs exceeding \(C_0M\) satisfy the same comparison. The ideal failure probability is at most \(O(M e^{-c C_0 M})\), by the common exponential strip guards, uniformly including over all retained angles. Together with the good radial event this gives
\[
 X_n\ \ge\ \frac{(1-o(1))(1-C'\gamma)}{1+\epsilon}\,S_{T_n,\beta}
          \quad\text{in the comparison coupling on the specified events.} \tag{14}
\]
Nonnegative unused angles and axial parts were discarded in this lower bound. The ideal score's common shift in log \(u\) does not change its distribution. The radial event is superexponentially likely; it need not be independent.

For the pressure lower bound, use (14) and independence of the actual emptiness event. The ideal upper-cutoff failure contributes a negligible small-positive exponential expectation by (3) and Hölder, with arbitrarily large decay by the choice of \(C_0\); the radial failure is negligible by the same reasoning. Then let \(R\to\infty\) after the choice of \(\Gamma\), \(\delta,\gamma,\epsilon\downarrow0\), and finally \(\beta\downarrow0\), using \(\Lambda_\beta\uparrow\Lambda\). This proves the lower half of (1). For probability tails, (5) permits replacing \(S_{T_n,\beta}\) in (14) by \(S_{T_n}\) at a cost of an arbitrarily large exponential error if one allows an arbitrarily small extra normalized threshold. More precisely, for a given \(x>m\) and multiplicative slack in (14), choose \(\beta\) so the ideal difference at the chosen additive slack has rate greater than the finite \(I\) at the enlarged threshold. Then choose \(C_0\) making the cutoff failure rate greater as well, \(\Gamma\) for this \(\beta,\gamma,C_0\), and \(R\) so \(\Gamma/R\) is as small as desired. Squeeze by continuity of \(I\) while shrinking the slacks and \(\delta\). It follows for every fixed \(x>m\) that
\[
       \liminf M^{-1}\log\Pr(X_n>xM)\ge -I(x).             \tag{15}
\]
This does not require the pressure upper bound for large \(\theta\).

By the mean-scale concentration result already proved, (15) implies \(I(x)>0\) for \(x>m\). By convexity and the quadratic bound in §1, for \(x=m+\eta\) small every positive right slope is at most
\[
        \frac{I(m+2\eta)-I(m+\eta)}{\eta}\le4C\eta
\]
after increasing \(C\). The left slope is strictly positive by the secant from \(m\). Thus there is a supporting slope in \((0,\theta_0)\) for small fixed \(\eta>0\). The Laplace identity (4) gives the dual equality in (2) on this interval. Use (1) and Chernoff at this slope for the matching upper bound to (15).

To transfer to fixed size, couple all models using the same sample sequence and independent counts of means \(n_\pm=n(1\pm n^{-1/4})\). Their inequalities \(N_-\le n\le N_+\) fail superexponentially on the \(M\) scale, and surface loss is monotone in sample count. This sandwiches the fixed-size tail using the Poisson theorem and continuity of \(I\), since the scale factors \(n/n_\pm\) and \(\log n_\pm/M\) tend to one. For the positive log moment upper bound use \(\Pr(N_-\le n)\,\mathbb E e^{\theta n\Delta(Q_n)}\le \mathbb E e^{\theta n\Delta(Q_{N_-})}\) by the independent count and monotone prefix hulls. For the lower bound the Poisson \(N_+\) expectation restricted to \(N_+\ge n\) is at most the fixed-size moment, while the discarded expectation is negligible by (13) and Hölder with the superexponentially rare count event. Convex finite pressures squeeze the slightly perturbed \(\theta n/n_\pm\) by fixed nearby \(\theta\)'s. This proves (1)–(2) in both models. \(\square\)

**Scope and prior work.** For one fixed scalar angle, the ideal programme collapses to the left-lower convex boundary of a planar quadrant Poisson process after pooling the two rescaled wall heights. This is the same classical object used in the interior-polygon area studies of [Cabo–Groeneboom](https://doi.org/10.1007/BF01204952) and [Groeneboom](https://arxiv.org/abs/1111.2504). Here the different angles are correlated through their common two wall processes, and the paper proves a positive log-pressure and a local (in threshold) exact mean-scale upper rate for the 3D boundary-sampled surface loss. The proof does not give a closed elementary formula for the pressure and does not settle whether boundary/vertex vacancy mechanisms change the rate farther above the mean. It gives no exact lower-tail analogue. Initial targeted searches found scalar interior-polygon CLTs but not this two-wall angular pressure or its seam transfer.
