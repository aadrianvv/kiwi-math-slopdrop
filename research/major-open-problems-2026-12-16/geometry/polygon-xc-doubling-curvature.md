# Square-root extended formulations on doubling-curvature convex curves, and the smoothness barrier

Research draft; independent cold review and final priority audit pending. The upper theorem extends a deterministic geometric class from Kwan–Sauermann–Zhao. It does not settle the unrestricted planar worst-case exponent.

**Theorem A.** Let \(f\in C^1([a,b])\) be strictly convex and let \(\mu=df'\) be its Lebesgue–Stieltjes second derivative. Suppose that for nondegenerate closed intervals \(A\subset B\subset[a,b]\),
\[
 |B|\le3|A|\quad\Longrightarrow\quad\mu(B)\le D\mu(A).                   \tag{1}
\]
Every polygon with \(n\) distinct vertices on the graph of \(f\) has linear extension complexity \(O_D(\sqrt n)\). This holds for arbitrary vertex locations. Almost every \(n\)-tuple of graph parameters under any product distribution absolutely continuous in their horizontal coordinates has extension complexity at least \(\sqrt n\).

Consequently, for every fixed compact strictly convex planar body \(K\) definable in a polynomially bounded o-minimal expansion of the real field, every inscribed \(n\)-gon satisfies \(\operatorname{xc}(P)=O_K(\sqrt n)\). In particular this covers fixed strictly convex semialgebraic bodies and fixed regular real-analytic strictly convex closed curves, including finite-order zero curvature and, in the definable case, corners. It also covers \(C^{1,1}\) strictly convex curves with curvature a.e. bounded above and below by positive constants, and a finite patchwork of doubling-curvature graph arcs. No claim is made for all o-minimal expansions.

**Theorem B.** Put \(p(n)=\max\operatorname{xc}(P)\) over all planar convex \(n\)-gons. There is one fixed centrally symmetric, regular, strictly convex \(C^\infty\) closed curve \(\Gamma\), with curvature positive except at two infinitely flat points, such that for every \(n\ge3\) some inscribed \(n\)-gon satisfies
\[
             \operatorname{xc}(P)\ \ge\ \tfrac12p(n)-2.                 \tag{2}
\]
Thus extending square-root bounds to every fixed smooth strictly convex curve (constant allowed to depend arbitrarily on the curve) is equivalent to the full worst-case square-root bound. This is a reduction, not a super-square-root lower bound.

## 1. The separated slack inequality

For a chain edge with horizontal coordinates \(a'<b'\), write the vertex/facet slack at coordinate \(x\) as \(S(x;a',b')=f(x)-\ell_{a',b'}(x)\), where \(\ell_{a',b'}\) is the chord line. All chain-vertex coordinates not on that edge lie outside \((a',b')\). Put \(J(x;a',b')=\operatorname{conv}\{x,a',b'\}\) on the real line, and \(d(x;a',b')=\min(|x-a'|,|x-b'|)\).

If \(x>b'\), integration against \(d f'\) gives
\[
 \frac{S(x;a',b')}{x-b'}=
  \int_{a'}^{b'}\frac{t-a'}{b'-a'}\,\mu(dt)
       +\int_{b'}^x\frac{x-t}{x-b'}\,\mu(dt).                            \tag{3}
\]
For \(x<a'\) reflect the interval. The integrand on the interval \(J\) is the triangular ramp from 0 to 1 to 0, and is at least \(1/2\) on the interval between the midpoints of its two pieces. That interval has length \(|J|/2\). Thus by (1),
\[
 (2D)^{-1}d(x;a',b')\mu(J(x;a',b'))
   \ \le\ S(x;a',b')\ \le\
 d(x;a',b')\mu(J(x;a',b')).                                           \tag{4}
\]
At either endpoint both sides vanish, and all other slacks are positive.

Let \(X\) be an interval of length \(\epsilon>0\). Suppose \(v,a',b'\in X\), whereas \(w,c',d'\) are each at distance at least \(L\epsilon\) from \(X\), where \(L\) is an integer at least \(4\) and \(1+8D^4\). The two edges \([a',b']\) and \([c',d']\) are consecutive sample edges. Then
\[
           S(v;a',b')S(w;c',d')
                       \le S(w;a',b')S(v;c',d').                       \tag{5}
\]
Only the case of nonzero left side need be checked. Set \(r=|w-v|\), \(u=\min(|v-c'|,|v-d'|)\), and let \(A,B,C,E\) be the intervals \(J(v;a',b')\), \(J(w;a',b')\), \(J(v;c',d')\), \(J(w;c',d')\), respectively. We have \(r,u\ge L\epsilon\). By (4) the ratio of left to right in (5) is at most
\[
         4D^2\frac{\epsilon(r+u)}{(r-\epsilon)u}
                 \frac{\mu(A)\mu(E)}{\mu(B)\mu(C)}.                    \tag{6}
\]
The two measure ratios are controlled after matching them appropriately. If \(r\le2|C|\), the hull of \(C\cup E\) has length at most \(|C|+r\le3|C|\), and the hull of \(A\cup B\) has length at most \(r+2\epsilon\le3|B|\), since \(|B|\ge r-\epsilon\). Apply (1) to obtain \(\mu(E)\le D\mu(C)\) and \(\mu(A)\le D\mu(B)\). If \(r>2|C|\), the hull of \(B\cup E\) has length at most \(r+|C|\le3|B|\) (all its endpoints other than \(w\) are within \(|C|\) of \(v\)). The hull of \(A\cup C\) has length at most \(|C|+2\epsilon\le3|C|\). Now obtain \(\mu(E)\le D\mu(B)\) and \(\mu(A)\le D\mu(C)\). In both cases the measure quotient in (6) is at most \(D^2\), and the distance quotient is at most \(2/(L-1)\). This proves (5). In particular \(w\) need not lie in the same interval of the far color class as the edge \([c',d']\).

## 2. A small lift

We use two standard extension-complexity facts: Yannakakis' factorization theorem \(\operatorname{xc}(P)=\operatorname{rank}_+ M(P)\), and the following Shitov residual lemma, precisely [Kwan–Sauermann–Zhao, Lemma 10.1](https://arxiv.org/abs/2006.08836). If \(X\) is a set of consecutive vertices of a polygon and \(F_X\) is the set of its edges with both endpoints in \(X\), let \(R\) have rows indexed by vertices \(v\notin X\) and columns \(F_X\). If its rows are of the form
\(R_{v,f}=\alpha_v M_{v,f}-\beta_v M_{x_v,f}\) with \(\alpha_v>0,\beta_v\ge0,x_v\in X\), and \(R\ge0\), then \(\operatorname{rank}_+R\le8\). The lemma is for arbitrary polygons; it does not require circle geometry.

For \(n\ge4\), put \(q=\lceil\sqrt n\rceil\). Partition the \(n-1\) successive chain edges into at most \(q\) intervals of at most \(q\) edges each. The corresponding horizontal intervals have disjoint interiors, and each contains at most \(q+1\) sample vertices. None contains both endpoints of the full chain; thus its edge columns are exactly all polygon edges with both endpoints in its vertex block. The single closing edge is handled separately, at cost one.

Call two intervals separated if their distance is at least \(L\) times the smaller length. Assign colors in decreasing length order. An interval \(X\) of length \(\epsilon\) meets at most \(2L+3\) conflicting earlier intervals: expand \(X\) by \((L+1)\epsilon\) on each side so every conflicting interval of length at least \(\epsilon\) has at least \(\epsilon\) of length inside the expansion. Disjoint interiors give the count. Hence \(2L+4\) colors suffice.

Fix one color, label the vertices of each of its blocks by the distinct local labels \(1,\ldots,|X|\), and order these blocks by decreasing length. For any one label, let \(v_j\) be its row in block \(j\), with column set \(F_j\); omit blocks not having the label. Choose positive row factors \(\alpha_j\) such that
\[
     \alpha_j M_{v_j,f}\le\alpha_i M_{v_i,f}
            \quad\text{for all }f\in F_j\text{ and all }i.             \tag{7}
\]
Here is the exact induction (cf. [Kwan–Sauermann–Zhao, Lemma 10.3](https://arxiv.org/abs/2006.08836)). When adding block \(j\), the lower bounds on \(\alpha_j\) are \(\alpha_i M_{v_i,g}/M_{v_j,g}\) for \(g\in F_i,\ i<j\) and the upper bounds are \(\alpha_k M_{v_k,f}/M_{v_j,f}\) for \(f\in F_j,\ k<j\) with nonzero denominator. Off-block entries are positive. Each lower bound is at most each upper bound: use earlier (7) to replace \(\alpha_i M_{v_i,g}\) by \(\alpha_k M_{v_k,g}\), and then use (5) on \(X_j,w=v_k,g\in F_i\). Separation applies because both earlier blocks are at least as long as \(X_j\). No earlier rows or no upper bounds impose no difficulty; otherwise the upper bounds are positive. This produces the factors.

For each local label make one nonnegative row vector \(t\) across the entire color's columns, equal on the columns of each block to the rescaled row of that label in the block or to zero if it is absent. Subtract the vector of the corresponding label from each rescaled row in a block of this color. Leave other rows unmodified. By (7) the residual is nonnegative, vanishes on each block's local rows at its own columns, and for all remaining rows at those columns has exactly the form of the Shitov lemma above (with \(\beta=0\) when the label is not present). Its rank on those columns is at most 8, including adjoining zero rows. The label vectors have nonnegative rank cost at most \(q+1\) for the color. As nonnegative ranks are subadditive under column concatenation, summing over colors and restoring the closing edge gives
\[
       \operatorname{xc}(P)\le 8q+(2L+4)(q+1)+1 .
\]
The triangle and lower-dimensional cases are trivial. For the lower bound on almost all parameter tuples use [Kwan–Sauermann–Zhao, Theorem 5.1](https://arxiv.org/abs/2006.08836), which gives \(\operatorname{xc}(P)\ge\sqrt{\operatorname{trdeg}_{\mathbb Q}\mathbb Q(\text{vertex coordinates})}\). Outside the countable union of zero sets of nonzero rational polynomials in the \(n\) horizontal coordinates, those coordinates alone have transcendence degree \(n\). This is an existence/generic lower bound, never a statement about every sample.

## 3. Finite-type and tame curves

On a closed graph arc, (1) follows when \(\mu(dt)\) is comparable to \(dt\), or to \(|t-t_0|^\gamma dt\) with \(\gamma>-1\). For the latter, put \(\ell=|B|\). If \(B\) stays at distance at least \(\ell\) from \(t_0\), the density varies by at most \(2^{|\gamma|}\). Otherwise all its distances are at most \(2\ell\). If \(\gamma\ge0\), at least half the length of \(A\) lies at distance at least \(|A|/4\) from \(t_0\), giving the requisite lower bound by a constant times \(|A|^{1+\gamma}\); the upper bound is \((2\ell)^\gamma\ell\). If \(-1<\gamma<0\), the upper bound is the integral over the full interval of radius \(2\ell\), and the lower bound is \(|A|(2\ell)^\gamma\). Use \(\ell\le3|A|\) in either case.

For a fixed compact planar convex body with nonempty interior one can cover its boundary by finitely many local Lipschitz convex graph charts (reflect upper-facing charts). For example, at a boundary point \(p\) take the vertical axis toward an interior point \(o\). The projection of an interior ball at \(o\) contains a neighborhood of the horizontal coordinate of \(p\). The lower and upper vertical slice envelopes are respectively convex and concave on the interior of this projection and locally Lipschitz; near \(p\) only the lower envelope occurs, since the upper envelope lies above the interior ball. A line segment going beyond \(p\) in the opposite direction cannot belong to the body, by the segment-to-interior property of convexity. Compactness gives a finite cover by smaller closed arcs in these charts.

For a body definable in a polynomially bounded o-minimal expansion, the graph functions are definable with real parameters. By unary piecewise smoothness and o-minimality, on each chart there are only finitely many break points after restriction to the compact arc so that between them \(f\) is \(C^2\) and \(f''>0\). Indeed the zero set of the nonnegative \(f''\) consists of finitely many points and intervals, and strict convexity forbids any such interval. Near an endpoint \(t_0\) of one of these pieces, substitute \(x\mapsto t_0\pm1/x\) in [Miller's asymptotic power theorem](https://doi.org/10.1090/S0002-9939-1994-1195484-5) to obtain \(f''(t)\sim c|t-t_0|^\gamma\), \(c>0\). As the monotone derivative \(f'\) is bounded on this compact Lipschitz graph arc, the fundamental theorem of calculus on interior intervals shows \(f''\) is integrable up to the endpoint; hence \(\gamma>-1\). The one-sided derivative extends continuously from this piece to its endpoints, and the graph is \(C^1\) on its closed one-sided interval. Separate each side of a corner; its curvature atom never enters the measure of either closed one-sided graph. Each piece splits into two short endpoint arcs with power-comparable density and a compact interior with positive continuous density. All satisfy (1). The regular real-analytic case also follows directly by the analytic graph theorem and the finite vanishing order of \(f''\) at isolated zeros. In the \(C^{1,1}\) uniformly curved case the graph curvature identity makes its a.e. second derivative bounded above and below on each chart.

Assign each sample vertex to a single chart piece, including endpoints. If the subpolygons have \(n_i\) vertices across at most \(m\) fixed chart pieces, their convex hull of union has extension complexity at most the sum of their individual extension complexities plus \(m\). Indeed use the usual homogenized disjunctive lift: \((y_i,t_i)\) lies in the cone over each extension, \(t_i\ge0,\ \sum_i t_i=1\), and project to the sum of the weighted images. Boundedness of each extension makes \(y_i=0\) for a zero weight; the explicit \(t_i\ge0\) cost is at most one per piece, even for a point. Hence the bound is \(O_K(\sum_i\sqrt{n_i}+m)=O_K(\sqrt n)\). No estimate of the constant in terms of semialgebraic description complexity is claimed.

## 4. A single smooth curve containing every worst-case obstruction, up to 2

Take any sequence of finite strictly convex lower chains at horizontal locations with strictly increasing consecutive slopes. Each chain can be matched exactly by a \(C^\infty\) function with \(f''>0\) on a neighborhood of its sampling interval. To see it, subtract a sufficiently small positive quadratic from the vertex heights so that the resulting polygonal slopes are still strictly increasing. Extend the polygonal interpolant by its terminal affine pieces and convolve with a nonnegative compactly supported smooth mollifier of mass one. This remains convex and converges uniformly on compact sets to the polygonal function. Re-add the small quadratic and correct the finitely many remaining height errors by disjoint fixed smooth bumps equal to one at their own vertices. The \(C^2\) norm of the correction goes to zero with mollifier width. For small enough width, the correction is smaller in second derivative norm than the positive quadratic's curvature.

Affinely rescale the horizontal axis of the \(j\)-th chain and its interpolant \(g_j\) to a compact interval \(J_j\) strictly inside \(I_j=(2^{-j},3\cdot2^{-j-1})\). Use a smooth cutoff \(\chi_j\) equal to one on \(J_j\), zero outside \(I_j\), in \([0,1]\), with the usual \(O_k(2^{jk})\) derivative bounds (the \(J_j\) may all be chosen as the middle third before interpolation). Use a fixed base \(b(x)=\exp(-1/x^2)\) for \(x\ne0\), \(b(0)=0\), and prescribe
\[
      f''(x)= b(x)\Bigl(1-\sum_j\chi_j(x)\Bigr)
                       +\sum_j a_j\chi_j(x)g_j''(x).
\]
Choose \(a_j>0\) so small that every derivative of \(a_j\chi_jg_j''\) of order at most \(j\) has supremum at most \(2^{-j^2}\). The supports are disjoint, and the derivatives of both perturbation terms are smaller than every power of \(|x|\) at zero. Thus \(f''\) is smooth, positive at every \(x\ne0\), and flat at 0. Integrate twice. On each \(J_j\), \(f-a_jg_j\) is affine; the curve therefore contains an invertible affine image of every chain as prescribed.

For clarity this graph arc can be included in one smooth closed oval with exactly two flat-curvature points. Parameterize a compact subarc containing all blocks and a small negative interval by arclength, orient with positive curvature, and choose its endpoints away from zero. Its total turning is less than \(\pi\) as it is a graph with finite slopes. Extend its \(C^\infty\) arclength curvature to a positive function on the two ends of a larger interval so its integral on that interval is exactly \(\pi\) and its values near both outside endpoints are the same positive constant. This is possible by continuing the original curvature on very short endpoint neighborhoods, interpolating with positive cutoffs to a common small positive constant, and adding a nonnegative smooth interior bump in a complementary subinterval to reach the prescribed integral. Periodically extend this curvature with period \(L\) equal to the full interval length. Its tangent field has \(T(s+L)=-T(s)\), so integration yields a closed regular curve of period \(2L\), containing the given arc up to a rigid motion. For each base point its inward normal projection increases strictly while the turning angle advances from 0 to \(\pi\) and decreases strictly until \(2\pi\), when it returns to zero. Thus the tangent line is a unique supporting line, the curve is embedded and is the boundary of its strictly convex hull. There is one flat point in each half-period.

Now choose an \(n\)-gon attaining \(p(n)\) for each \(n\); the maximum exists since the possible values are integers between 3 and \(n\). Split its vertices along upper/lower chains after choosing an axis with distinct horizontal coordinates, and reflect the upper chain vertically if necessary. At least one chain's convex hull has extension complexity \(\ge p(n)/2-1\), by the two-set disjunctive lift (including their common extreme endpoints is harmless). Use these chains in the preceding construction. The harder chain has at least three vertices, since at least one of the two chains does when \(n\ge3\). If it has fewer than \(n\) vertices, add any enough new sample points of the fixed graph strictly to the right of that block. All old lower facet inequalities hold on the entire convex graph outside their own consecutive endpoints. Add the upper-chord inequality of the old chain to the enlarged polygon; since the enlarged polygon already satisfies the old lower inequalities and contains the old polygon, this single cut recovers exactly the old polygon. A single halfspace cut can increase extension complexity by at most one (pull it back through an extension), so the enlarged \(n\)-gon has complexity at least \(p(n)/2-2\). All selected points are vertices by strict convexity. This proves Theorem B.

## Prior and scope

Kwan–Sauermann–Zhao, *Extension complexity of low-dimensional polytopes* (Trans. AMS 2022, [arXiv 2006.08836](https://arxiv.org/abs/2006.08836)), prove the deterministic bound \(24\sqrt n\) for arbitrary cyclic polygons in Theorem 1.3, and random fixed-dimensional results in Theorems 1.1–1.2. Their §§10–11 supply exactly the rescaling/block mechanism used here and credit the residual lemma to Shitov; their circle slack inequality in §12 does not assume or prove the measure-comparability inequality (5). The new geometric mechanism is (3)–(6) and its application to doubling-curvature and tame boundary arcs. [Fiorini–Rothvoß–Tiwary (DCG 2012)](https://arxiv.org/abs/1107.0371) established generic \(\Omega(\sqrt n)\) and logarithmic upper bounds for regular polygons. Shitov's [PLMS 2026](https://doi.org/10.1112/plms.70137), [arXiv 1412.0728](https://arxiv.org/abs/1412.0728), proves \(p(n)\le147 n^{2/3}\); his Conjecture 61, a super-square-root lower along a subsequence, is not decided by either theorem here. Qualitative \(C^\infty\) regularity really leaves that whole question, by the one fixed curve in Theorem B. Neither theorem is a statement on extension complexity of arbitrary convex bodies, nor on positive-semidefinite lifts.

Targeted searches (17 December 2026) for the precise boundary regularity and nonnegative-factorization extensions returned the cyclic and random theorems, not the doubling curvature or one fixed smooth hard oval statements; this is provisional priority. Kiwi's main R412 is instead a metric-embedding approximation into fixed graph topology, not a linear lifting or nonnegative-rank bound. Kiwi and Cinna indexes did not surface a duplicate. 
