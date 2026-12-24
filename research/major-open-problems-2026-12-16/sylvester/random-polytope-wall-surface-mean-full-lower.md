# Full lower mean-scale rate: the vertex-shock variational formula

Let \(K\subset\mathbb R^3\) and its boundary law satisfy the assumptions of the [upper](random-polytope-wall-surface-mean-rate.md) and [local lower](random-polytope-wall-surface-mean-lower-rate.md) mean-scale papers. Use \(X_n=n(V_2(K)-V_2(Q_n))\), \(M=\log n\). For each vertex \(v\), let \(S_{v,T}\) be the sum of the stationary ideal blocks of the halves \((v,F)\) for every incident edge \(F\), with the original \(c_{3,2} J\) angular integrals. These half processes are independent, with their actual vertex-wall densities and rays; within each half all angles use the same points. Use pressure and rate **per unit log time**, not per two units:
\[
 \lambda_v(-\theta)=\lim_{T\to\infty}T^{-1}\log\mathbb E e^{-\theta S_{v,T}},
 \qquad
 J_v(y)=-\lim_{T\to\infty}T^{-1}\log\Pr(S_{v,T}<Ty)\quad(y>0).
\]
Put \(J_v(0)=\deg(v)\), justified by the [endpoint paper](random-polytope-wall-surface-mean-endpoint.md).

**Theorem.** For every \(\theta\ge0\), in both sampling models,
\[
 \lim_{n\to\infty}\frac1M\log\mathbb E e^{-\theta X_n}
   =\Psi(-\theta):=\sum_v\max\!\left\{-1,\frac12\lambda_v(-\theta)\right\}. \tag{34}
\]
For every fixed \(x>0\),
\[
 \lim_{n\to\infty}\frac1M\log\Pr(X_n<xM)=-\mathcal I(x),\qquad
 \mathcal I(x)=
  \min_{\substack{x_v\ge0\\\sum_v x_v=x}}\ 
  \sum_v\min_{0\le t_v\le1/2}
                  \{1-2t_v+t_v J_v(x_v/t_v)\},                \tag{35}
\]
where the term at \(t_v=0\) is 1. Equivalently \(\mathcal I(x)=\sup_{\theta\ge0}\{-\theta x-\Psi(-\theta)\}\). This is the entire **lower** fixed mean-scale tail; above the mean this lower-tail rate is zero. It makes no claim about the full positive-pressure/upper-tail range.

In (35) the variable \(1/2-t_v\) is the macroscopic portion of the vertex's half-edge log length removed by one sufficiently close vertex sample; its exponential cost is \(1-2t_v\). The unremoved part uses the independent ideal half processes. In contrast, the independent ideal processes alone would generally overcharge the lower deviations far below the mean.

## 1. Local geometry used at every vertex

For every vertex fix a small boundary neighborhood \(D_v\) cut out by a ball; make these disjoint. Choose narrow wedges around **all** its incident edge rays in \(D_v\), pairwise disjoint, with coordinates \(x>0,\ |z|\le\xi x\), where \(x\) is axial position and \(z\) transverse displacement. On this part of each incident boundary the wedge contains only the two edge walls; this follows from \(|x|\le C |z|\) on every wall containing \(v\) but not the edge, with the other walls a positive distance from \(v\). In the two edge walls the coordinates \((x,|z|)\) have area \(dx\,d|z|\). Outside a wedge the transverse distance is at least \(c_K|P-v|\) for points in \(D_v\), by \(x\ge-C_K|z|\) if \(x\le0\) and by \(|z|>\xi x\) otherwise. A point outside \(D_v\) and with \(x=o(1)\) in the upper sense \(x\le o(1)\) has \(|z|\) bounded below by a positive constant, again using \(x\ge-C_K|z|\).

Let \(a=n^{-1/2}M\), \(b=n^{-\delta}\), \(B=n^{-\delta/2}\), with \(0<\delta<1/12\) fixed for the limit in \(n\). On the retained projection planes with fixed margin \(\beta>0\) the exact radial programme at \(u\in[a,b]\) has score \(H_n(E,u)\), normalized cost \(D\) and balance \(Y\) as in (6) of the upper-rate paper:
\[
  |Y-x/u|\le C_\beta D/(nu^2),\quad D\ge\beta nu|z|,
                \quad x\ge-C_K|z|.                           \tag{36}
\]
All ray vectors of the wedge are the original ones. Use the real two-strip brackets of the upper-rate paper in these local edge wedges. With failure \(O(M e^{-c_\beta L_0 M})\) each actual cost and chosen guard cost are at most \(L_0 M\), for arbitrarily large fixed \(L_0\) (increase threshold constants if necessary). Indeed all used strips have \(x\asymp u\), allowed depth a small constant times \(u\), so bounding the normalized depth at \(L_0M\) is possible uniformly because \(nu^2\ge M^2\). The angular left guard has \(x/u\le3/4\). The bracket event, fixed interior-ball event and small Hausdorff event can be imposed simultaneously, the latter two failing superexponentially in \(M\). On their good set the radial area factor is \(1-o(1)\) uniformly over retained planes.

Suppose that all points of \(D_v\) have radius at least \(r>0\). Consider only \(u\ge U\ge a\) such that \(nUr\ge M^3\). On the good set just described, every real normalized radial programme at that half and angle over \(U\le u\le b\) is bounded below, up to multiplicative \(1-O(\gamma)-o(1)\), by the full ideal relaxed programme constructed as follows:
* Augment all real points in its two-wall wedge with \(x\le B\) to homogeneous quadrant points of intensity \(n(1+\epsilon)g_i(v)\), independently by half prior to adding any specified exceptional point, where \(\epsilon>0\) is fixed. Continuity at \(v\) makes the domination possible for large \(n\), since the wedge part with \(x\le B\) lies within \(O(B)\) of \(v\).
* Optionally one specified real wedge point may be represented instead by a point of the same height and the same wall ray with a new axial position in \([0,\gamma U]\). The mean requirement for the ideal programme is \(x\le (1+3\gamma)u\), with the score normalized at \(n(1+3\gamma)u\). 

To prove the comparison, take a near-minimizing actual combination of cost at most \(2L_0M\) and mean \(Y=1\). Its mean \(x/u\le1+o(1)\), with total negative axial part \(o(1)\), by (36) uniformly for \(u\ge a\). Drop all points with \(x>B\), carrying \(O(b/B)=o(1)\) weight, and renormalize; the mean and cost increase by at most \(1+o(1)\) and the negative axial part stays \(o(1)\). Every remaining point outside the edge wedge has height at least \(c_\beta n u\min(r,r_*)\), and hence at least \(c_\beta M^3\) when the lower radius \(r\le r_*\). Replace all these high points with the real left guard at total new weight at most \(K\) times their combined weight, where \(K\) is a fixed numerical constant. The calculation in §2 of the local lower-rate paper applies: for \(w\) removed, set weight \(\min(Kw,1)\) on the guard and only decrease the other weights, preserving an axial mean bound \(1+o(1)\). The guard's cost is charged to the removed high heights, and it lies in the retained wedge \(x\le B\). The optional extra point's axial shift increases the mean \(x/u\) by at most \(\gamma\). The resulting combination is feasible at the relaxed threshold \((1+3\gamma)u\). Changing the cost scale causes factor \(1+3\gamma\). This proves the claimed bound, with a uniform small multiplicative slack. One can take fixed slack \(1-C\gamma\) for the radial factor and all these errors at large \(n\).

## 2. Upper bound on the negative pressure, including the annulus insertion

Use \(t_0=1/(n a)\) and bin the actual nearest distance to \(v\) in \(D_v\) as in the endpoint paper: initial case radius at least \(t_0\), otherwise radius in \([r,er)\) for \(r=t_0e^{-k-1}\), \(k\ge0\). In the initial case set \(U=a M^3\); in bin \(k\) put \(U=a M^3 e^{k+1}\). Then \(n U r=M^3\) (using \(r=t_0\) in the initial case), and the previous section applies from \(U\) to \(b\) when \(U<b\). Define the log duration \(d_{n,k}=\log(b/U)\) for these cases. There are \(O(M)\) bins with \(U<b\). All further bins together have probability at most
\[
  \Pr(r_v< C M^3/(n b))\le C n (M^3/(n b))^2
       =\exp[-(1-2\delta)M+O(\log M)].                        \tag{37}
\]
Here and below \(r_v=\infty\) for an empty neighborhood. The initial case has duration \((1/2-\delta)M-O(\log M)\) and bin \(k\) has that duration minus \(k+1\).

In the initial case condition on no point within radius \(t_0\); all outside Poisson restrictions are independent by wedge. Use the augmentation of §1 and drop the probability of the inner vacancy for an upper bound. In bin \(k\), below radius \(r\) there is no point, while in the annulus \([r,er)\) there is at least one. Condition on the inner vacancy, independently of every outside input; drop its probability in upper bounds. The annulus occupancy is handled via
\(\mathbf1_{\{\text{occupied}\}}\le\sum_{P\in\Pi\cap{\rm annulus}}1\).
For each term let \(P\) be the specified point optionally treated separately in §1. Apply Mecke to the outside Poisson process before augmenting, so the input consists of an unconditional outside process with an inserted annulus point integrated against \(n\mu\). The baseline wedge inputs, including any other annulus points, are independent by wedge and can be augmented as before. If the specified point is outside all wedges it is simply one of the removed high points. If it is in one wedge, move its axial position to an independent uniform coordinate in \([\gamma U/2,\gamma U]\), preserving its height and wall ray. This is precisely an allowed optional point in §1 and affects at most one wedge. Its unnormalized image measure \(\rho\) on this wall is supported in
\[
        D=[\gamma U/2,\gamma U]\times[0,er].
\]
Write \(\lambda\) for the corresponding augmented intensity. The image density obeys
\[
   \frac{d\rho}{d\lambda}\le \frac{C r}{\gamma U}
       \le \frac{C n r^2}{\lambda(D)},\qquad
                 \lambda(D)\asymp \gamma n U r\asymp\gamma M^3.       \tag{38}
\]
Indeed integrate the original bounded density \(n\,d x\,d z\) over an axial interval of length \(O(r)\) on the annulus and divide by the new axial width \(\gamma U/2\). This treatment includes annulus points arbitrarily close to the edge line: no small-height lower cutoff is imposed.

Apply Mecke once more, now to the homogeneous process in this wedge. For any ideal nonnegative moment test \(F\le1\) incorporating all the augmented half fields at this vertex, the contribution of the moved point's integral is at most
\[
 C n r^2\, \mathbb E\!\left[F\,\frac{N(D)}{\lambda(D)}\right]
 \le C n r^2\,O(M)\,\mathbb E F + C n r^2 e^{-M^2}.            \tag{39}
\]
Use \(N(D)\le M^4\) and the Poisson tail for the remaining count expectation; fixed \(\gamma>0\) can be absorbed in constants. For a point outside the wedges the trivial bound is \(Cnr^2\,\mathbb E F\). Thus the annulus cost is \(\exp(-2k+O(\log M))\), with an error harmless even for large \(\theta\). Importantly this uses the actual mark of the one exceptional point; it is not assumed to be high or independent of its own edge field. All other annulus points were already contained in the baseline augmented processes.

Apply this to \(F=\exp[-\theta' S_{v,d_{n,k},\beta}]\), where \(\theta'=\theta(1-C\gamma)/(1+\epsilon)\). Here \(S_{v,d,\beta}\) uses the retained angles and the same half weights. Axial shifts are common in log coordinates and do not change its stationary distribution; divide the intensities \(n(1+\epsilon)g_i(v)\) back to \(g_i(v)\) by the transverse scaling, accounting for the denominator in \(\theta'\). The true \(X_n\) is bounded below on the good event by the sum of these vertex contributions for their respective bins, by the radial identity, §1 and nonnegativity of all unused portions. For a fixed vector of bins the applications of Mecke and augmentation factor over the disjoint \(D_v\). More explicitly, on the good event the pointwise upper bound for \(e^{-\theta X_n}\) is valid for **every** selected annulus point, so one can sum over all selected labels before integrating. Then drop the good-event indicator, use Mecke for each noninitial nonterminal bin, and factor the augmented moments. Summing the vector of bins is bounded by the product of the sums of these single-vertex estimates, including (37). The total error of the original bad geometry and guard events can be made smaller than \(e^{-K M}\) for any prescribed fixed \(K\), by the choice of \(L_0\) and the superexponential errors. The test \(e^{-\theta X_n}\le1\) makes this sufficient.

Let \(\lambda_{v,\beta}\) denote the per-unit-log-time pressure of the truncated-angle ideal block. It exists for every negative argument by Poisson association and stationarity as in the local lower-rate paper. For any fixed \(h>0\), by the definition of its limit the block log expectation at every duration \(d\) beyond a fixed constant is at most \(d(\lambda_{v,\beta}(-\theta')+h)\); shorter durations can be absorbed into an additive constant. In bin \(k\) the resulting exponent, up to \(o(M)+O(hM)\), is
\[
  -2k+\big((1/2-\delta)M-k\big)\lambda_{v,\beta}(-\theta').
\]
It is affine in \(k\). Maximization across the available bins, the initial case and the terminal case (37) gives
\[
 \limsup_n M^{-1}\log\mathbb E e^{-\theta X_n}
 \le \sum_v \max\{-(1-2\delta),\ (1/2-\delta)\lambda_{v,\beta}(-\theta')\}.
\]
The exponentially decaying errors are negligible (choose \(K>v_0+1\)). Take \(h,\gamma,\epsilon,\delta\downarrow0\) and then \(\beta\downarrow0\). The angle exhaustion holds for arbitrary fixed \(\theta\): (5) of the upper-rate manuscript bounds the angle difference by a decreasing guard envelope of mean \(C\omega_\beta(T+1)\), so association of the increasing exponentials gives a log-pressure error at most \(C\theta\omega_\beta\), as in §3 of the local lower-rate paper. Negative pressures are finite and continuous at every negative argument by convexity and Jensen. This proves the upper bound in (34) for every \(\theta\).

## 3. Matching lower bound with partial vertex shocks

Use any prescribed \(0\le t_v\le1/2\) and \(y_v>0\) for vertices with \(t_v>0\); the latter need only satisfy \(\sum_v t_v y_v<x\). For \(t_v<1/2\) force one sample of radius at most \(r_n=n^{-1+t_v}\) from \(v\), independently by vertex, via its ball in \(D_v\). Its probability has log asymptotic \(-(1-2t_v)M\), since the Poisson mean is comparable to \(n r_n^2\). For \(t_v=1/2\) impose no such condition. These occupancy events are increasing, and need not be independent of other conditions used below.

On the early axial interval \([a,\min(b,n^{-t_v})]\) at a forced vertex, this one point gives an upper bound of \(O(1)\) on the total retained-angle normalized loss (summed over its incident halves). Indeed \(r_n/a=o(1)\) and its mean \(Y\) is \(O_\beta(r_n/u)<1/2\) for large \(n\), by (36) and \(D\le n u r_n\). For equality append a cheap right anchor for each half, in a fixed axial interval strictly inside the edge with normal height at most \(n^{-1+\delta}\). Such anchors exist with failure \(O(e^{-c n^\delta})\); they are increasing occupancy events. At \(u\le b\) each anchor has cost \(O(1)\) and \(Y\ge c/u\), requiring only weight \(O(u)\). This yields radial cost at most \(C_\beta n u r_n+O(u)\); its \(du/u\) integral is \(O_\beta(1)\) because \(n r_n n^{-t_v}=1\). For \(t_v=0\) this covers the whole central interval. For \(t_v=1/2\) the early interval is empty.

For each vertex with \(t_v>0\) choose \(\delta<t_v\). On the late interval from \(\max(a,n^{-t_v})\) to \(b\), break into blocks of fixed log length \(L\). The number of full blocks is \((t_v-\delta)M/L+o(M)\). In each block use all the ideal half fields for this vertex as lower-tail comparison, but compute an **actual upper surrogate** from only finite two-wall rectangles per half, as in §4 of the local lower-rate paper. Points are restricted to \(x/a'\in[R_1^{-1},R_1 e^L]\), \(n a'|z|\le R_1\) at block start \(a'\), with the exact radial mean \(Y=1\). For \(L,R_1\) fixed these local finite fields converge to the ideal restricted rectangle fields uniformly over all block starts and over the finitely many vertices: the rectangles lie in the two-wall charts, with uniformly converging densities and vanishing coefficient shear (36). As \(R_1\to\infty\) the restricted fields approximate the full field on the finite block. Explicitly, one left point of \(x/a'<1/2\) and one right point with \(x/a'>2e^L\) exist at finite heights almost surely in the full ideal process, and guarantee uniform bracketing over \(u\) and the retained planes when included. The exact-mean cost for each coordinate decreases to the relaxed limiting cost as the rectangle grows, by finite feasible mixtures and far-right equality repair in the ideal, and stable bracketing lets uniform vanishing coefficient errors pass to the integral. Boundedness on a first successful finite bracketing rectangle allows dominated convergence for each coupled configuration. Hence for any fixed \(p_v<\Pr(S_{v,L}<L y_v)\), all these actual block surrogates have probability at least \(p_v\) of giving \(<L y_v\), for \(R_1\) chosen large and then all sufficiently large \(n\). Ignoring excluded angles in the surrogate only helps this probability. Block events are increasing and may overlap in their sampling rectangles; no independence across blocks is used.

Demand also the fixed good interior-ball event and that the complementary actual radial loss be at most a small chosen slack times \(M\). Here complementary means the excluded angles, the ends \(u<a\), the region \(u>b\), and the short unfinished late log cells not covered above, not the already handled early shrunk parts. The radial maximum attained along a fixed projected ray is increasing with more points (no hit means maximal deficit), so the small-complement event is increasing everywhere; on interior success its integral is the actual complementary part. The expected complementary bound is \(O((\delta+\omega_\beta)M+\log M+L)\) by the mean-scale geometry and the strip means as in §4 of the local lower-rate paper. Thus by choosing \(\delta,\beta\) small relative to the slack, the interior/small-complement/cheap-right-anchor conjunction has probability at least \(1/2\) for all large \(n\). Association multiplies this probability, the vertex occupancy probabilities and each block's increasing-event probability. On the resulting event, the true \(X_n<xM\), using \(\sum_v t_v y_v<x\) with the chosen slack and the early \(O(1)\) bounds. Accordingly, after \(p_v\) approaches its allowed value, \(L\to\infty\), and \(\delta\downarrow0\),
\[
 \liminf_n M^{-1}\log\Pr(X_n<xM)
    \ge -\sum_v \{1-2t_v+t_v J_v(y_v)\}.                     \tag{40}
\]
If \(t_v=0\) its contribution is 1 and there is no block. The finite \(L\) and its rectangle width are fixed while sending \(n\to\infty\); associating the many blocks does not require exponential-equivalence of those finite-window laws.

## 4. Convex identification and transfer

The ideal finite-block lower rates are finite, convex and nonincreasing by stationarity and association, as in the local lower-rate paper. The endpoint record calculation applies to a single vertex block: \(\deg(v)\) independent halves and rate normalization \(T\), so \(\lim_{y\downarrow0}J_v(y)=\deg(v)\). Also \(J_v(y)=0\) for \(y\) at or above its mean. Thus \(J_v\) is continuous on \(y\ge0\), bounded by \(\deg(v)\), and its negative Laplace identity is
\[
             \lambda_v(-\theta)=\sup_{y\ge0}\{-\theta y-J_v(y)\}
                       \quad(\theta\ge0).
\]
The terms \(1-2t+tJ_v(x_v/t)\) are jointly convex continuous on \(x_v\ge0,\ 0\le t\le1/2\): this is the perspective transform for \(t>0\) and \(tJ_v(x_v/t)\to0\) uniformly as \(t\downarrow0\) by boundedness. The two nested compact minimizations give a convex, nonincreasing \(\mathcal I\), continuous including at \(x=0\). For (40) one may minimize first at \(x-\alpha\), approximate each \(y_v=0\) with a small positive one at no higher cost, then let \(\alpha\downarrow0\). Hence (40) gives the lower bound with \(\mathcal I\) in (35).

Directly taking the transform of (35) gives
\[
\begin{split}
 \sup_{x\ge0}\{-\theta x-\mathcal I(x)\}
 &=\sum_v \sup_{0\le t\le1/2}\{-1+2t+t\lambda_v(-\theta)\}\\
 &=\sum_v\max\{-1,\tfrac12\lambda_v(-\theta)\}.
\end{split}
\]
Conversely this transform recovers \(\mathcal I\) at every \(x>0\) by the supporting slopes of the convex nonincreasing function. The lower probability bound implies the pressure lower bound by integrating against the negative exponential (alternatively use \(e^{-\theta X_n}\ge e^{-\theta xM}\) on \(X_n<xM\) and optimize \(x\)); this and §2 prove (34). Chernoff and the transform now give the probability upper bound matching (40).

The fixed-size version follows by independent Poisson \(n_\pm=n(1\pm n^{-1/4})\) count sandwiches and surface monotonicity, exactly as in the local lower-rate paper. Count errors cost superexponentially in \(M\), including for all negative exponential moments since the test is bounded by one; \(n/n_\pm\to1\), \(\log n_\pm/M\to1\), and the negative pressure and rate in (34)–(35) are continuous at the corresponding arguments. This yields the full result in the two sampling models. \(\square\)

**Consequences.** For each vertex \(\lambda_v(0)=0\), while \(\lambda_v(-\theta)\to-\deg(v)<-2\) as \(\theta\to\infty\). There is a unique finite positive crossing \(\theta_v\) of \(-2\): convexity and monotonicity prevent a plateau at \(-2\) followed by a strict decrease. Formula (34) shows the ideal pressure near zero, then a cutoff at each vertex, and finally the exactly flat value \(-v_0\) for \(\theta\ge\max_v\theta_v\). In particular (35) is linear on some nonempty right-neighborhood of \(x=0\), with intercept \(v_0\) and slope \(-\max_v\theta_v\). To see the interval is nonempty, at a vertex crossing last, the one-sided derivative of its uncut negative pressure from the left is strictly negative (by convexity and its strictly lower eventual ideal limit); the supremum in the transform is then attained at the last crossing for all small \(x>0\). The independent ideal field alone instead has endpoint \(e_0\), as seen in the endpoint paper. The piecewise pressure does not give a closed elementary value for an individual ideal pressure or its vertex crossing.

**Two comparison details and prior scope.** The moved annular point cannot be one of the real strip guards: its original radius is at most (e t_0ll a), whereas all guard strips have axial position at least a constant times (a). In the second Mecke step the test remains between zero and one even after fixing all other halves, and density & count estimate (39) requires no independence between that count and the ideal loss. The available primary results closest to the setting are [Reitzner–Schütt–Werner](https://arxiv.org/abs/1911.05917) on mean face and volume asymptotics in simple polytopes, [Reitzner–Sonnleitner](https://arxiv.org/abs/2509.20058) on face fluctuations on smooth boundaries, and [Groeneboom](https://arxiv.org/abs/1111.2504) on the scalar quadrant area of the interior-polygon model. A targeted search did not locate the coupled-angle vertex-shock pressure or variational lower rate.
