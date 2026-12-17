# Random hulls on smooth boundaries: joint covariance, the spherical rank drop and its next scale

Let $K\subset\mathbb R^d$, $d\ge2$, have $C^2$ boundary and everywhere positive Gaussian curvature. Sample its **boundary** with a continuous positive density $p$ relative to surface area, normalized to probability. Take either $n$ independent points or a Poisson sample of mean $n$. Write $P$ for their hull,
$$
 m=d-1,\qquad \ell=n^{-1/m},\qquad r=\lfloor d/2\rfloor,\qquad L=\ell^{-(m+2)},\qquad
 X=(L\Delta V_1,\ldots,L\Delta V_d,f_0,\ldots,f_{d-1}),
$$
where $\Delta V_j=V_j(K)-V_j(P)$ uses the Steiner intrinsic volumes. All face counts concern $P$; use zero intrinsic volumes and counts for the empty hull.

**Theorem.** In both models, for a matrix $V$ depending on the model,
$$
 n^{-1}\operatorname{Cov}X\longrightarrow V,\qquad
 (X-\mathbb E X)/\sqrt n\Rightarrow N(0,V).
 \tag{1}
$$
With $b=0$ in the Poisson model, $b=1$ for fixed size, the rank is
$$
 \operatorname{rank}V=d+r-b-\mathbf 1_{\{K\ {\rm is\ a\ ball}\}}.
 \tag{2}
$$
The only null directions beyond affine face relations (including the fixed vertex count when appropriate) consist, in the ball case, of one combination of the first two intrinsic volumes. Normalize the ball to the unit ball by similarity. Set
$$
 U=2\kappa_{d-1}\Delta V_1-\frac{2\kappa_{d-2}}{d}\Delta V_2 ,
 \qquad \kappa_i=|B^i|,\quad \kappa_0=1 .
$$
Then $LU$ has zero limiting variance on the scale (1). **Replace** $L\Delta V_2$ in $X$ by $\ell^{-(m+4)}U$. For this vector (1) holds with rank $d+r-b$, with no remaining intrinsic or mixed degeneracy. In particular $\operatorname{Var}U$ is asymptotic to a positive constant times $n^{-1-8/m}$, not the ordinary intrinsic-volume scale $n^{-1-4/m}$.

The point here is not a new scalar CLT or a better Berry–Esseen rate. [Turchi–Wespi](https://arxiv.org/abs/1706.02944) obtain individual intrinsic-volume variance bounds and CLTs; [Reitzner–Sonnleitner, Theorems 1.1, 1.2 and 1.6](https://arxiv.org/pdf/2509.20058#page=3) establish order and quantitative scalar normal results for face counts in the nontrivial range, discussing why one cannot just ignore random sample-size fluctuations. We determine a limiting **joint** covariance, the rank and the extra cancellation scale. The proof uses the companion **The limiting joint covariance of intrinsic volumes and face counts for random hulls with a boundary-power density** (below, the interior proof), and its cited **Covariance limits and normal fluctuations for block-beta random polytopes** (the block proof). This is not formal substitution of $\beta=-1$: in particular a projected circuit with a singleton Radon class cannot move through the other points on a strictly convex boundary, and the sample count correction is leading order.

## 1. The exceptional statistic and the Poisson limit

First take the unit ball. Write $h_P$ for the support function. For a nonempty hull
$$
 \kappa_{d-1}V_1(P)=\int h_P\,du,\qquad
 2\kappa_{d-2}V_2(P)=\int[(d-1)h_P^2-|\nabla_S h_P|^2]\,du ,
$$
where $du$ is ordinary sphere area. Indeed first take a smooth positively curved support $h_P$ and differentiate $|B+sP|$ by normal speed $h_P$; the normal coordinate Jacobian is $\det(I+s(\nabla_S^2h_P+h_P I))$. The constant and linear terms of this derivative, using integration by parts on the sphere and Steiner's formula, are the displayed identities. Rotational smoothing of the support followed by adding a vanishing ball gives the same formulas for arbitrary nonempty polytopes: the supports converge uniformly, with uniformly bounded gradients converging off the tie directions, while intrinsic volumes are continuous. Almost everywhere $h_P u+\nabla_S h_P$ is a vertex of norm one, so
$$
 U=\int(1-h_P)^2\,du.
 \tag{3}
$$
The negligible empty case will not affect any limit.

Work throughout in the offset coordinates of §1 of the interior proof. Thus instead of the $d$ scaled intrinsic deficits use $L(|K+tB|-|P+tB|)$ at $d$ fixed distinct $t>0$. This is an invertible linear change except on the exponentially rare empty event. In the ball case adjoin $\ell^{-(m+4)}U$ as an extra coordinate for now. Denote the resulting vector by $Y$. The Poisson limiting covariance $V_P$ in these coordinates is the integral (10) of the interior proof, with these changes:

* At $u$ take the tangent-frame Poisson process on $w\in u^\perp$ of intensity $p(z(u))\,dw$ and put **each height** $b=Q(w)=w^TA(u)^{-1}w/2$, where $A=Dz|_{u^\perp}$, $z$ the contact map. In particular $m_*(q)=\min_w(Q(w)-q\cdot w)$. Use (9) there and its following face rule without changes.
* For the extra ball entry at second label $r_0\in u^\perp$, add the score
$$
 \big(m_*(r_0)+|r_0|^2/2\big)^2.
$$
This is the limit of $\ell^{-4}(1-h_P(u'))^2$ at $u'=(u+\ell r_0)/\sqrt{1+\ell^2|r_0|^2}$. The normalization is correct since the integral of each local score has prefactor $\ell^{-m}=n$.

Here are details justifying the transfer. With probability $1-O(e^{-cn})$ the hull is uniformly Hausdorff close to $K$ by finitely many occupied boundary neighborhoods. In the scaled frame $x=z+\ell w-\ell^2 b u$, all points with $b$ in a fixed bounded range lie on the one near-side graph $b=Q_\ell(w)\to Q(w)$ locally uniformly. Throughout the body $b\ge c|x-z|^2/\ell^2$. The cap test $b\le R^2$ at $1\le R\le c_0/\ell$ now has sampling probability comparable to $(\ell R)^m$, by the graph bounds, surface Jacobian and positivity of $p$. All estimates (4)–(8) of the interior proof hold with failure exponent $R^m$: one near point bounds every relevant slope and score, including (3) since $\ell^{-2}(1-h_P(u))=m_u(0)$ in the ball. Patch counts have polynomial moments in $R$. For the limit, the tangential translation from §3 there preserves the parabolic graph and its projected Lebesgue measure.

At each fixed pair of scaled directions, truncate on a large fixed bounded box as there. Projected point intensities converge uniformly on compact sets by $n\ell^m=1$ and the tangent area Jacobian. Couple projected points to agree by minimum intensity; the heights then converge, not necessarily identically. The offset maxima converge by the bounded slope representation and uniform convergence of the finite minima. For the face rule, almost surely every $d$ projected points are affinely independent in $\mathbb R^m$ and no $d+1$ lifted points are coplanar: fixing the first $d$, the last tangential point would belong to a quadric of Lebesgue measure zero. Thus all tuple slopes and supporting tests converge away from null ties. The Cramer sign rule of §3 there converges also, since the same projected independence excludes singular denominators and generic auxiliary directions exclude zero numerators. The angular weight is continuous. These arguments use boxes large enough to include all relevant minimizers on the near-point event; one may couple on a tangential ball and use the quadratic bound for its complement. Letting the truncation radius grow, uniform moments and the exponential covariance bound give the Poisson limit integral by dominated convergence. The dependency-graph argument of §5 there gives the Poisson CLT for any linear combination with positive limiting variance, with the remaining combinations vanishing on this scale. This proves (1) for the augmented offset vector in the Poisson model, without yet identifying rank.

## 2. A leading-order correction for fixed count

Let $N$ be Poisson of mean $n$, independent of the sampled sequence. Every point on the strictly convex boundary is a vertex almost surely. Thus the entry $f_0$ equals $N$ in the Poisson model. We prove that the fixed-count covariance limit in offset coordinates is
$$
 V_B=V_P-vv^T,\qquad v=V_P e_0,
 \tag{4}
$$
where $e_0$ selects the vertex count. This transfers the joint CLT and drops exactly one rank, since $e_0^TV_Pe_0=1$.

For a sample of count $k$, use the vector $Y(k)$ with the same scaling based on $n$, not $k$. We claim that for deterministic vectors $a_n$,
$$
 \|Y(N)-Y(n)-a_n(N-n)\|_2=o(\sqrt n).
 \tag{5}
$$
To prove it truncate the local score integral at $R=(C_1\log n)^{1/m}$ as in (7) of the interior proof, and also set a local score to zero if its enlarged deterministic patch contains more than $C_2\log n$ points. For $n/2\le k\le2n$ this changes $Y(k)$ in $L^2$ by $O(n^{-10})$ uniformly, with large enough fixed constants. Indeed the patch count has mean $O(C_1\log n)$, so the binomial tail with sufficiently large $C_2$ is smaller than any prescribed negative power. Apply the moment bound and integrate with prefactor $n$; the first truncation uses the exponential cap-test tail. Denote the modified vector by $T(k)$. Each score of $T$ is bounded deterministically by $(\log n)^C$ and depends only on points within $C\ell R$ of its contact $z(u)$. Adding or replacing a point changes the total integral by at most $(\log n)^C$, since the affected labels have area $O((\ell R)^m)$. We allow $C$ in logarithmic exponents to change.

For $n/2\le l\le k\le2n$ use the same first $l$ points. By Efron–Stein,
$$
 \operatorname{Var}(T_i(k)-T_i(l))\le C(k-l)(\log n)^C .
$$
Indeed replacing one of the additional $k-l$ points costs at most a logarithmic power in squared difference. For each of the $l$ shared points its replacement has no effect on this difference unless the old or the new position lies within $C'\ell R$ of some additional point. This event has probability $O((k-l)R^m/n)$ by the uniform upper surface-ball estimate. In the same way, the expected one-point increment at any count $j$ in this interval differs from $a_n=\mathbb E[T(n+1)-T(n)]$ by at most $C |j-n|(\log n)^C/n$: couple the same new point to both counts; an interaction needs proximity to one of the $|j-n|$ unmatched points. Summation bounds the deterministic error in mean from the linear approximation by $C(|k-n|^2+|k-n|)(\log n)^C/n$. For $k=N$ the fluctuation estimate and this squared mean error total $O(\sqrt n(\log n)^C)$ in mean square, by the Poisson central moments. The tails outside the interval are exponentially negligible by polynomial bounds. This proves (5).

Taking covariance with $N$ shows $a_n\to v$ by the Poisson limit and independence of $Y(n)$ from $N$. After centering and division by $\sqrt n$, (5) now approximates the fixed-count vector by the Poisson vector minus $v(N-n)/\sqrt n$ in $L^2$. This gives (4) and the Gaussian limit by a linear map, not by dropping the count fluctuation.

## 3. Local tests for a null linear combination

We use Poisson sampling. A combination of the entries of $Y$ of zero limiting variance must give zero limiting difference under the following local tests. We detail their validity, since arbitrary projected changes with independent normal heights would be invalid on the boundary.

Fix a boundary normal $u$ and work on its parabolic graph $b=Q(w)$ in a tangent frame. Finite patterns of projected points in a bounded region can be prescribed in arbitrarily small disjoint neighborhoods of their locations. For actual samples the points have heights $Q_\ell(w)$, uniformly close to the ideal heights there. Retain a common set of guards on the graph whose tangential simplex strictly surrounds the region of all moved points, with the guard heights strictly larger than all the moved heights. Choose the guards sufficiently far away to do this. Require no other points in the buffer $b\le C_0$, with $C_0$ sufficiently large. Common prescribed points other than the guards are allowed.

For the comparison between two local patterns, the scaled change of a parallel volume, with positive sign for a deficit increase, is up to $o(1)$ and arbitrarily small perturbation errors
$$
 \int_{\mathbb R^m}\big[(g_1)_t(x)-(g_0)_t(x)\big]\,dx,\qquad
 (g_j)_t(x)=\inf_y\left(g_j(y)+\frac{|x-y|^2}{2t}\right),
 \tag{6}
$$
where $g_j$ is the lower convex envelope of the corresponding local points on the graph (including the fixed ones), with infinity outside the projected convex hull. This is (12)–(14) of the interior proof. To check explicitly the use of multiple moved points, any separating direction for a parallel difference gives a strict change of the underlying support. A winning point is among the changed points and its plane has the guards on the retained side. Hence the slope is bounded by the fixed tangential margin and depth bounds, as in §4 there. In the scaled frame $z+\ell x+(t-\ell^2 s)u$, this implies $c|x|^2\le s\le C+C|x|$. In that bounded region only bounded slopes can violate membership, by the strictly positive offset, and the quadratic bound confines their contacts to bounded $b$. The bounded-slope formula (12) there therefore converges uniformly to (6), and $L\ell^{m+2}=1$. The argument includes addition or removal of points. Perturbation errors are arbitrarily small by the dual, bounded-slope expression for (6) on a common compact region.

For the extra entry in the unit ball put $m_j(q)=\min_w(Q(w)-q\cdot w)$ on the corresponding finite pattern. Then the limiting difference is
$$
 \int_{\mathbb R^m}
 \left[\big(m_1(q)+|q|^2/2\big)^2-\big(m_0(q)+|q|^2/2\big)^2\right]\,dq .
 \tag{7}
$$
Indeed any normal with a changed support again has bounded slope. At $v=(u+\ell q)/\sqrt{1+\ell^2 |q|^2}$ the scaled gap $\ell^{-2}(1-h_P(v))$ tends uniformly on bounded slopes to $m_j(q)+|q|^2/2$. Apply spherical change of variables to (3). Formula (7) is likewise continuous in these data. All these differences are independent of exterior points for sufficiently large buffer, in the sense that the finite-$n$ tests depend only on the buffer. This also follows directly from the contact and separation bounds just given.

Here and below, a robust nonzero signed difference at one normal forces strictly positive limiting variance. Indeed use a continuous frame on a small open neighborhood of that normal. All strict conditions and the continuous local estimates persist there. Choose $\gtrsim n$ labels in the neighborhood separated by a sufficiently large multiple of $\ell$, with disjoint fixed buffers, possible by the same geometry as §5 of the interior proof. In every buffer require the common points in their small prescribed regions, either of the two patterns for the variable points, and no other points. Each choice has probability bounded below since each fixed nonempty open tangential ball has scaled intensity bounded above and below, and total buffer intensity is bounded. The two alternatives can be disjoint by shrinking their sets; identical locations are treated as common. Expose which buffers satisfy the union of the two choices, the data outside successful buffers, and the common points within them. Conditioned on these data the pattern choices in successful cells are independent with both probabilities bounded below. A uniform signed difference, regardless of other choices, gives conditional variance at least a constant times the number of successes by projection onto the centered binary indicators, as in §5 of the interior proof. Its expectation is $\gtrsim n$, a contradiction for a null combination.

First isolate the face coefficients. For each integer $2\le p'\le r$, put $q'=d+1-p'$. Choose $d+1$ projections on $Q(w)=1$ forming an affine circuit with Radon partition $p',q'$. In coordinates making this ellipsoid a sphere take two centered regular simplices in orthogonal complementary subspaces of dimensions $p'-1,q'-1$. Their barycenter relation is unique and has no zero coefficient. Now the lifted circuit is horizontal, with all heights one. Use the same guards as above, chosen generically so that all subsets of $d$ points are independent and all subsets of $d+1$ except the circuit are independent. This is possible on the graph: an open patch of a strictly convex paraboloid is not in an affine hyperplane. Move one projected circuit point slightly radially in or out, keeping it on the graph. The original hyperplane through the remaining $d$ points is crossed transversally. The two alternatives persist for sufficiently small perturbations and every sufficiently large $n$. More explicitly, the two actual tuples can be joined for this test by a straight segment between the variable **lifted** positions. Endpoints are on the boundary; the segment only serves to compare face lattices and need not be sampled. It stays in the circuit neighborhood and crosses once, with the same Radon signs. No other change is possible by the support and affine independence arguments of §4 of the block proof. That proof gives a face difference up to sign of
$$
 D^{(p')}_{k-1}=\binom{q'}{k-p'}-\binom{p'}{k-q'}
 \quad(1\le k\le d).
 \tag{8}
$$
The continuous differences (6)–(7) can be made arbitrarily small by shrinking the radial motion first. Thus a null combination annihilates all vectors (8). These are independent with an initial triangular unit minor on $k=2,\ldots,r$, and their vertex components are zero. By the affine face relations in the block proof (dimension at most $r$) the remaining face combination is, up to a constant on full-dimensional simplicial polytopes, a multiple of the vertex count. Indeed the full face direction space contains (8) and also a direction changing $f_0$, e.g. stacking on a simplex. For $r=1$ the same conclusion needs no circuits.

This multiple too must vanish. Add one point arbitrarily close but not equal to one of the common interior projected points in a guarded patch. Both are actual boundary points, so this increases $f_0$ by one. The parallel and extra changes are arbitrarily small, by (6)–(7), since in the coincidence limit the two lower envelopes and support minima agree. Ensure full dimension in the patches using a fixed set of affinely spanning guard and local points if necessary. Thus no nonconstant face contribution remains in a null combination.

## 4. Ellipsoidal holes test all the continuous directions

Diagonalize the positive Hessian of $Q$:
$$
 Q(w)=\tfrac12\sum_{i=1}^m g_i w_i^2,\qquad g_i>0 .
$$
These $g_i$ are the principal curvatures at $z(u)$. We may now test a null combination against the following two ideal patterns, with no face coefficients to track. Take all points of the graph, versus the graph with the open ellipsoid
$$
 E=\left\{w:\sum_{i=1}^m w_i^2/c_i^2<1\right\},\qquad c_i>0,
$$
deleted.

Here are details on the finite approximation implicit in this assertion. Surround $\overline E$ strictly by a guard simplex as in §3. Choose increasingly fine finite nets of the exterior and add an interior net in one alternative only. The guard bound on changed slopes in the two minima is uniform in the nets, since only points in $E$ change. In particular (7) has uniformly bounded support. The difference in (6) likewise has uniformly bounded support: a strict difference requires a maximizing slope in the dual formula
$$
 (g_j)_t(x)=\sup_q\{m_j(q)+q\cdot x-t|q|^2/2\}
$$
at which the minima differ. Since this slope is bounded, the larger value is at most $C+C|x|$, whereas $(g_j)_t(x)\ge Q_t(x)\ge c|x|^2$ by convexity of $Q$. On this bounded $x$ region only bounded slopes are needed by comparison with one fixed guard. On any such slope range the minimizers of $Q(w)-q\cdot w$ over the whole space or over the closed exterior lie in a fixed bounded set by coercivity. It therefore suffices to take the nets on a fixed sufficiently large ball. Their minima converge uniformly on the requisite slopes, proving convergence in (6)–(7). These compactness arguments apply equally to the ideal closed convex envelopes, or one may verify the envelope explicitly as below. Every finite test allows arbitrarily small perturbations and the buffer can be enlarged before passing to the sampling limit. Hence if an ideal difference is nonzero, a single fixed finite test already proves nondegeneracy.

Put
$$
 a=\min_i g_i c_i^2,\qquad z_i=\frac a{g_i c_i^2}.
$$
Each $0<z_i\le1$ and some $z_i=1$; conversely all such tuples occur. The lower convex envelope for the deleted graph is
$$
 g_a(w)=Q(w)+\frac a2\left(1-\sum_i w_i^2/c_i^2\right)_+ .
$$
Indeed it is the maximum of two convex quadratics, agrees with $Q$ outside $E$, and is affine in a minimizing coordinate inside $E$. Each interior value is obtained by chord interpolation to the two endpoints along this coordinate. The full graph has lower envelope $g_0=Q$.

Interpolate using $g_s$ for $0\le s\le a$ given by the same formula with $s$ instead of $a$. For the offset $t>0$ the difference (6) equals
$$
 \begin{split}
 J_t(E)
 &=C_E \int_0^a\prod_i(1+t(g_i-s/c_i^2))\,ds\\
 &=C_E a\int_0^1\prod_i(1+t g_i(1-u z_i))\,du,\qquad
 C_E=\frac12\int_E(1-\textstyle\sum_i w_i^2/c_i^2)\,dw>0 .
 \end{split}
 \tag{9}
$$
Indeed the minimizer $w$ in (6) is unique by strict convexity of the penalty and depends continuously on $s$. Differentiation of its value in $s$, by comparison at the two minimizers, gives the positive-part factor divided by two. This is zero outside $E$ and on its boundary. For $w\in E$ the map $w\mapsto x=w+t\nabla g_s(w)$ is injective with the determinant in (9) as Jacobian. The integrand of the derivative is bounded with uniformly bounded support in $x$, so integration yields the claim.

The extra ball difference (7) equals
$$
 \tfrac14\int_E \operatorname{dist}(q,E^c)^4\,dq>0,
 \tag{10}
$$
since $m_j(q)+|q|^2/2$ is half the squared distance to the chosen tangential set. Dilating $E$ by a factor $b_0$ scales (10) by $b_0^{m+4}$ but (9) by $b_0^{m+2}$. Consequently a null combination must have zero coefficient on the extra coordinate also.

## 5. The remaining linear algebra

A linear combination of the $d$ distinct positive offset evaluations is an arbitrary linear functional $\mathcal L$ on polynomials of degree at most $m$. If the combination is null, (9) shows at every normal that
$$
 H(z)=\mathcal L\left[\int_0^1\prod_i (1+t g_i(1-u z_i))\,du\right]
$$
vanishes whenever $0<z_i\le1$ and some $z_i=1$. Being multiaffine it must be $c\prod_i(1-z_i)$, with $c$ allowed to depend on the normal. Comparing coefficients gives for all $I\subseteq[m]$
$$
 \mathcal L\left[t^{|I|}\prod_{i\in I}g_i\prod_{j\notin I}(1+t g_j)\right]
       =(|I|+1)c .
 \tag{11}
$$
If $\mathcal L(t^m)=0$ then $c=0$, and the triangular identities down the sizes $|I|$ give $\mathcal L=0$. Otherwise, using the full set and each set missing one element gives
$$
 \mathcal L(t^{m-1})=-\frac{g_i}{m+1}\,\mathcal L(t^m)
 \qquad\text{for every }i .
$$
Hence every curvature equals the same constant $g>0$ at every normal. Since $Dz(u)=g^{-1}I$ on the tangent spaces, $z(u)-u/g$ is constant on the connected sphere; $K$ is a ball. Even there the space of null functionals has dimension at most one by the injectivity of $\mathcal L\mapsto\mathcal L(t^m)$ on that space.

Conversely, in the unit ball the relation is real: $LU$ equals $\ell^2$ times the extra coordinate, whose divided-by-$n$ variance is bounded. Thus $LU$ supplies exactly the one missing limiting direction and has nonzero coefficient at $L\Delta V_2$. With the extra coordinate retained one can delete $L\Delta V_2$ with no rank loss. By §3 there are no other null directions except affine face relations; their direction space has dimension exactly $r$ by the same circuits and vertex variation. This proves (2) and the extra-scale assertion for Poisson input. Equation (4) proves the fixed-count assertions: subtracting the count direction has rank cost one and adds only the null vector corresponding to $f_0$. $\square$
