# Exact weighted-facet asymptotics for block-beta random polytopes

Besau–Gusakova–Thäle [Open Problem 5.5, §5 p.35](https://arxiv.org/pdf/2411.19163#page=35), posed in 2024, asks for the asymptotic order of the expected \(T_{a,b}\)-functional for real \(a,b\). We give an exact equivalent in the entire finite-expectation range of their original block parameters, and characterize the infinite-expectation range. This is separate from the prior unweighted facet mean (including their Theorem 1.1 at \(\beta_i\ge0\), and the earlier block-beta mean note for its equivalent and negative parameters) and the covariance problem. The cap-label device below is the one used in the block-beta variance note. The extra ingredients are the affine transformation of a facet's area, uniform negative simplex-area moments, and weighted ordered-scale variables. The one-ball nonnegative-weight \(T\)-functional was previously studied by [Affentranger (1991)](https://seminario-matematico.polito.it/rendiconti/cartaceo/49-3/359.pdf), who gave asymptotics, and [Kabluchko–Temesvari–Thäle](https://arxiv.org/abs/1707.02253), who gave exact integrals; the multi-block power and logarithmic rule is the point here. We do not claim a missing-volume *deficit* equivalent by subtracting the leading constant at \(a=b=1\).

Let \(K=\prod_{i=1}^m B^{d_i}\) in dimension \(d=\sum d_i\ge2\), with independent block densities proportional to \((1-|x_i|^2)^{\beta_i}\) on their balls. Let \(P_n\) be the hull of \(n\ge d+1\) i.i.d. samples, or of a Poisson sample with mean \(n\) (functional defined as zero when the hull is not full dimensional). For a facet \(F\), let \(h_F\) be the distance of its affine hyperplane from the origin, and \(A_F\) its \((d-1)\)-volume. Then \(T_{a,b}=\sum_F h_F^a A_F^b\). Put
\[
 s_i=(d_i+1)/2+\beta_i,\quad p_i=(d_i-1)/2,\quad \nu_i=(d_i+1)/2.
\]
For each nonempty subset \(I\) of the blocks define
\[
 B_b(I)=\frac{b+\sum_{i\in I}(p_i-b\nu_i)}{\sum_{i\in I}s_i},\qquad
 \xi=\max_{I\ne\varnothing}B_b(I).
\]
Let \(H\) be the maximum number of members of a strictly increasing chain of nonempty subsets on all of which \(B_b=\xi\).

**Theorem.** For the original parameters \(\beta_i\ge0\), the expectation is infinite if \(a\le-1\) or \(b\le-2\). For all other real \((a,b)\),
\[
 \mathbb E T_{a,b}(P_n)\ \sim\ C\, n^\xi(\log n)^{H-1},
 \qquad 0<C<\infty,                                      \tag{1}
\]
with a common constant in the two sampling models. The same equivalent holds for arbitrary \(\beta_i>-1\) when \(a\ge0\) and \(b>-2\min(1,\min_i(1+\beta_i))\). No claim of optimality is made for that negative-\(\beta_i\) integrability range.

For \(b>0\) a nonsingleton \(I\) has \(B_b(I)\) equal to the \(s_i\)-weighted average of \(B_b(\{i\})\), minus \(b(|I|-1)/\sum_I s_i\). Thus \(H=1\), and \(\xi=\max_i (1-b)(d_i-1)/(d_i+1+2\beta_i)\). The largest adjusted dimension dominates for \(0<b<1\), the smallest for \(b>1\), and even ties produce no log. At \(b=0\) the usual number of tied maximal blocks gives the log. At negative \(b\), the subset criterion permits proper nontrivial maximizing groups. For example, on a uniform cube \(\xi=(-b)(d-1)/d>0,\ H=1\) for \(-2<b<0\), whereas the unweighted count grows as \((\log n)^{d-1}\).

## 1. Integrability and the low-offset contribution

For \(a\le-1\), consider the affine Blaschke–Petkantschin integral for \(d\) sample points spanning an oriented hyperplane of signed offset \(h\) near zero and of normal in a small open sector. In every such plane choose \(d\) points in well-separated small open neighborhoods of a nondegenerate \((d-1)\)-simplex lying in a compact interior ball of \(K\). The conditional integration volumes, densities and the simplex area (and the extra BP factor \(A\)) are bounded below. All remaining points can be restricted to a fixed interior ball strictly on the inside of these planes. The resulting integral contains \(\int_0^\delta h^a\,dh\), infinite for every such \(a\), regardless of \(b\).

For \(b\le-2\), fix \(d-1\) points in small interior neighborhoods of affinely independent points in a \((d-2)\)-plane \(L\) in a hyperplane of positive offset. For each such tuple, the last point ranges over a small cylindrical wedge about a compact interior patch of the actual affine span of the \(d-1\) points. Take its normal two-dimensional displacement of radius \(r\) in a fixed-width angular interval, choosing the angle interval so the resulting hyperplane remains close to the given positive-offset plane. The \((d-1)\)-simplex area is a factor bounded above and below times \(r\), the offset stays bounded away from zero, and all other sample points can again stay in one fixed inside ball. Densities are bounded below here. The \(\int_0^\delta r^{b+1}dr\) contribution diverges, also for every \(a\). These arguments in fact apply to all \(\beta_i>-1\); for Poisson one may condition on exactly \(d+1\) points.

In the proposed finite ranges we may count oriented \(d\)-tuples with no other sample point in their open cap, with weight \(h^a A^b\). Almost surely this counts exactly the facets for a full-dimensional hull; in the Poisson formula the extra term on exactly \(d\) samples can be subtracted by requiring the presence of some remaining point. 
For \(\beta_i\ge0\), all the block densities are bounded with compact support. Affine BP shows that the tuple integral for \(h\le 1/2\) is finite if \(a>-1,b>-2\): in each plane, the \((d-1)\)-simplex volume occurs with power \(b+1\), and the negative moment with any exponent greater than \(-1\) is uniformly integrable for tuples in a fixed bounded set. For the latter assertion, factor the volume by successive distances to affine spans of the previous points. For a fixed affine subspace of codimension at least one in that plane, the volume of its \(\delta\)-neighborhood in a bounded ball is \(O(\delta)\) or smaller. Integrating the last point first and iterating gives the assertion. The offset integral is \(\int_{-1/2}^{1/2}|h|^a dh\). Every such cap has fixed positive sampling probability: \(K\) contains the Euclidean unit ball and a compact interior spherical segment on that side carries uniformly positive mass. Consequently the expected contribution is \(O(n^d e^{-c n})\), as is the contribution of the Poisson \(d\)-point event. For \(\beta_i<0\) in our claimed extension, \(a\ge0\), so low-offset removal is unnecessary; the finite global tuple moment used for the \(d\)-point event follows from the uniform moment argument in §2 with the unscaled product balls.

## 2. Cap labels and the normalized facet moment

Write an outward cap using its distance from support to normalize:
\[
  \sum_i a_i(1-v_i\cdot x_i)\le1,\qquad
 a_i>0,\ \ v_i\in\mathbb S^{d_i-1}.
\]
Normals with a zero block can be ignored (the affine BP formula gives a null set). Labels \((t,u)\) have \(t_i\ge0,\ u_i\in\mathbb S^{d_i-1}\), and \(R_i=e^{t_i/s_i}\). A cap belongs to a label precisely when
\[
 s_i\log\max(1,a_i)\le t_i\le s_i\log\max(1,a_i)+1,\qquad
 \sqrt{R_i}\,|v_i-u_i|\le\eta\quad (1\le i\le m),           \tag{2}
\]
with \(\eta=1/(10\sqrt m)\). Write \(H_i(t_i)\) for uniform spherical probability of that chordal ball. Under \(\prod_i dt_i\,d\sigma_i(u_i)/H_i(t_i)\), each cap has total label mass exactly one. Also
\[
 H_i(t_i)\asymp e^{-p_i t_i/s_i},\qquad
 H_i(t_i)e^{p_i t_i/s_i}\longrightarrow c_i^*>0
 \quad(t_i\to\infty),                                    \tag{3}
\]
by projection onto a tangent plane, including the two equally weighted atoms when \(d_i=1\).

All caps of a label are contained in the product patch \(1-u_i\cdot x_i\le C/R_i\), and all contain the open product patch \(1-u_i\cdot x_i<c/R_i\), for fixed \(C,c>0\). To see this, the square root of the deficit \(1-u\cdot x\) varies by at most \(|u-v|/\sqrt{2}\) in the unit normal (lift \(x\) to the unit sphere one dimension higher). The upper bound \(a_i\le R_i\) gives the inner containment with \(c\) small. If \(t_i>1\), then \(a_i\ge e^{-1/s_i}R_i\), giving the outer bound blockwise; if \(t_i\le1\), the full block is included by increasing \(C\). Each patch has sampling mass comparable to \(\prod_i R_i^{-s_i}\), by the one-block beta-marginal integral. By block rotational symmetry the expectation at a label is independent of \(u\); hence fix every \(u_i\) as the first coordinate vector.

Use the affine chart \(x_i=u_i+R_i^{-1}Y_i^{\rm rad}u_i+R_i^{-1/2}Y_i^\perp\). Write \(D_R\) for its linear part, \(R_*=\max_i R_i\), and \(F'\) for the simplex in the \(Y\)-variables. If \(\omega\) is its outward unit normal, write \(N=D_R^{-T}\omega\). Its exact area is
\[
 A_F=\left(\prod_iR_i^{-\nu_i}\right)|N|\,|F'|.           \tag{4}
\]
For a labeled tuple, \(|N|/R_*\) is bounded above and below by positive constants. The upper bound is immediate. If \(R_*\) stays bounded, the least singular value of \(D_R^{-T}\) is at least one. Otherwise, write \(N/\Delta=(a_i v_i)_i\), where \(\Delta\) is the supporting gap for normal \(N\). Conditions (2) give \(|D_R^T(a_i v_i)_i|\asymp1\): each radial component has magnitude \(\le1\), each tangential component \(\le\eta\), and a block with largest \(R_i\) has radial component bounded below since \(a_i/R_i\ge e^{-1/s_i}\) and \(v_i\cdot u_i>1/2\). Since \(D_R^TN=\omega\), \(\Delta\asymp1\), and \(|N|\gtrsim R_*\).

In the fixed bounded chart box set \(\tau_i=-Y_i^{\rm rad}\) and \(z_i=Y_i^\perp\). The chart sampling density, divided by \(\prod_i R_i^{-s_i}\), is the product of the original normalization factors times
\[
 \prod_i \mathbf 1_{\{Q_i>0\}}Q_i^{\beta_i},
 \quad Q_i=2\tau_i-|z_i|^2-\tau_i^2/R_i.                   \tag{5}
\]
These densities are uniformly bounded in \(L^q\) for every finite \(q\ge1\) with \(q\beta_i>-1\) for all \(i\), and in \(L^\infty\) if all \(\beta_i\ge0\). Indeed on \(0<Q_i<1/2\) the gradient is uniformly bounded away from zero: if \(|2-2\tau_i/R_i|\) is small, then \(2\tau_i-\tau_i^2/R_i\) is comparable to \(R_i\ge1\), so \(|z_i|\) is bounded below. Splitting into coordinate derivatives with absolute value bounded below, each quadratic on a coordinate line has at most two monotonicity intervals; this bounds the volume of \(0<Q_i<\delta\) by \(C\delta\). It also proves \(L^1\) convergence of (5) whenever all \(R_i\) converge in \([1,\infty]\), using \(1/\infty=0\), by uniform integrability on this fixed box.

For a fixed affine subspace of codimension at least two in the \(Y\)-space, the chart mass within \(\delta\) is \(O(\delta^{2(1-1/q)})\), by Hölder and the tube-volume bound, with exponent 2 when densities are bounded. Factoring \(|F'|\) by successive distances (codimension stays at least two, even at the last of the \(d\) points), integrating the last point first, gives uniform negative moments of order \(c'<2(1-1/q)\), or \(c'<2\) for bounded densities. This proves the needed uniform moment of \(|F'|^b\), and uniform integrability at zero using any slightly smaller admissible exponent than \(b\). Taking \(q\) sufficiently large gives the stated extension to \(\beta_i>-1\).

Let \(X_{n,t}\) be the oriented facet score for label \(t\), restricting to \(h_F>1/2\) for \(\beta_i\ge0\) as in §1. Define
\[
 Z_{n,t}=\frac{\mathbb E X_{n,t}}
 { R_*^{\,b}\prod_i R_i^{-b\nu_i}},\qquad
 y=n\prod_i R_i^{-s_i}=ne^{-\sum_i t_i}.
\]
Expose the \(d\) facet points by Mecke or the binomial factorial formula. The product chart density costs \((y/n)^d\), offset factors are bounded on the retained range, (4) and the moment bound apply, and avoiding the uniform inner patch costs at most \(e^{-c' y}\) for all sufficiently large \(n\). Thus
\[
 0\le Z_{n,t}\le C y^d e^{-c' y}.                          \tag{6}
\]
One may first use the oriented-tuple score without the full-dimension condition and then subtract the exponentially small term noted in §1.

## 3. Existence and positivity of the local limit

Fix \(y>0\), and suppose \(R_*\to\infty\), all \(R_i\) converge in \([1,\infty]\), and all ratios \(R_i/R_*\) converge. For finite limiting \(R_i\) exclude \(s_i\log R_i=1\); the only occurrences in the subsequent integration have parameter measure zero. Then \(Z_{n,t}\) converges to the same limit in the two models.

Here is a direct check of all limiting indicator tests in the tuple integral. For an oriented affine span \(\omega\cdot Y=w\), write \(x_i=\omega_i^{\rm rad}\) and \(q_i=\omega_i^\perp\) temporarily, and put \(L_i=(x_i^2+|q_i|^2/R_i)^{1/2}\). The original supporting gap is exactly \(\Delta=\sum_i R_i(L_i-x_i)-w\), and \(a_i/R_i=L_i/\Delta\). If a divergent block has \(x_i<0\), the angle test fails eventually. Ignore the null case \(x_i=0\) in a divergent block. Otherwise \(R_i(L_i-x_i)\) for that block tends to \(|q_i|^2/(2x_i)\). For tuples in the limiting chart density the resulting sum minus \(w\) is positive, since every selected point is interior to the finite-block balls or the infinite-block paraboloid epigraphs and a nonzero normal cannot support an interior point. For a divergent block,
\[
 \sqrt{R_i}|v_i-u_i|\longrightarrow |q_i|/x_i.
\]
For a finite block all the formulas are continuous. In (2), the lower size bound is automatic when \(t_i\le1\); when \(t_i>1\) the bounds on \(a_i/R_i\) are the fixed interval \([e^{-1/s_i},1]\). The boundary equalities have measure zero in the affine span: size endpoints are single offset values at a given normal, and angular thresholds are genuine spherical level sets (in dimension one the angle test is simply a sign). The span has an absolutely continuous law in normal and offset by affine BP. Also
\[
 |N|/R_*\to \Big(\sum_i c_i^2 x_i^2\Big)^{1/2},\qquad
 h_F\to \frac{\sum_i c_i x_i}{(\sum_i c_i^2 x_i^2)^{1/2}}\ge1,
 \quad c_i=\lim R_i/R_*,
\]
on retained labels, since nonzero \(c_i\) have positive \(x_i\). The plane in \(Y\)-coordinates stays the same for a fixed tuple. The mass of its cap within the chart, after division by \(\prod R_i^{-s_i}\), tends to the corresponding half-box integral for (5). For an assigned label this accounts for its entire cap mass. The vacancy probability tends to \(\exp(-y\cdot\text{limiting half-box mass})\), in both models. Thus the convergence of the tuple integral follows by \(L^1\) convergence of the chart densities, truncating \(|F'|\) away from zero for \(b<0\) and using the uniform inverse moment to release the truncation.

The limit is strictly positive in every such generic configuration of label parameters: choose the limiting plane with positive radial normal proportional to the block coefficients \(e^{-1/(2s_i)}\), all tangential normal components zero, and with \(\sum_i e^{-1/(2s_i)}(-Y_i^{\rm rad})=1\) as equation. Its cap parameters satisfy (2) with strict size and angle inequalities. Its plane crosses the interior chart domain: take every radial deficit but one small and positive, and use any divergent block for the remaining deficit. Within a relative open set in that plane choose \(d\) affinely independent points. The outer patch constant can be chosen strictly larger than needed for such configurations; equivalently the strict label inequalities and the outer containment above ensure the tuple is in the box. A small full-dimensional open neighborhood of these tuples remains admissible and has positive limiting density, positive area, and positive vacancy factor. This proves strict positivity without asserting any rotating-frame sample limit.

## 4. Ordered scales and the power–log equivalent

Integrate the normalized score under the labels, using (3). For a permutation \(\pi\) restrict to \(R_{\pi(1)}\ge\cdots\ge R_{\pi(m)}\), and abbreviate \(I_r=\{\pi(1),\ldots,\pi(r)\}\), \(S_r=\sum_{i\in I_r}s_i\). Take variables
\[
 w_r=S_r\log(R_{\pi(r)}/R_{\pi(r+1)})\ge0\qquad
 (R_{\pi(m+1)}=1).
\]
Their sum is \(\sum_i t_i\); the Jacobian for \(dt\) is \(\prod_i s_i/\prod_r S_r\). The entire exponential factor after extracting the bounded spherical coefficients \(e^{-p_i t_i/s_i}/H_i(t_i)\) equals
\[
 R_*^b\prod_i R_i^{p_i-b\nu_i}=\exp\{\sum_r B_b(I_r)w_r\}.
\]
Let \(\xi_\pi=\max_rB_b(I_r)\) and let \(H_\pi\) be its number of attaining indices. Integrate the attaining \(w\)'s using their sum \(W\) and uniform simplex proportions, so their measure is \(W^{H_\pi-1}dW/(H_\pi-1)!\) times that probability. Then set \(W=\log n-\sum_{\rm nonattaining} w_r-\log y\).

After division by \(n^{\xi_\pi}(\log n)^{H_\pi-1}\), the integrable upper bound from (6) is a constant times
\[
 y^{d-1-\xi_\pi}e^{-c'y}(1+|\log y|)^{H_\pi-1}
 \exp\{-\sum_{\rm nonattaining}(\xi_\pi-B_b(I_r))w_r\}.    \tag{7}
\]
For clarity, \(\xi_\pi<d\) always in the proved range. If \(b\ge0\) it is \(<1\). If \(b<0\), write \(c'':=-b\), \(P=\sum_{i\in I}(d_i-1)\), \(J=|I|\), \(B=\sum_{i\in I}(1+\beta_i)\), and \(b_0=\min(1,\min_i(1+\beta_i))\). Then \(B_b(I)=[(1+c'')P+2c''(J-1)]/(P+2B)\le\max(1+c'',c''/b_0)<3\). In \(d=2\) the singleton of dimension two gives \((1+c'')/(1+2B)<1\), a singleton of dimension one gives zero, and the two-block case gives \(c''/B<1\). Hence (7) is integrable.

At interior simplex proportions, every attaining \(w_r\) tends to infinity, and the other gaps stay finite. Thus every \(R_i\) and every \(R_i/R_*\) has a limit, with \(R_*\to\infty\); finite limiting \(t_i=1\) is a null hyperplane in the remaining gap variables (or \(t_i=0\) if there is no such variable). The label coefficients in (3) converge to positive numbers. Apply §3 and dominated convergence with (7). This gives a finite strictly positive constant in each permutation sector with its own normalization, as an explicit integral of the limiting normalized score times the label coefficients, the Jacobian, and \(\exp(-\sum(\xi_\pi-B_b(I_r))w_r)y^{-1-\xi_\pi}/(H_\pi-1)!\). Positivity is preserved by the common limiting vacancy law. Taking the largest power and then the largest log exponent gives (1): every chain is contained in the prefix chain of some permutation. The formula is common to the Poisson and binomial models, and includes the case of negative powers with a vanishing equivalent.