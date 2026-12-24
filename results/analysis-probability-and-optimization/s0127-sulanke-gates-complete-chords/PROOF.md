# Complete intersection of random chords: exact variational rate for every planar convex body

Let \(K\) be a planar convex body with perimeter \(L=L(K)\). Sample \(n\) independent lines from the motion-invariant measure \(d\theta\,dp\) on lines hitting \(K\), normalized by \(L\); the line is \(\langle x,u_\theta\rangle=p\) with unit normal \(u_\theta=(\cos\theta,\sin\theta)\), \(\theta\) taken modulo \(\pi\) with reversed offset. Put \(v_\theta=R_{\pi/2}u_\theta\). Let \(P_n(K)\) be the probability that all pairwise intersections lie in \(K\). For a line that meets \(K\), write \(a_K(\theta,p),b_K(\theta,p)\) for the lower and upper coordinates along \(v_\theta\) of its chord.

Call \(p:[0,\pi]\to\mathbb R\) admissible if it is Lipschitz, \(p(\pi)=-p(0)\), its line meets \(K\) at every \(\theta\), and \(a_K(\theta,p(\theta))\le p'(\theta)\le b_K(\theta,p(\theta))\) a.e. Define
\[
 \mathcal A(K)=\sup_{p\ {\rm admissible}}
  \int_0^\pi
   \sqrt{\frac{(p'(\theta)-a_K(\theta,p(\theta)))(b_K(\theta,p(\theta))-p'(\theta))}
                {b_K(\theta,p(\theta))-a_K(\theta,p(\theta))}}\,d\theta ,
\tag{1}
\]
with zero integrand at a degenerate chord. The endpoint functions are Borel (closed graph of the compact chord correspondence gives semicontinuity of the extrema), and the integrand is bounded. One can extend admissible offsets antiperiodically; the integrand is then \(\pi\)-periodic, so the starting angle is irrelevant.

**Theorem.** For every planar convex body,
\[
 \lim_{n\to\infty}
 \left(\frac{\Gamma(2n)}{\Gamma(n)}P_n(K)\right)^{1/n}
 =\frac{4\mathcal A(K)^2}{L(K)}\le\pi .
\tag{2}
\]
Equality holds exactly for disks, with no symmetry or smoothness hypothesis. For \(K=-K\) the variational value is \(\mathcal A(K)=\frac12\int_0^\pi\sqrt{\ell_{\max}(\theta)}\,d\theta\), where \(\ell_{\max}\) is the longest parallel chord, because \(p=0\) simultaneously maximizes chord length and the square root in (1).

This is the complete-intersection event of Sulanke (1965) and [Gates (1984)](https://doi.org/10.2307/3213651), recorded in Schneider–Weil [§8.6, Note 11, p. 376](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=376) and studied for counts at \(n\le4\) by [Martirosyan–Ohanyan](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/on-intersection-probabilities-of-four-lines-inside-a-planar-convex-domain/61EC12A8E8E34A0EB1548EED2D9F24BE). Santaló, [printed p. 66](https://djvu.online/file/Ec7YfF8FKQ2iu), gives Sulanke's upper with maximum curvature and perimeter. Targeted searches did not locate the general limit or variational rate. No claim about earlier disk relative asymptotics is made here; Gates's full text was not accessible in the priority check. The ordered-chain action and grid-entropy method in §1 are the same mechanism as [Deuschel–Zeitouni, *Limiting Curves for IID Records* (1995), (3), (10), (17)–(21)](https://www.wisdom.weizmann.ac.il/~zeitouni/pdf/recordfinalsent.pdf). We include an adaptation uniform over the moving rectangles and continuous weights that can vanish at their corners; the geometry in §§2–3 is the distinct application.

## 1. Ordered-chain integrals

For a closed rectangle \(Q\) and continuous \(q\ge0\), let
\[
 I_m(Q,q)=\int_{\substack{(s_i,t_i)\in Q\\s_1<\cdots<s_m,\ t_1<\cdots<t_m}}
                 \prod_i q(s_i,t_i)\prod_i ds_i\,dt_i .
\]
For nondecreasing Lipschitz paths \(\gamma=(s,t)\) from the lower-left to the upper-right corner let
\[
 V(Q,q)=\sup_\gamma\int_0^1\sqrt{q(\gamma(\lambda))s'(\lambda)t'(\lambda)}\,d\lambda .
\]
Then
\[
 \lim_{m\to\infty}((m!)^2 I_m(Q,q))^{1/m}=V(Q,q)^2.
\tag{3}
\]
The upper estimate is uniform for rectangles of bounded side lengths and one uniform modulus of continuity of \(\sqrt q\).

For the upper estimate, divide \(Q\) into \(k\) rows (intervals of the \(s\)-coordinate) and \(k\) columns (intervals of the \(t\)-coordinate). Any chain visits a weakly increasing chain of at most \(2k-1\) distinct cells. For cell \(j\) let \(m_j\) be its multiplicity and \(q_j\) the supremum of \(q\) on it. Let \(M_i,N_i\) be the total multiplicities in row and column \(i\), and \(X_i,Y_i\) their coordinate lengths. With the cell occupancies fixed, the integral is at most
\[
 \prod_j q_j^{m_j}\prod_i X_i^{M_i}/M_i!\prod_i Y_i^{N_i}/N_i!.
\tag{4}
\]
Indeed the coordinates are ordered throughout each entire row or column in their already fixed chain order, not just within individual cells. The finite number of cell chains and the polynomial number of occupancy vectors at fixed \(k\) cost \(\exp(o_k(m))\). Put \(c_j=m_j/m\), \(C_i=M_i/m\), \(D_i=N_i/m\), omitting zero-count cells. For each cell \(j\) in row \(i\) and column \(i'\) put \(x_j=X_i c_j/C_i,\ y_j=Y_{i'} c_j/D_{i'}\). By Stirling with \(O(k\log(m+1))\) error, the \(1/m\)-logarithm of (4) times \((m!)^2\) is
\[
 \sum_j c_j\log(q_jx_jy_j/c_j^2)+o_k(1)
 \ \le\ 2\log\sum_j\sqrt{q_jx_jy_j}+o_k(1).
\tag{5}
\]
The inequality is Jensen for the logarithm with weights \(c_j\); occupied zero-supremum cells contribute zero to (4).

There is a monotone path whose increments \((x_j,y_j)\) occur within the corresponding cells: partition each row's \(s\)-interval and each column's \(t\)-interval into its assigned lengths, in the order of the chain, and join successive resulting diagonal segments by coordinatewise increasing horizontal and vertical segments. Their action is at least \(\sum_j\sqrt{(\inf_{\text{cell }j}q)x_jy_j}\). The difference from the sum in (5) is at most the uniform modulus of \(\sqrt q\) at the mesh diameter times \(\sum_j\sqrt{x_jy_j}\), which is bounded by the square root of the rectangle area. This proves the upper bound, with the indicated uniformity, by taking \(k\to\infty\) after \(m\to\infty\).

For the lower bound, choose one path near the supremum and partition its parameter into intervals on which its image diameter is small. The corresponding rectangles with opposite corners at the successive path breakpoints are disjoint in both coordinate interiors (ignore zero side lengths). If their side lengths are \(x_j,y_j\), then the action is at most \(\sum_j\sqrt{(\inf_{\text{rectangle }j} q)x_jy_j}+o(1)\) as the mesh in path image tends to zero, by Cauchy–Schwarz on each interval and the modulus of \(\sqrt q\). These rectangles may be shrunk slightly so that their closures are in the interior of \(Q\), without changing a finite positive sum by more than an arbitrarily small error. Restrict the chain to \(m_j\) points in those successive rectangles, with fractions tending to values proportional to \(\sqrt{(\inf q)x_jy_j}\). The ordered integral then is bounded below by \(\prod_j[(\inf q)x_jy_j]^{m_j}/(m_j!)^2\). Stirling gives the square of the same sum in the limit. This proof of the lower bound uses a fixed finite family of strict interior rectangles, so it remains valid for any nearby rectangle containing them.

## 2. The chord representation and the smooth exact rate

Assume first \(K\) has \(C^2\) boundary of positive curvature. Write \(z(s)\) for its counterclockwise arclength parametrization, periodic with period \(L\). For distinct endpoint parameters \(s<t<s+L\), orient the chord from \(z(s)\) to \(z(t)\), and choose \(v_\theta\) pointing along it. Let \(\alpha=\langle z'(s),u_\theta\rangle>0\), \(\beta=-\langle z'(t),u_\theta\rangle>0\), and \(\ell=|z(t)-z(s)|\). If \(a,b\) are the respective axial endpoint coordinates then
\[
 dp=\alpha\,ds+a\,d\theta=-\beta\,dt+b\,d\theta,\qquad
 \ell\,d\theta=\alpha\,ds+\beta\,dt .
\tag{6}
\]
In particular the endpoint density of an invariant line endowed with an independent random orientation is \(q(s,t)/(2L)\) where \(q=\alpha\beta/\ell\). The formula follows from the Jacobian \(|d\theta\wedge dp|\). There is a global one-to-one correspondence between distinct ordered endpoints and oriented secants. The density \(q\) extends continuously by zero to the coincident cases: near a coincident endpoint each tangent dot product in it is \(O(\ell)\) by the \(C^2\) curve and chord expansion. Thus the weights in (3) have a common modulus of continuity on all rectangles used below.

Anchor the first oriented chord at \((s,t)\). For each other chord to meet it, one endpoint must be in the open arc \((s,t)\), the other in \((t,s+L)\). Choosing this arc order removes the orientation factor \(1/2\) from each remaining chord. The remaining chords all cross one another precisely when the orders of their endpoints in the two arcs agree. Coincidences or intersections on the boundary are null. Sorting the other \(n-1\) endpoint pairs costs a factor \((n-1)!\), so the exact integral is
\[
 P_n(K)=\frac{(n-1)!}{2L^n}
   \int_0^L ds\int_s^{s+L}dt\; q(s,t)\,
           I_{n-1}([s,t]\times[t,s+L],q).
\tag{7}
\]
Let \(V_*=\sup_{0\le s<L,\ s<t<s+L} V([s,t]\times[t,s+L],q)\). The uniform upper in (3) applies to (7). For a lower bound choose a strict anchor \((s,t)\) with a path near \(V_*\). Its finitely many strict interior rectangles from the lower proof of (3) apply unchanged to all anchors in a neighborhood, where \(q(s,t)>0\) is bounded below; the \(s\)-integration is interpreted periodically if the neighborhood crosses its endpoint. Thus the integral has the same root coefficient \(V_*^2\) after multiplication by \(((n-1)!)^2\). Since \((\Gamma(2n)/\Gamma(n)^2)^{1/n}\to4\), (7) gives the right side of (2) with \(V_*\) in place of \(\mathcal A(K)\).

For equality of these two variational values, let the endpoints follow a nondecreasing arc path in an anchor's rectangle. Its oriented chord angle \(\theta\) is nondecreasing by (6) and traverses an interval of length \(\pi\) because the initial and final chord endpoints swap. More explicitly any intermediate nondegenerate chord with endpoints in the strict arcs intersects the initial chord and its orientation lies in the corresponding half-circle; boundary-arc cases follow by continuity. The angle and offset are Lipschitz along the path, including at the possible two coincident-endpoint corners: the normalized chord vector there extends smoothly enough by writing \( (z(t)-z(s))/(t-s)=\int_0^1 z'(s+v(t-s))dv\) locally, or using \(t-L\) near \(t=s+L\). At a coincidence sustained on a parameter set, both endpoints and the angle are constant there, with zero derivatives a.e. Equation (6) gives \(a\,\dot\theta\le\dot p\le b\,\dot\theta\), hence the offset factors through the angle as a Lipschitz function with admissible derivative (the derivative bound by \(\sup_{x\in K}|x|\) gives Lipschitz factorization even on flat angle pieces). The two final signed offsets are opposite. At times of positive angle derivative, (6) gives
\[
 \sqrt{q\,\dot s\,\dot t}
 =\dot\theta \sqrt{\frac{(p'(\theta)-a)(b-p'(\theta))}{b-a}} .
\tag{8}
\]
Zero angle derivative contributes zero action. The monotone change of variable therefore gives \(V_*\le\mathcal A(K)\).

Conversely translate an interior point to 0 and let \(p\) be admissible in (1). Translation changes \(p\) by the normal component of the translation and all \(a,b,p'\) by its axial component, and does not affect (1). For \(0<\lambda<1\), the line at offset \(\lambda p\) meets the smaller body \(\lambda K\) and passes through the interior of \(K\) uniformly away from supporting lines. The interval for this chord in \(K\) contains the interval of \(\lambda K\), so \(\lambda p\) is admissible for \(K\) and its action there is at least \(\sqrt\lambda\) times the action of \(p\) in \(K\): the function \((v-a)(b-v)/(b-a)\) increases when \([a,b]\) is enlarged with \(v\) fixed. This follows directly by writing it as \(xy/(x+y)\) for \(x=v-a,\ y=b-v\). For \(\lambda p\), the two endpoint arclengths are Lipschitz by the implicit function theorem away from tangencies, and (6) makes their derivatives nonnegative. After \(\pi\) the endpoints swap, and their outward normal lifts show that they have traversed exactly complementary arcs (the initial lifted normals lie in \((-\pi,0),(0,\pi)\), the final ones in \((0,\pi),(\pi,2\pi)\), after the same choice of initial normal angle). This is a path in the corresponding anchor rectangle, and (8) gives its action. Letting \(\lambda\uparrow1\) proves \(V_*\ge\mathcal A(K)\).

## 3. General bodies and strict uniqueness

The formula extends exactly to arbitrary planar convex bodies. The function \(\mathcal A\) is monotone under inclusion because the allowable endpoint interval widens for each line and the expression in (1) increases as just shown. It is homogeneous of degree \(1/2\) under dilations. The unnormalized event volume \(T_n(K)=L(K)^nP_n(K)\) is also inclusion-monotone and is homogeneous of degree \(n\). After translating an interior point to 0, take \(C^\infty_+\) Hausdorff approximants \(K_j\) (convolve the support function on the circle and add a small positive constant), for which \((1-\epsilon_j)K\subset K_j\subset(1+\epsilon_j)K\), \(\epsilon_j\to0\), by the positive inradius. Squeeze \((\Gamma(2n)T_n(K)/\Gamma(n))^{1/n}\) against its limits for the \(K_j\); the same squeeze for \(\mathcal A(K_j)^2\) gives the limit \(4\mathcal A(K)^2\) exactly.

By the arithmetic–geometric mean bound on the two factors in (1), \(\mathcal A(K)\le\frac12\int_0^\pi\sqrt{\ell_{\max}(\theta)}d\theta\). Since \(\ell_{\max}(\theta)\le\operatorname{width}_K(v_\theta)\), Cauchy–Schwarz and the perimeter formula give \(\mathcal A(K)\le\sqrt{\pi L}/2\). In the equality case, \(\ell_{\max}\) is a constant \(w>0\) and equals the width in every direction (equality of the integrals of the continuous functions). Thus \(K\) has constant width \(w\).

Let \(H\) be its support function of normal angle \(\varphi\). Constant width implies \(H(\varphi)+H(\varphi+\pi)=w\). The nonnegative curvature measure \(H+H''\) and its translate by \(\pi\) sum to \(w\,d\varphi\), so each has bounded density, and \(H\in C^{1,1}\). In particular every support point is unique, and is \(H(\varphi)u_\varphi+H'(\varphi)v_\varphi\). The supporting points with normals \(v_\theta\) and \(-v_\theta\) have difference \(wv_\theta\), by differentiating the width identity. They thus give the unique chord of length \(w\) in that direction. Writing \(\varphi=\theta+\pi/2\), this chord has offset \(p_*(\theta)=-H'(\varphi)\) and midpoint axial coordinate \(m_*(\theta)=H(\varphi)-w/2\).

Take admissible \(p_j\) whose actions increase to \(\pi\sqrt w/2\). From \(\sqrt{\ell_j}/2\) being the pointwise upper bound on the integrand, \(\ell_j=b_j-a_j\to w\) in \(L^1\). Moreover with \(m_j=(a_j+b_j)/2\), the difference between this upper bound and the integrand is at least \(|p_j'-m_j|^2/w^{3/2}\): use \(1-\sqrt{1-z}\ge z/2\) with \(z=4(p_j'-m_j)^2/\ell_j^2\) at positive \(\ell_j\); at zero length the derivative constraint makes the squared difference zero. Thus \(p_j'-m_j\to0\) in \(L^2\). The offsets and their derivatives are uniformly bounded by the size of \(K\), so pass to a uniformly convergent subsequence with \(\ell_j\to w\) a.e. At such an angle every subsequential limit of the two endpoints gives the unique chord of length \(w\). Hence \(p_j\to p_*\) and \(m_j\to m_*\) a.e., with \(m_j\to m_*\) also in \(L^2\). The uniform limit of \(p_j\) is \(p_*\), and passing to weak derivatives yields \(p_*'=m_*\). Equivalently \(H''+H=w/2\), whose \(2\pi\)-periodic solutions are \(w/2+A\cos\varphi+B\sin\varphi\), exactly translates of a disk support function. Disks indeed attain equality by the central path. This establishes the uniqueness part of (2).
