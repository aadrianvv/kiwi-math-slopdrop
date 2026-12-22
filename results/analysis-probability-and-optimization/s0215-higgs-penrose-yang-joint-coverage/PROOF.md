# Two-colour isolation hitting times and joint coverage extremes

The compact-sample question in [Higgs–Penrose–Yang, *Covering One Point Process with Another*, 2025, §1](https://link.springer.com/article/10.1007/s11009-025-10165-7) asks whether, for two independent samples of the same size, the limiting probability of covering in both directions is the square of the one-direction probability. It is, on their same-domain smooth and planar polygonal domains. In fact the two centered directed coverage thresholds are asymptotically independent. The authors' one-direction marginal limits and the same-colour Poisson error are prior. For the unit cube in every dimension and the flat unit torus we additionally prove a geometric hitting-time identity: the full bipartite graph becomes connected when its last isolated vertex disappears, with probability tending to one. For the one-colour projection this is true for disappearance of isolated vertices of the retained colour whenever the intensity ratio of the other to the retained colour is strictly below \(2^d\). In those scopes we give explicit connectivity fluctuation laws.

Neither statement concerns the perfect matching threshold. [Penrose 2014, Theorem 1.2 and Remark 1](https://arxiv.org/pdf/1405.2717#page=4) is about the leading connectivity scale of the one-type projection (the original all-dimensional torus question, treated in [the companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/penrose-ab-random-geometric-connectivity-all-dimensions.md)). The order-one fluctuation law below additionally distinguishes the whole bipartite graph. The usual one-colour analogue of the hitting-time step goes back to [Penrose, *On \(k\)-connectivity for a geometric random graph* (1999)](https://people.bath.ac.uk/masmdp/ab/kcon.html); the pair of cross-colour volume costs used here is different. [Penrose's April 2014 slides 10–11](https://www.maths.dur.ac.uk/events/Meetings/RWIMM/slides/4-3-Penrose.pdf#page=10) already emphasize isolated points in the *leading-scale* planar projection proof and compute the mean for each of the two lower obstructions. They do not state a last-isolate hitting-time equality or a fluctuation law. For the directed law alone, the planar cube is also covered by Higgs–Penrose–Yang's Theorem 2.2, and the flat torus follows by their same interior calculation.

## 1. Statements and normalization

On \(D=[0,1]^d\) or \(\mathbb T^d\), \(d\ge2\), take independent uniform samples of sizes \(n,\lfloor\tau n\rfloor\), called \(A,B\), or independent Poisson samples of respective intensities \(n,\tau n\), where \(0<\tau<\infty\) is fixed. Two opposite-colour points are joined at distance at most \(r\). The \(A\)-projection joins two \(A\)-points when they have a common \(B\)-neighbor. Denote the two directed cover radii by \(C_{B\to A},C_{A\to B}\), the whole graph connectivity radius by \(\rho^{\rm bi}_n\), and the \(A\)-projection connectivity radius by \(\rho^A_n\). Then
\[
 \mathbb P\{\rho^{\rm bi}_n=\max(C_{B\to A},C_{A\to B})\}\longrightarrow1 ,
 \qquad
 \mathbb P\{\rho^A_n=C_{B\to A}\}\longrightarrow1\quad(\tau<2^d).           \tag{1}
\]
Indeed, throughout an interval of fixed small relative width around the respective leading scales, the whole graph has just one component with an edge. Degenerate cases of empty clouds have negligible probability.

Write \(v_j\) for the \(j\)-ball volume and set
\[
 (J,B_D,\ell_D)=
 \begin{cases}
 (0,1,0),&D=\mathbb T^d,\\
 (d-2,2^{d-1}/d,-2^{d-2}(d-2)(1-1/d)),&D=[0,1]^d.
 \end{cases}
\]
In the cube let \(w_j=2^{1-j}v_{d-1}/v_d\) for \(j\ge1\). With a supply of rate \(an\) and a demand of rate \(bn\), define
\[
 H_D(a,b)=
 \begin{cases}
 b,&D=\mathbb T^d,\\
 b\,2^J\binom{d}{J}(a v_d)^{-J/d}w_J^{-J}B_D^{-J(1-1/d)},&D=[0,1]^d ,
 \end{cases}
\]
where the factor \(w_0^0\) is read as one. For a directed cover radius \(C\),
\[
 \mathbb P\{a n v_d C^d-B_D\log n-\ell_D\log\log n\le x\}
 \longrightarrow \exp[-H_D(a,b)e^{-x/2^J}].                              \tag{2}
\]
The two normalized directed radii converge jointly to independent variables, each with its own rates \(a,b\) in (2). For \(\rho^{\rm bi}_n\), use \(a=\min(1,\tau)\), \(b=\max(1,\tau)\), with \(H_D(a,b)\) multiplied by two if \(\tau=1\). For \(\rho^A_n\) with \(\tau<2^d\), use \(a=\tau,b=1\). The projection fluctuation statement is not asserted at or above \(2^d\).

## 2. A uniform-radius component exclusion

Let \(r_0=(\alpha_0\log n/(n v_d))^{1/d}\), \(R=r_0(1-\delta)\), with \(\delta>0\) small and fixed. Here \(\alpha_0=B_D/\min(\tau,1)\) for the whole graph and \(\alpha_0=B_D/\tau\) for the projected statement. We prove that, with high probability, there is no nontrivial component disjoint from the main component for **any** \(r\ge R\). For the continuum torus use shortest geodesics for edge segments.

Use the bad-box grid argument of [the companion, §1](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/penrose-ab-random-geometric-connectivity-all-dimensions.md#1-from-arbitrarily-shaped-components-to-bounded-boxes) with \(h\) between \(\varepsilon R/2\) and \(\varepsilon R\), lower Poisson configurations of the two colours of intensities \(n(1-o(1))\), \(n(\tau-o(1))\), and fixed large \(K\). For fixed sizes use the nested coupling with the lower configurations of means \(n-n^{3/4}\), \(\lfloor\tau n\rfloor-n^{3/4}\), contained in the fixed samples with probability \(1-o(1)\). A box assigned \(k<K\) bad cells has diameter \(O_d(kh)\) after merging pairwise at grid distance at most two. The chance a box first reaches \(K\) bad cells is at most \(O(R^{-d} n^{-cK})=o(1)\), by independence over cells and enumeration of \(K\) cells in a box of grid width \(4K\). Outside the separated boxes all cells are good and face-connected via the exterior one-cell shells, hence lie in one bipartite component. An edge whose segment meets an exterior cell has an endpoint within \(r/2\) of that cell, and that endpoint connects to the opposite colour in the good cell since \(r/2+\sqrt d h<r\). Accordingly, any other bipartite component lies inside a single box of diameter \(O_{K,d}(h)\), simultaneously at all \(r\ge R\). In particular all these facts hold on the same grid event; no union over radii is needed.

Suppose such a component contains at least one edge. Let \(S_A,S_B\) be the unions of the grid cells containing its \(A\)- and \(B\)-vertices, respectively, both nonempty. They may overlap. On the cube classify its containing box according to the \(j\) coordinate faces at distance at most \(3R+2h\); for large \(n\) none are opposite. Take the coordinate cone pointing inward in those \(j\) coordinates, unrestricted in the others, and let \(K_R\) be its intersection with the ball of radius \(R-\sqrt d h\). On the torus use \(j=0\) with an injective lift containing both sums below. In the cube both \(S_A+K_R\) and \(S_B+K_R\) lie in \(D\): for near faces all displacements are inward, and in the remaining coordinates there is more than \(R\) of margin. Every point of \(S_A+K_R\) is within \(R\) of an actual \(A\)-vertex in the component, because each cell in \(S_A\) contains a witness and has diameter \(\sqrt d h\). Similarly with \(A,B\) reversed. Consequently the following tests are necessary, regardless of the component's internal edges or its actual radius \(r\ge R\):
\[
 B_{\rm lower}((S_A+K_R)\setminus S_B)=0,\qquad
 A_{\rm lower}((S_B+K_R)\setminus S_A)=0.                                  \tag{3}
\]
For fixed choices these two voids are independent. Set \(H=|K_R|=2^{-j}v_d(R-\sqrt d h)^d\), \(u=(|S_A|/H)^{1/d}\), \(v=(|S_B|/H)^{1/d}\). Brunn–Minkowski gives a rate exponent for (3), divided by \(nH(1-o(1))\), of at least
\[
 \tau[(1+u)^d-v^d]_+ +[(1+v)^d-u^d]_+
 \ \ge\ M(\tau):=\min\{\tau+1,2^d\tau,2^d\}.                               \tag{4}
\]
To see the last inequality, if \(u\ge v+1\) the first term is at least \(\tau 2^d\), and if \(v\ge u+1\) the second is at least \(2^d\). Within \(|u-v|\le1\) neither positive part changes the expression and the derivative in the direction \((1,1)\) is nonnegative, by the two inequalities \(1+u\ge v\) and \(1+v\ge u\). Shift down to an axis. On an axis over its coordinate interval \([0,1]\), the derivative has at most one sign change, from positive to negative (divide the derivative by the \((d-1)\)st power of the positive variable). Thus it is enough to check \((0,0),(1,0),(0,1)\), giving (4).

The number of possible pairs \(S_A,S_B\) per anchor in a box of grid width \(O(K)\) is bounded by a fixed constant. Anchors for codimension \(j\) have only \(O(R^{-(d-j)})\) positions. By (3)–(4) the union bound tends to zero if, at every \(j<d\),
\[
         \alpha_0(1-\delta)^d(1-\sqrt d\,\varepsilon)^d2^{-j}M(\tau)
           > 1-j/d.
\]
At \(j=d\) any positive exponent suffices. For the torus only \(j=0\) is used. On the cube \(\max_j2^j(1-j/d)=B_D\). Now \(M(\tau)>\min(\tau,1)\) for every \(\tau>0\), and \(M(\tau)>\tau\) when \(\tau<2^d\). Choose \(\delta,\varepsilon\) small using the appropriate strict inequality. This proves the claimed all-radius exclusion. At any such radius the whole graph is connected exactly when no raw isolate remains. The projection is connected exactly when every retained vertex has an opposite-colour neighbor, because the unique nontrivial bipartite component projects to one connected component and includes many vertices of both colours. By (2), proved next, the relevant directed coverage radius or maximum belongs to \([r_0(1-\delta),r_0(1+\delta)]\) with probability tending to one. Before the directed cover (or joint cover in the whole graph) connectivity is impossible. These facts give the hitting equalities, including at the first qualifying radius, since the finite graph takes edges at closed distance thresholds.

## 3. Coverage means: boundary strata in the cube

Let \(I\) be the number of demand points with no supply point within radius \(r\), and first use the Poisson model. Its exact mean is \(bn\int_D\exp[-an|D\cap B(x,r)|]\,dx\). In the torus this is \(bn\exp(-s)\) where \(s=an v_d r^d\). On the cube take \(r<1/2\). The portion of the integral with exactly \(j\) coordinate faces within \(r\) is
\[
 bn \,2^j\binom dj (1-2r)^{d-j} r^j\int_{[0,1]^j}\!\exp[-sF_j(\boldsymbol u)]d\boldsymbol u ,
 \quad
 F_j(\boldsymbol u)=v_d^{-1}|\{z\in B(0,1):z_i\ge-u_i,\ i\le j\}|.
\]
For \(j=0\) this uses \(F_0=1\). For \(j\ge1\), \(F_j(\mathbf 0)=2^{-j}\) and every one-sided first partial derivative there equals \(w_j\) by slicing the unit ball at zero while retaining \(j-1\) orthant restrictions. The partials are continuous near zero as cross-sectional integrals of bounded indicators. Therefore \(F_j(\boldsymbol u)=2^{-j}+w_j\sum_i u_i+o(\sum_i u_i)\) and grows at least linearly near zero. Away from the origin it is uniformly strictly larger than \(2^{-j}\), by coordinate monotonicity and strict increase when just one coordinate is increased slightly from zero. The change \(\boldsymbol u\mapsto s\boldsymbol u\), with the resulting exponential domination and a negligible complement, gives
\[
 (1+o(1))\,2^j\binom dj b\, n^{1-j/d}(a v_d)^{-j/d}w_j^{-j}\,
 s^{-j(1-1/d)}e^{-s/2^j}
\]
as the contribution. At \(s=B_D\log n+\ell_D\log\log n+x\), polynomial powers of \(n\) vanish except at \(j=d-2,d-1\); the latter index has log power \(-\frac d2(1-1/d)<0\) and vanishes too. The former gives \(H_D(a,b)e^{-x/2^J}\). This includes \(d=2\), where the interior survives and the boundary term vanishes. The torus expression gives the corresponding mean immediately. Intensities of a colour changed by \(O(n^{3/4})\) uniformly change these means by a factor \(1+o(1)\) because \(r^d=O(\log n/n)\).

## 4. Joint Poisson approximation, including the general smooth/polygonal coverage question

Allow a different radius for each isolation count. At finite normalized coordinates both radii \(r_i\) have \(nr_i^d\asymp\log n\), and the means remain bounded. First use Poisson samples. Partition into disjoint cells of side \(\varepsilon\max r_i\) with fixed \(\varepsilon\) small; restrict cells to the domain. The indicator for a colour in a cell means at least one isolated point of that colour at its own radius. Measurability uses only the point processes in the cell enlarged by the corresponding radius. The indicators have a bounded-degree dependency graph by overlap. All singleton probabilities tend to zero uniformly: by Mecke they are bounded by \(C n r_i^d e^{-c n r_i^d}\), using a uniform lower bound \(c r_i^d\) for domain ball volumes. Thus the product-probability term of the dependency-graph Poisson bound tends to zero.

For two same-colour distinct points at \(x,y\), the joint Palm cost is \(\exp[-an|(B(x,r_i)\cup B(y,r_i))\cap D|]\). On the torus and cube, for \(\|x-y\|\le3r_i\),
\[
 |(B(x,r_i)\cup B(y,r_i))\cap D|
 \ge \min(|B(x,r_i)\cap D|,|B(y,r_i)\cap D|)
     +c r_i^{d-1}\min(\|x-y\|,r_i).                                       \tag{5}
\]
For a direct proof in the cube take directions pointing into every face within \(4r_i\) of either point; no opposite pair occurs. The open cone has a fixed spherical cap (up to coordinate symmetries) spanning \(\mathbb R^d\). Uniformly for the direction of \(x-y\), some fixed-size angular subcap has scalar product with one of its two signs bounded below by \(c_d>0\). Take the center \(x\) or \(y\) from which this sign points away from the other center. The spherical sector in these directions and radial shell \([r_i-c'_d\min(\|x-y\|,r_i),r_i]\) lies in its domain-clipped ball, outside the other ball when \(c'_d\) is small (square the two distances). It supplies the added volume to the other clipped ball, which is at least the minimum on the right. With no face restrictions the same proof is valid on the torus in local coordinates. For same-colour indicators to be dependent, the relevant point distance is less than \(3r_i\) by the choice of mesh (the two radii are comparable). Using \(e^{-\min(a,b)}\le e^{-a}+e^{-b}\), the near-pair Mecke integral is bounded by the mean times
\[
 C n\int_0^{3r_i}\!t^{d-1}e^{-c n r_i^{d-1}\min(t,r_i)}dt
   =O((n r_i^d)^{1-d}),
\]
which tends to zero for \(d\ge2\). This handles also multiple isolated points in the same cell: the expected difference between point count and occupied-cell count is \(o(1)\). In the compact same-domain \(C^{1,1}\) and planar polygonal cases of [Higgs–Penrose–Yang §§2,4](https://arxiv.org/html/2401.03832#S4), use their exact same-colour \(I_2\) estimate in the proof of Lemma 4.1 instead of (5). They give \(I_2=O((\log n)^{1-d})\) whenever the isolated mean is bounded at \(n r_i^d\asymp\log n\); their ball-volume lower bound also applies. No geometric assumption on the domain beyond theirs is needed for this part.

For a mixed-colour pair with Palm points \(x\) of \(A\) and \(y\) of \(B\), simultaneous isolation is impossible if their distance is at most either tested radius. Otherwise the two added Palm points are outside each other's tests, and the empty regions involve distinct Poisson processes. The joint probability is exactly the product of the two individual void probabilities. In the near-cell range \(\|x-y\|\le C\max r_i\) its contribution to the dependency-pair sum is therefore bounded by one total mean times the supremum of the other local mean in a ball of radius \(C\max r_i\), which is \(O(n(\max r_i)^d e^{-c n(\min r_i)^d})=o(1)\). This mixed Palm fact is what turns the two marginal Poisson limits into a joint one.

Specifically, independently retain each cell indicator of the first colour with probability \(1-z_1\) and of the second with probability \(1-z_2\), \(0\le z_i\le1\). The dependency graph is unchanged and both error sums still vanish. The ordinary univariate dependency-graph Poisson approximation applied to the total retained indicators gives its zero probability \(\exp[-(1-z_1)\mathbb E I_1-(1-z_2)\mathbb E I_2]+o(1)\). This is the joint probability generating function of the two original counts up to \(o(1)\); the within-cell discrepancies just bounded are negligible. This proves joint convergence to independent Poisson counts whenever the two means converge, and gives the corresponding zero-probability product whenever they stay bounded. It handles multiple independently chosen scale levels for the two *thresholds*; no marked point-process limit is required.

For fixed sample sizes compare each colour, using its same ordered iid samples, between the first \(m_-=m-\lceil 2n^{3/4}\rceil\) and \(m_+=m+\lceil 2n^{3/4}\rceil\) points. Both the fixed and the Poisson sample fall between these with high probability. A demand point newly present in this sandwich can affect an isolation count only if it avoids the first \(m_-\) of the supply. The expected number of these additions is \(O(n^{-1/4})\) times the bounded isolated mean, since replacing \(e^{-m v}\) by \((1-v)^{m_-}\) changes the upper bound by \(1+o(1)\) uniformly for \(v\le C r_i^d\). An earlier demand point can change status by an added supply point only if it avoids that same first supply sample and meets an extra one; the independent extra-supply block gives a conditional probability at most \(C n^{3/4} r_i^d\), and the expected number of earlier points satisfying the void test is \(O(1)\). This bounds both types of discrepancy, simultaneously in both directed counts by a union bound, without assuming that two-colour connectivity or mutual coverage is monotone in both sample sizes. The mean estimates and probability limits survive.

Combining this with §3 proves (2) and the threshold independence on cube and torus. If \(\tau\ne1\), at the scale of the direction with smaller supply the opposite, more abundant supply has asymptotically no isolates: its expected number is bounded by the weaker-supply void mean times \(C e^{-c n r^d}=o(1)\), using the uniform lower bound on ball volume. If \(\tau=1\), the two Poisson means add. This proves all connectivity laws in §1.

Finally take equal sample sizes on any same-domain \(C^{1,1}\) compact full-dimensional set or planar polygon covered by the HPY theorems. At finite centered coordinates for their one-direction \(k=1\) limit, their integral estimates show bounded isolation means converging to the corresponding Poisson parameter (Theorems 2.2–2.3 and §5). Thus §4 proves independence of the two directed limiting extremes, with exactly those marginals. For any common sequence \(r_n\) with a one-direction limiting probability \(p\in(0,1)\), their continuous strictly increasing centered distribution forces the centered \(r_n\) to stay in a compact interval and converge to its \(p\)-quantile, by monotonicity and subsequences. The joint probability is therefore \(p^2\). For \(p=0,1\) this follows directly by inclusion and the union bound. This is precisely the mutual-coverage clause of the primary source, not its separate question about matching; the geometric connectivity identity of §2 here has only been proved on the cube and torus.