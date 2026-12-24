# The exact logarithmic positive-sojourn constant for Brownian sheets
Research draft for independent mathematical and priority review. This answers Khoshnevisan's 2001 Open Problem 3 (positive sojourn, not the bounded-band Open Problem 4). The factor \(1/4\) below is a ratio to the known-existence planar supremum constant, not a numerical evaluation of either constant.

## 1. Statements and exact source
Let \(d\ge2\) be the number of sheet parameters, and let \(B^H\) be the scalar fractional Brownian sheet with Hurst parameters \(H=(H_1,\ldots,H_d)\in(0,1)^d\), normalized by the product of standard fractional Brownian covariances. Ordinary Brownian sheet means each \(H_i=1/2\). For any fixed \(w_i>0\) put
\[
 A_w=\left(\prod_i w_i\right)\int_{[0,1]^d}\prod_i t_i^{w_i-1}{\bf1}_{\{B^H_t>0\}}\,dt,\qquad
 X_u=e^{\sum_i H_i u_i}B^H_{(e^{-u_i})_i}.
\]
The continuous stationary Gaussian field \(X\) is defined on all \(\mathbb R^d\), taking the sheet on the entire nonnegative orthant. Let \(P_h(U)=\Pr(X_u\le h\text{ for all }u\in U)\). Define its pressure
\[
 \Theta_H=\lim_{L\to\infty}\frac{-\log P_0([0,L]^d)}{L^d}.
\]
The limit is known by Molchan; it is positive and finite. For \(r=\log(1/\epsilon)\),
\[
 -\log\Pr(A_w<\epsilon)\ \sim\ \frac{\Theta_H}{d!\prod_i w_i}\,r^d. \tag{1}
\]
The same result holds for \(\le\epsilon\) and for the reflected endpoint. In terms of Molchan's known-existence constant \(M_H=\lim_{\epsilon\downarrow0}[-\log\Pr(\sup_{[0,1]^d}B^H\le\epsilon)]/r^d\), (1)'s coefficient is \((\prod_i H_i/\prod_i w_i)M_H\). In particular the original planar unweighted positive-sojourn coefficient is exactly **one quarter of \(M_{(1/2,1/2)}\)**.

For the ordinary Brownian sheet there is the further quantitative conclusion
\[
 -\log\Pr(A_w<e^{-r})=\frac{\Theta_H}{d!\prod_i w_i}r^d+O_{d,w}(r^{d-1}(\log(2+r))^2). \tag{2}
\]
The ordinary-sheet pressure has a certified finite-box squeeze: letting \(a_L=-L^{-d}\log P_0([0,L]^d)\), for every \(L,g>0\),
\[
 \frac{a_L}{(1+g/L)^d(1+D_d(g))}\ \le\ \Theta_H\ \le\ a_L,\qquad
 1+D_d(g)=\left(1+\frac{2}{e^{g/2}-1}\right)^d. \tag{3}
\]
Thus a single large box, with \(g=2\log(2+L)\), determines the pressure to relative error \(O_d(\log(2+L)/L)\); finite box values can be bracketed by finite-dimensional Gaussian probabilities as in §5. No efficiency or elementary numerical value is claimed.

**Original and prior.** [Khoshnevisan–Pemantle, Period. Math. Hung. 41 (2000), 187–194, Theorem 1.1 and §2](https://www2.math.upenn.edu/~pemantle/papers/davar-published.pdf#page=1) prove two-sided order \(-\log\Pr(A_{\bf1}<\epsilon)\asymp r^2\) in the planar ordinary sheet, with the Lamperti OU change of variables already present. [Khoshnevisan's June 30, 2001 Swiss Probability Seminar slides, PDF p. 8](https://www.math.utah.edu/~davar/transparencies/SPS.pdf#page=8) expressly ask whether its limiting constant exists, Open Problem 3. [Molchan, J. Stat. Phys. 186 (2022), 21, Theorems 1 and 5, preprint pp. 3–6](https://arxiv.org/pdf/2107.14017#page=3) proves the persistence per volume for regular shapes of stationary positive-covariance Gaussian fields and identifies the fractional-sheet **supremum** constant, extending the Li–Shao line; the occupancy result is distinct. Particularly, the existence and shape dependence of the zero-level pressure are not new here. The added argument transfers exponentially small occupation to the exact normalized simplex persistence, and obtains (2)–(3) for the ordinary sheet. Focused searches located no exact earlier positive-sojourn limiting constant or this quantitative estimate. This result does not give the full distribution of \(A_w\).

## 2. Level control and the occupation-to-persistence comparison
The covariance of \(X\) is \(\mathscr R(u-v)=\prod_i R_{H_i}(u_i-v_i)\), with
\[
 R_H(x)=\tfrac12\left(e^{-H|x|}+e^{H|x|}[\,1-(1-e^{-|x|})^{2H}\,]\right).
\]
It is nonnegative, equals one at zero, and has \(O_H(e^{-c_H|x|})\) decay by the expansion of the bracket for large \(|x|\). Also \(1-R_H(x)=1-\cosh(Hx)+\tfrac12(2\sinh(|x|/2))^{2H}\le C_H|x|^{2H}\) near zero. In particular \(\mathscr R\in L^1\), and the squared canonical metric is at most \(C\|u-v\|_\infty^{2\min H_i}\) for small differences.

We give directly the level control used below. Put \(\Theta_H(h)=\inf_{L>0} -L^{-d}\log P_h([0,L]^d)\); this is also the large-cube limit by the box-covering argument below. For \(h\ge0\), let
\[
 Z=\frac{h}{c_{\mathscr R}}\int_{[-1,L+1]^d}X_y\,dy,\qquad
 c_{\mathscr R}=\int_{[-1,1]^d}\mathscr R(y)\,dy>0.
\]
Then \(\psi(x)=E[ZX_x]\ge h\) on the box, and \(E Z^2\le C h^2(L+2)^d\). Exponential tilting by \(e^{-Z-E Z^2/2}\) shifts the field mean by \(-\psi\) without changing the covariance. Therefore for \(q>1\), Hölder gives
\[
 P_h([0,L]^d)\le P(X\le\psi\text{ on }[0,L]^d)
 \le P_0([0,L]^d)^{1-1/q}e^{(q-1)E Z^2/2}.
\]
Pass to the large-box limit and use \(q=1+1/h\) for \(0<h\le1\). Together with monotonicity this yields
\[
 0\le \Theta_H-\Theta_H(h)\le C_H h. \tag{4}
\]
For completeness, the asymptotic per volume \(\Theta_H(h)\) applies at every fixed level \(h\) to each bounded Jordan shape \(G\). Each finite box probability is positive by shifting a positive-probability bounded-supremum event downward using the same positive profile and equivalence of the tilted law. Slepian's inequality, comparing to independent copies in the different pieces, yields positive association for these simultaneous persistence events. Cover large cubes by fixed size \(L\) cubes to get the matching large-cube limit equal to the infimum. Cover \(sG\) by fixed size \(L\) cubes to bound the limiting upper exponent by \(|G|a_L(h)\) after normalization by \(s^d\). Conversely contain \(sG\) in \(sQ\), with \(Q\) a fixed cube, and cover \(sQ\setminus sG\) by fixed size \(L\) cubes. Association gives \(P_h(sQ)\ge P_h(sG)P_h([0,L]^d)^{N}\), where \(NL^d/s^d\to |Q|-|G|\). Taking \(s\to\infty\) then \(L\to\infty\) yields the matching lower exponent, exactly the shape argument of Molchan Theorem 1 extended to level \(h\). His positivity at zero applies by integrability of \(\mathscr R\).

Under the logarithmic change of variables the occupation is exactly
\[
 A_w=\left(\prod_i w_i\right)\int_{\mathbb R_+^d}e^{-w\cdot u}{\bf1}_{\{X_u>0\}}\,du,\qquad S_s=\{u\ge0:w\cdot u\le s\},\quad |S_s|=s^d/(d!\prod_i w_i).
\]
The deterministic weight outside \(S_s\) is \(e^{-s}\sum_{j=0}^{d-1}s^j/j!\). Thus for \(s_+=r+d\log(2+r)+C_d\) it is strictly below \(e^{-r}\), so
\[
 \Pr(A_w<e^{-r})\ \ge\ P_0(S_{s_+}). \tag{5}
\]
For an upper comparison, if there is \(u\in S_s\) with \(X_u>h>0\) and the modulus on pairs at sup distance \(\ell\) is at most \(h\), then the whole outgoing cube \(u+[0,\ell]^d\) has \(X>0\). Its weight is at least \(\prod_i w_i\,\ell^d e^{-s-\ell\sum_i w_i}\). The cube always stays in the orthant, even at any coordinate face. Thus when this weight exceeds \(e^{-r}\),
\[
 \Pr(A_w\le e^{-r})\ \le\ P_h(S_s)+\Pr(\mathrm{bad\ modulus}), \tag{6}
\]
where the modulus is needed only in a cube of side \(C_w(1+r)\) for \(s\le r\).

Here the modulus failure is bounded by
\[
 C(1+r/\ell)^d\exp(-c h^2/\ell^\beta),\qquad \beta=2\min_i H_i, \quad h\ge C\ell^{\beta/2}.
\tag{7}
\]
Indeed cover by overlapping boxes of side \(3\ell\) centered on the \(\ell\)-mesh, so each pair at distance at most \(\ell\) is in one such box. A local increment from a box corner, centered Gaussian, has variance at most \(C\ell^\beta\) and expected absolute maximum at most \(C\ell^{\beta/2}\) by Gaussian metric entropy (rescale the box to a unit cube and use the canonical metric bound). Borell's inequality and the union bound yield (7), with the factor two for a difference of two increments absorbed into constants.

For fixed \(\delta\in(0,1)\) use \(s=(1-\delta)r,\ \ell=e^{-\delta r/(2d)}\) and fixed \(h>0\). The cube weight exceeds \(e^{-r}\) for large \(r\), and (7) is superexponentially small in \(r^d\), whereas \(P_h(S_s)\ge e^{-C r^d}\) by covering with fixed boxes. Compare (5)–(6) using the volume limits, then send \(h,\delta\) to zero with (4). This proves (1), including the exact strict/weak distinction; symmetry gives the reflected endpoint. For the supremum comparison, Molchan Theorem 5 expresses the large-domain supremum exponent on \([0,T]^d\) via the simplex \(\{u\ge0:H\cdot u\le\sum_i H_i\}\). Common scaling of the sheet has index \(\sum_i H_i\), and hence conversion to small \(\epsilon\) gives \(M_H=\Theta_H/(d!\prod_i H_i)\), with no asserted new evaluation of \(M_H\).

## 3. Quantitative box comparison for the ordinary sheet
From here \(\mathscr R(x)=e^{-\|x\|_1/2}\). For the one-dimensional OU Gaussian Hilbert span use vectors \(k_x\) with \(\langle k_x,k_y\rangle=e^{-|x-y|/2}\). If one interval ends at \(b\) and a second starts at \(c\ge b\), then for their points \(x\le b\le c\le y\),
\[
 \langle k_x,k_y\rangle=e^{-(c-b)/2}\langle k_x,k_b\rangle\langle k_c,k_y\rangle.
\]
By linearity and Cauchy–Schwarz the maximal correlation between their closed linear spans is at most \(e^{-(c-b)/2}\). For overlapping intervals use the trivial bound one. The field span of a product box is the tensor product of its one-dimensional spans, by factorization of the covariance and density of generating simple tensors. The operator between two such tensor subspaces is the tensor product of their projected cross operators, so its norm is bounded by \(e^{-\sum_i g_i/2}\), where \(g_i\) is the distance between the two coordinate intervals.

Now place boxes \([0,L]^d+(L+g)j\) on the lattice \(j\in\mathbb Z^d\). For a finite collection of boxes, first discretize them and internally whiten each Gaussian block on its linear span. The off-diagonal covariance block for labels \(j,j'\) has operator norm at most \(e^{-g\|j-j'\|_1/2}\): the coordinate gap for nonzero index difference \(m\) is \((L+g)|m|-L\ge g|m|\). Thus the normalized joint covariance matrix is at most \((1+D_d(g))I\) by the Schur bound on the boxwise norm vector. The Gaussian Hölder inequality, [Chen–Dafnis–Paouris, Adv. Math. 280 (2015), Theorem 1(i)](https://arxiv.org/pdf/1306.2410#page=2), says that this covariance bound yields
\[
 \Pr(\text{all boxes persist at }h)\le P_h([0,L]^d)^{N/(1+D_d(g))}
\]
for \(N\) boxes, first for the finite discretizations and then by decreasing events on nested dense grids and continuity. This does not assume independence or invertibility after passage to the continuum.

Packing boxes inside a large cube and passing to the pressure gives (3) at every fixed level, with \(a_L(h)=-L^{-d}\log P_h([0,L]^d)\) and \(\Theta_H(h)\) in place of the zero-level values. The upper bound is the infimum formula; the lower has box count \((L+g)^{-d}\) per unit volume. Taking \(g=2\log(2+L)\) in this result gives, uniformly for \(0\le h\le1\) and \(L\ge1\),
\[
 0\le -\log P_h([0,L]^d)-\Theta_H(h)L^d
 \le C_d\Theta_H L^{d-1}\log(2+L). \tag{8}
\]

## 4. Quantitative simplex and sojourn error
Enclose \(S_s\) in the origin-anchored cube of side \(Bs\), with \(B\ge\max_i 1/w_i\). Its one separating hyperplane is \(w\cdot u=s\). Cover each side of the hyperplane by dyadic cubes using the following rule: split only cubes meeting both sides; keep each first whole cube on its side, and include all remaining intersecting cubes when the side lengths are between 1 and 2. This gives a cover of each region, with total excess volume \(O_{d,w}(s^{d-1})\) at the terminal mesh. Indeed at any side length \(L\) there are \(O_{d,w}((s/L)^{d-1})\) cubes meeting the hyperplane: project on the first \(d-1\) coordinate indices and for each choice only a bounded number of last-coordinate indices can meet the hyperplane. Each maximal whole cube was a child of a cube meeting the hyperplane, apart from the trivial top cube, so the same bound holds for the number of included cubes of each scale.

Association and (8) bound the logarithmic event for each covered region above by \(\Theta_H(h)\) times its volume plus \(O_{d,w}(s^{d-1}\log^2(2+s))\): the total of \(L^{d-1}\log(2+L)\) over its cubes is at most \(Cs^{d-1}\sum_{j\le C\log s}\log(2+Bs\,2^{-j})\). For the matching lower bound on \(-\log P_h(S_s)\) apply association to \(S_s\) and the complement cover, and subtract its logarithmic cost from the enclosing cube's cost (which is at least \(\Theta_H(h)(Bs)^d\)). Thus
\[
 -\log P_h(S_s)=\Theta_H(h)|S_s|+O_{d,w}(s^{d-1}\log^2(2+s)),\qquad 0\le h\le1. \tag{9}
\]
For (6) take \(h=1/r,\ \ell=r^{-A}\) with \(A=d+4\), and \(s_-=r-(Ad+2)\log r\). The outgoing cube weight exceeds \(e^{-r}\) for all large \(r\), and (7) has \(\beta=1\), so its error decays exponentially in \(r^{A-2}\) up to a polynomial. Use (4) and (9) in (5) and (6): changing the simplex radius by \(O(\log r)\) costs \(O(r^{d-1}\log r)\) and changing the level by \(1/r\) costs \(O(r^{d-1})\). The additive modulus error is negligible compared with the relevant persistence probability, giving (2) and the identical estimate for the weak inequality.

## 5. Evaluability of the ordinary pressure
For fixed \(L\), the Gaussian law of each finite box mesh is completely specified by \(\mathscr R\). For any threshold shift \(\eta>0\), the grid probability at threshold \(-\eta\) minus the bound (7) for increments up to the mesh and size \(\eta\) is a lower bound for \(P_0\); the grid probability at threshold zero is an upper bound. These bracket arbitrarily closely. Indeed on a fixed box, having conditioned on \(X_0=Z_0\), write \(X_u=\mathscr R(u)Z_0+Y_u\) with \(Y\) independent of the scalar standard Gaussian. Since \(\inf_{[0,L]^d}\mathscr R=e^{-dL/2}>0\), the supremum is a strictly increasing function of \(Z_0\) for every fixed \(Y\), with increments at least \(e^{-dL/2}\) times the scalar increment. Its distribution thus has a bounded density, in particular no atom at zero. Let the mesh go to zero at each fixed \(\eta\) and then let \(\eta\downarrow0\); continuity and (7) prove certified convergence. Each nondegenerate finite Gaussian grid probability can itself be bounded with ordinary Gaussian tail truncation and integration of its smooth density over a finite box. Combining with explicit (3) pins the coefficient to arbitrarily small relative error without a growing-domain limit as an unevaluated numerical prescription.