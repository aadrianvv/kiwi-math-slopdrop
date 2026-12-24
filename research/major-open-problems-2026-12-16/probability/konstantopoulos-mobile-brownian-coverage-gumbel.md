# Gumbel fluctuations for continuum coverage by mobile Brownian particles

Let a homogeneous Poisson process of intensity \(\lambda>0\) in \(\mathbb R^d\), \(d\ge3\), launch independent Brownian motions with generator \(\Delta/2\). A point is detected when a particle comes within \(a>0\) of it. Let \(T_R\) be the time when **all points of a continuum cube of side \(R\)** have been detected. Put
\[
 H(t)=\mathbb E|W_a[0,t]|,\quad
 \kappa_a=\tfrac12(d-2)|S^{d-1}|a^{d-2},\quad
 \beta_a=\lambda\,\frac{d\kappa_a}{da}.
\]
Let \(\Gamma_a\) be the cell intensity per unit volume of the stationary isotropic Poisson hyperplane mosaic normalized by \(\beta_a\,\sigma(d\theta)\,ds\) on planes \(\{u:u\cdot\theta=s\}\), \(s>0\), with \(\sigma\) the uniform probability on \(S^{d-1}\). In particular
\[
 \Gamma_a=\frac{(\beta_a/2)^d}{d!}\,
                \mathbb E|\det(\Theta_1,\ldots,\Theta_d)|,                \tag{1}
\]
where the \(\Theta_i\) are independent with law \(\sigma\). Define the large solution \(b_R\) of
\[
                 \lambda H(b_R)-d\log b_R=d\log R+\log\Gamma_a.            \tag{2}
\]
Then \(\lambda\kappa_a(T_R-b_R)\) converges in law to the standard Gumbel distribution, whose distribution function is \(\exp(-e^{-x})\), and its finite absolute moments converge. In particular
\[
 \mathbb E T_R=b_R+\frac{\gamma_{\rm E}}{\lambda\kappa_a}+o(1),\qquad
 \operatorname{Var}(T_R)\longrightarrow \frac{\pi^2}{6(\lambda\kappa_a)^2}. \tag{3}
\]
Here \(\gamma_{\rm E}\) is Euler's constant. This is a fixed-radius continuum-coverage theorem; it does not merely cover a fixed lattice of targets.

[Peres–Sinclair–Sousi–Stauffer, *Mobile geometric graphs: detection, coverage and percolation*, PTRF 156 (2013), 273–305](https://link.springer.com/content/pdf/10.1007/s00440-012-0428-1.pdf#page=4), Theorem 1.4, answered Konstantopoulos's first-order mean question and proved relative concentration. They did not give a limiting fluctuation law. [Gracar–Jahnel–Lüchtrath–Vu, §2.4](https://arxiv.org/pdf/2602.22109#page=7) ask about characteristics beyond the mean, including the variance. [Hall 1985](https://link.springer.com/content/pdf/10.1007/BF02451430.pdf) proved hyperplane limits and vacancy counts in high-intensity mosaics with a fixed grain law, a close static antecedent; here the seed intensity stays fixed and the whole Brownian sausage law changes with time. Discrete target cover laws for random interlacements or Poisson cylinders are also distinct. We use capacity for generator \(\Delta/2\); under that convention the coefficient multiplying \(a^{d-2}t\) in the mean sausage volume is \(2\pi^{d/2}/\Gamma(d/2-1)\) (the reciprocal of the constant printed in PSSS (8)). It follows directly from (4) below.

## 1. A heat-content identity and a capacity derivative

For a compact target \(K\) of the types used below, let \(H_K\) denote first visit, \(h_K(x)=P_x(H_K<\infty)\), and \(H_t(K)=\int P_x(H_K\le t)\,dx\). By reflection and translation, \(H_t(B_a)=H(t)\). The Brownian last-exit identity with equilibrium measure \(e_K\) gives \(\int P_x(0<L_K\le t)\,dx=t\operatorname{cap}(K)\): integrate \(p_s(x,y)\,dx\,e_K(dy)\,ds\). This is the usual transient Brownian last-exit decomposition, e.g. [Sznitman (2.10)](https://ethz.ch/content/dam/ethz/special-interest/math/department/Research/Research_Groups/Sznitman/Publications/2013_scalinglimits.pdf#page=10). The difference from first hitting by \(t\) is the measure of paths which hit during \([0,t]\) and return after \(t\). Apply the Markov property at deterministic time \(t\), and then reverse the first segment under Lebesgue initial measure, to obtain the exact formula
\[
 H_t(K)=t\operatorname{cap}(K)+E_t(K),\qquad
 E_t(K)=\int P_y(H_K\le t)\, h_K(y)\,dy .                                  \tag{4}
\]
These integrations are justified by nonnegativity; all the targets have finite heat content at finite \(t\) by the Brownian maximal-displacement bound. The remainder is increasing both under set inclusion and as \(t\) increases. Sets with Lipschitz boundaries here have null boundary, so convention at a deterministic last-exit endpoint does not affect (4).

For a ball, \(h_{B_a}(x)=\min(1,(a/|x|)^{d-2})\). For \(|x|\ge2a\), to hit by \(t\) the path first reaches the sphere of radius \(|x|/2\) by \(t\), at Gaussian-maximal cost \(C e^{-c|x|^2/t}\), and then hits the target with probability at most \((2a/|x|)^{d-2}\). Inserting this and \(P_x(H_{B_a}\le t)\le h_{B_a}(x)\) in (4) gives \(E_t(B_a)=o(t)\); the bounds are \(O(1+\sqrt t)\), \(O(1+\log t)\), and \(O(1)\), respectively in \(d=3,4,\ge5\). For \(0<s_1\le s_2\) near \(a\), scaling and monotonicity in time give
\[
 0\le E_t(B_{s_2})-E_t(B_{s_1})
 \le(s_2^d-s_1^d)E_{t/s_1^2}(B_1).
\]
Consequently the remainder differs by \(o(1)\) for any two nested targets between balls of radii \(a-O(1/t)\) and \(a+O(1/t)\). For fixed \(s>0\), the same stationary time reversal at the split time gives
\[
 H(t+s)-H(t)=\int P_y(H_{B_a}\le s)P_y(H_{B_a}>t)\,dy .
\]
This decreases to a finite limit; averaging along the progression \(t=ns\) and using \(H(t)/t\to\kappa_a\) shows that the limit is \(s\kappa_a\). Negative fixed increments follow by subtraction. Continuity of \(H\) follows also from this identity, since its right-hand side is at most \(H(s)-|B_a|\to0\) as \(s\downarrow0\) (points inside the ball have \(H_{B_a}=0\); use Brownian maximal displacement outside). As \(E_t\) is nondecreasing, the left side of (2) is strictly increasing for all large \(b_R\) and tends to infinity, giving an unambiguous solution with \(b_R\sim d\log R/(\lambda\kappa_a)\).

We need the capacity expansion for the star-shaped body with radial function \(a+\varepsilon f(\theta)\), for a fixed Lipschitz function \(f\):
\[
 \operatorname{cap}(K_\varepsilon)
     =\kappa_a+\varepsilon\kappa'_a\int f\,d\sigma+O(\varepsilon^2).         \tag{5}
\]
For a direct proof, pull back the exterior energy \(\frac12\int|\nabla u|^2\) by the radial map \((r,\theta)\mapsto(r+\varepsilon\chi(r)f(\theta),\theta)\), where \(\chi=1\) near \(a\) and vanishes for large \(r\). The pulled-back matrices differ from identity by \(O(\varepsilon)\) uniformly. Both equilibrium potentials have trace one on the fixed sphere. Subtract the two minimizing weak equations and test by the difference of potentials, giving \(O(\varepsilon)\) difference in gradient \(L^2\). Thus testing the pulled-back energy with the unperturbed potential \(u(r)=(a/r)^{d-2}\) incurs error \(O(\varepsilon^2)\), by the minimizing equation. For this radial function, tangential derivatives of \(f\) enter the energy only at quadratic order. Its first variation per angular surface element is
\[
 \tfrac12 f(\theta)\int_a^\infty |u'(r)|^2
             \bigl((d-1)r^{d-2}\chi(r)-r^{d-1}\chi'(r)\bigr)\,dr
     =\tfrac12 f(\theta)(d-2)^2a^{d-3}.
\]
Indeed the radial integrand without \(f/2\) is \(-(\chi(r)\,r^{d-1}|u'(r)|^2)'\). This proves (5), uniformly with bounded Lipschitz data and \(a\) in a compact subinterval of positive radii.

## 2. The local law at an undetected point

At time \(t\) the detected set is the Poisson union of radius-\(a_t\) sausages, where we allow \(a_t=a+O(1/t)\), and write \(p_t=\exp[-\lambda H_t(B_{a_t})]\) for single-site vacancy. If 0 is vacant, the conditional probability that \(u_1/t,\ldots,u_j/t\) are all vacant is exactly
\[
 \exp\left(-\lambda\bigl[H_t(B_{a_t}\cup\bigcup_i(B_{a_t}+u_i/t))
                                       -H_t(B_{a_t})\bigr]\right).        \tag{6}
\]
This is the void formula on Poisson space of initial positions and paths. The union is star shaped about 0 for large \(t\), and its radial function is \(a_t+t^{-1}\max(0,\max_i u_i\cdot\theta)+O(t^{-2})\) uniformly in \(\theta\), by the quadratic formula for a translated sphere. Use (5) with upper and lower radial perturbations and the monotone remainder bound from (4). Then (6) converges to
\[
                         \exp\left[-\beta_a
                             \int\max(0,\max_i u_i\cdot\theta)\,\sigma(d\theta)
                             \right].                                   \tag{7}
\]
This is the joint membership law in the zero cell \(Z\) of the hyperplane mosaic used in (1). Inclusion–exclusion also gives all finite joint vacancy/nonvacancy laws. In particular the angular averaging is not replacing correlated Brownian motions by independent static balls; it follows from the capacity variation of the exact union of translated targets.

We also need a uniform two-point bound, for \(a_t\) in a fixed small neighborhood of \(a\):
\[
                 P(y\text{ vacant}\mid 0\text{ vacant})
                          \le e^{-c t\min(|y|,1)}.                         \tag{8}
\]
By the monotone remainder this follows from a lower bound of order \(\min(|y|,1)\) for \(\operatorname{cap}(B_{a_t}\cup(B_{a_t}+y))-\operatorname{cap}(B_{a_t})\). For small \(|y|\) this is (5) with \(f(\theta)=(\theta\cdot y/|y|)_+\), using rotation invariance and uniformity. For \(|y|\) bounded below, there is a fixed-radius subball of the translated ball on its far side, separated from \(B_{a_t}\) by a positive uniform gap. Add to the unit equilibrium probability of \(B_{a_t}\) a small fixed fraction of unit equilibrium mass of that subball. Its cross energy is strictly below the energy of the first unit probability, uniformly by the explicit ball potential, and its own energy is uniformly bounded. This test probability decreases the energy by a fixed amount, proving the bound.

For completeness the hyperplane mosaic is stationary because the plane intensity can equivalently be integrated as \((\beta_a/2)\sigma(d\theta)\,ds\) over signed \(s\) (the two representations of each unoriented plane). It is locally finite, and every cell is bounded almost surely: for each rational point choose planes from small angular neighborhoods of each positive and negative basis direction at finite offsets beyond that point, which enclose it. Every cell interior contains a rational point. The expected number of cells meeting a fixed cube is finite, bounded by a polynomial moment of its Poisson number of intersecting planes. In general position every cell has a unique minimizing vertex for a fixed generic linear functional. Each vertex is the minimum for exactly one of its adjacent cells: choose the orthant among the \(d\) incident hyperplanes whose extreme rays all increase that functional. This gives a translation-equivariant bijection of cells and vertices. Integrating a \(d\)-tuple of planes by Poisson Mecke, the offset-to-intersection-point Jacobian is \(|\det(\Theta_1,\ldots,\Theta_d)|\), giving (1).

## 3. Vacant mesh representatives and the continuum limit

Fix \(c>0\) and mesh \(c/t\), and consider the points of that mesh in the target cube. Call a vacant point a representative if no lexicographically earlier **vacant mesh point in the cube** lies within physical distance 1. Thus the mesh is fully covered if and only if there are no representatives, since any nonempty finite set of vacant points has a lexicographic minimum. Two representatives cannot be within distance 1.

Outside a width-1 boundary strip, the conditional representative probability given vacancy tends to \(p(c)\), the probability that \(Z\cap c\mathbb Z^d\) has no lex-earlier point than 0. For a fixed finite set of local mesh sites this follows from (7). For the omitted mesh sites \(y=cz/t\), \(|y|\le1\), apply (8) and sum the tail \(\sum_{|z|>M}e^{-c'c|z|}\), uniformly in \(t\), then let \(M\to\infty\). The event defining \(p(c)\) has positive probability: finitely many suitable nearby planes can confine \(Z\) to a ball of radius less than \(c\).

Assume temporarily \(t\sim d\log R/(\lambda\kappa_a)\) and \(R^d t^d p_t\to \Lambda\in(0,\infty)\). The representative mean tends to \(\Lambda p(c)/c^d\), since the width-1 strip has \(O(R^{d-1}(t/c)^d)\) mesh sites and contributes \(o(1)\). For independence discard all Brownian marks whose displacement maximum before \(t\) exceeds \(D=C\log R\). For every fixed \(M\), choose \(C\) so large that the chance any discarded mark affects the cube enlarged by 2 is \(O(R^{-M})\): use Campbell, bounding possible start volume by \(C_d(R+1+a_t+\sup|B|)^d\), and the Gaussian maximal tail. The same choice bounds the error for each single site's representative or each pair by \(O(R^{-M})\), even without using the spatially smaller local tests. In the truncated process each representative depends only on the marked input in a spatial ball of radius \(D+a_t+1\) about it. This gives a dependency graph of maximum degree \(O((1+D t/c)^d)\), polynomial in \(\log R\). The intensity and probability comparison use **actual coverage by traces**; the displacement cutoff is only for dependence.

Let \(m\asymp (Rt/c)^d\) be the number of mesh sites. The sum over dependency neighbors of the products of the marginal probabilities is \(o(1)\), since \(mp_t=O(1)\), and the degree is polylogarithmic. The sum of joint probabilities for distinct dependency neighbors is also \(o(1)\): for separations at most 1 it is zero by the representative rule, and for larger separations use \(p_t e^{-ct}+O(R^{-M})\) from (8). Take \(M\) larger than \(d+3\). The [Arratia–Goldstein–Gordon dependency graph Poisson estimate](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf) therefore gives
\[
              P(\text{mesh fully covered})\longrightarrow
                                         \exp[-\Lambda p(c)/c^d].         \tag{9}
\]

Here the necessary small-mesh limit is
\[
                               \lim_{c\downarrow0}p(c)/c^d=\Gamma_a.       \tag{10}
\]
To see this without an inverse-volume moment, shift the grid by an independent uniform vector in \([0,c)^d\). In the stationary hyperplane mosaic take one representative, the lexicographically least grid point, per cell hit by the shifted grid. Its intensity is \(p(c)/c^d\), by averaging the grid shift and using stationarity. Match representatives to their minimizing vertices (or any translation-equivariant cell centers). The two intensities are equal by translation invariance and mass transport: decompose space into unit cubes and sum the expected matched-pair counts from cube 0 to cube \(z\), then reverse source and destination by translation. Each cell has nonempty interior, so it hits every translate of a sufficiently fine grid. The number of cell centers in a unit cube has finite mean. Dominated convergence for these retained centers proves (10).

For \(t=b_R+x/(\lambda\kappa_a)\), the increment identity in §1 and (2) give \(R^dt^d \exp[-\lambda H_t(B_a)]\to e^{-x}/\Gamma_a\). The real cube is fully covered only if its mesh is fully covered at radius \(a\). Conversely full coverage of that mesh at radius \(a-\sqrt d\,c/t\) implies coverage of the continuum cube at radius \(a\): take the grid of step \(c/t\) starting from the lower corner and use nearest lower mesh coordinates, of distance at most \(\sqrt d\,c/t\). The half-open grid endpoint convention changes no volume estimate (the width-1 strip was discarded). By (4) for concentric balls,
\[
                 H_t(B_{a-\sqrt d\,c/t})-H_t(B_a)
                            \longrightarrow -\sqrt d\,c\,\kappa'_a .
\]
Thus (9) at the smaller radius uses \(\Lambda=e^{-x}e^{\sqrt d\,c\beta_a}/\Gamma_a\), with the same \(p(c)\), whereas at \(a\) it uses \(\Lambda=e^{-x}/\Gamma_a\). Let \(c\downarrow0\) in the sandwich using (10), proving the continuum Gumbel limit. With closed balls, coverage by time \(t\) is exactly \(\{T_R\le t\}\): locally finitely many trajectories at each bounded time horizon and continuity of their paths give right continuity of the increasing closed coverage events. The open-ball convention has the same limit by sandwiching the radii by \(a\) and \(a-o(1/t)\).

## 4. Moments and explicit centering in high dimensions

Fix a mesh constant \(c>0\). For \(t=b_R+s/(\lambda\kappa_a)\), \(s\ge0\), the smaller-radius mesh and a union bound give
\[
 P(T_R>t)\le C(1+Rt)^d e^{-\lambda H_t(B_{a-\sqrt d\,c/t})}
                  \le C'(1+s)^d e^{-s}.
\]
Indeed the smaller-radius heat-content difference is uniformly bounded for all large \(t\), \(H(t)-H(b_R)\ge \kappa_a(t-b_R)\) by (4), and \(b_R\to\infty\).

For \(b_R/2\le t=b_R-s/(\lambda\kappa_a)\le b_R\), \(s\ge0\), work at radius \(a\) with the truncated representatives. Their mean is bounded below by \(c_0(Rt)^d p_t\), uniformly in this interval for large \(R\): conditional single-site probabilities tend to the positive \(p(c)\), and truncation errors \(O(R^{-M})\) are negligible since \(p_t\ge p_{b_R}\). It is therefore at least \(c_1 e^s\), by (2), \(t/b_R\ge1/2\) and \(H(b_R)-H(t)\ge\kappa_a(b_R-t)\). The dependency graph bounds also give variance at most \(C\) times the mean throughout this interval. In fact add the individual variances and bound the sum of joint probabilities for neighbors by a constant times \((Rt)^d(1+D t/c)^d(p_t e^{-c' t}+R^{-M})\), which is \(o((Rt)^d p_t)\) uniformly. Consequently
\[
                    P(T_R\le t)\le C e^{-s}+O(R^{-M})
                     \qquad(b_R/2\le t\le b_R)
\]
by Chebyshev and the global cutoff error. For \(0\le t<b_R/2\) bound by the value at \(b_R/2\); throughout this remaining range the polynomial moment integration length is \(O(b_R)\), and the probability is \(O(e^{-\lambda\kappa_a b_R/2}+R^{-M})\). Negative \(t\) is impossible. These bounds prove uniform integrability of every finite power of the centered scaled time, hence the moment statements and (3).

For \(d\ge5\), the remainder in (4) tends by monotone convergence to \(\int h_{B_a}^2=|B_a|+|S^{d-1}|a^d/(d-4)\). In those dimensions (2) can equivalently be written
\[
 b_R=\frac{d\log R+d\log\log R+d\log(d/(\lambda\kappa_a))+\log\Gamma_a
         -\lambda\bigl(|B_a|+|S^{d-1}|a^d/(d-4)\bigr)}
        {\lambda\kappa_a}+o(1).
\]
In dimensions 3 and 4 the same exact centering (2) retains the nonconstant one-particle heat-content correction. No fluctuation claim in the recurrent dimensions 1 and 2 is made here.
