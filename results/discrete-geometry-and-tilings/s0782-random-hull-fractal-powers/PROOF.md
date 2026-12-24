# Every intermediate random-polytope power occurs in every dimension

For every integer \(d\ge2\) and every \(0<\gamma<(d-1)/(d+1)\), there is an explicit convex body \(K\subset\mathbb R^d\), normalized to volume one, whose wet part has volume
\[
  w_K(t)=|\{z\in K:v_K(z)\le t\}|\asymp t^{1-\gamma}\qquad(t\downarrow0).
  \tag{1}
\]
Here \(v_K(z)\) is the smallest volume of a cap of \(K\) containing \(z\). For the hull \(P_n\) of either \(n\) uniform points or a Poisson sample of mean \(n\) in \(K\), it follows that
\[
 \mathbb E f_0(P_n)\asymp n^\gamma,\qquad
 \mathbb E|K\setminus P_n|\asymp n^{\gamma-1},
 \qquad
 \mathbb E f_j(P_n)\asymp n^\gamma\quad(1\le j<d).
 \tag{2}
\]
Comparison constants can depend on \(d,\gamma\); these are two-sided orders, not equivalents with leading constants. The model body is a box with a single separable, strictly convex \(C^{1,\eta_0}\) graph as its lower face, where the one-dimensional second derivative is a fixed full-support singular continuous measure. It is not globally strictly convex or smooth at its seams. The separate planar construction obtains an actual equivalent with a globally strictly convex \(C^{1,\eta_0}\) body.

**Question and scope.** [Besau–Gusakova–Thäle, Oberwolfach Report 58/2024, pp.3341–42](https://publications.mfo.de/bitstream/handle/mfo/4274/OWR_2024_58.pdf?isAllowed=y&sequence=1#page=41) ask for natural nonchaotic convex containers interpolating between the smooth and polytopal extremes for expected face counts. Their [block-product construction, arXiv:2411.19163](https://arxiv.org/abs/2411.19163) gives orders with powers indexed by the largest block dimension, and possible logarithms, hence a discrete set of powers in each fixed total dimension. Here each intermediate power is attained in every dimension by a fixed rule with one real parameter, and no logarithmic factor in the two-sided order. The new mechanism is the explicit multivariate wet-volume power via synchronized independent digit stops. Thäle–Winter, [Floating Body Asymptotics via Fractal Strings (11 November 2026)](https://arxiv.org/html/2611.16052v1), Example 4.1 and §5, already obtain every intermediate planar power in two-sided order, with almost polygonal bodies (and cite the earlier Schütt–Werner Example 2.8). Our new scope is the higher-dimensional full continuum, together with a different strictly convex graph construction and the planar equivalent in the companion. The general expected face-count transfer is given for clarity, not claimed as a new independent result.

## 1. The digit measure and its symmetric graph widths

Set \(p=d-1\), \(s=1-\gamma\), \(r=1/3\), \(R=\log 3\), and \(\theta=(1-s)/p\). Choose \(m\in(0,1/3)\) such that, for \(m_0=m_2=m,\ m_1=1-2m\),
\[
 \sum_{a=0}^2 m_a^{\gamma/p}=3^{\gamma(1+1/p)} .
 \tag{3}
\]
The left side tends to one as \(m\downarrow0\) and to \(3^{1-\gamma/p}\) as \(m\uparrow1/3\); the latter is larger than the right side by \(\gamma<p/(p+2)\). The left side is strictly increasing on this interval since \(0<\gamma/p<1\). Thus (3) defines \(m\) uniquely.

Let \(\mu\) be the ternary digit product measure on \([0,1]\) whose weights are \(m_a\), and extend it to the real line by identical translates on the unit intervals. It has no atoms and full support. It is singular to length measure by the digit strong law since the weights are not uniform. At every ternary level any two neighboring intervals have comparable masses, uniformly in the level: expanding the carry, all trailing digit factors 2 are replaced by factors 0, of identical weight; only the first changed digit gives a bounded ratio. Neighbors across an integer seam have equal mass. Write \(f\) for the convex primitive with \(f(0)=f'(0)=0\), \(f''=\mu\) distributionally. The maximum level-\(k\) interval mass is \((\max_a m_a)^k\). An interval of length between \(r^{k+1}\) and \(r^k\) meets at most two level-\(k\) intervals up to null endpoints, so \(f'\) is Hölder with \(\eta_0=-\log\max_a m_a/\log3>0\). Full support makes \(f\) strictly convex.

For \(x\in[0,1]\) outside the countable grid endpoints, let \(I_k(x)\) be its unique level-\(k\) interval, and define
\[
 L_a=-\log(rm_a)>0,\quad B_x(k)=\sum_{j=1}^kL_{a_j(x)},\quad
 k_x(u)=\min\{k\ge1:B_x(k)>u\},\quad \ell_x(u)=r^{k_x(u)} \quad(u\ge0).
\]
Put \(D_x(h)=f(x+h)+f(x-h)-2f(x)\) for \(h\ge0\). The triangular integral
\[
 D_x(h)=\int_{x-h}^{x+h}(h-|v-x|)\,d\mu(v)
\]
shows \(D_x(r^k)\asymp r^k\mu(I_k(x))\): the outer interval meets only a bounded number of neighboring level-\(k\) cells, while the level-\((k+1)\) cell of \(x\) lies inside \([x-r^k/2,x+r^k/2]\) and has at least \(m_{\min}\mu(I_k(x))\) of the mass. Since \(0<B_x(k_x(u))-u\le \max L_a\),
\[
 D_x(\ell_x(u))\asymp e^{-u}.
 \tag{4}
\]
The constants are uniform in \(x,u\). The nonnegative convex function \(D_x\) vanishes at zero, so scaling its argument by \(a\le1\) costs at most a factor \(a\), and by \(a\ge1\) gives at least a factor \(a\). Thus we can shrink or enlarge the width in (4) by constants to get any sufficiently small or large fixed multiple of \(e^{-u}\).

## 2. A synchronized stopping lemma

Let \(x_1,\ldots,x_b\) have independent uniform coordinates in \([0,1]\), for any \(0\le b\le p\); for \(b=0\) products are empty. Define
\[
 {\cal I}_b(t)=\int_{[0,1]^b}\int_0^1
 {\bf1}\left\{\epsilon\prod_{i=1}^{b}\ell_{x_i}(-\log\epsilon)\le t\right\}\,d\epsilon\,dx .
\]
Then \({\cal I}_p(t)\asymp t^s\) for \(0<t\le1\), and \({\cal I}_b(t)\lesssim t^s\) for \(0\le b\le p\) and \(t>0\). To see this, put \(\tau=\log(1/t)\), \(S(u)=u+R\sum_i k_{x_i}(u)\), and let \(U\) be the first \(u\ge0\) such that \(S(u)\ge\tau\). Our strict-inequality convention makes \(S\) right continuous and increasing with slope one between jumps. If \(\tau\ge0\) then \(\tau\le S(U)\le\tau+bR\), since jumps are at most \(bR\), and if \(U=0\) we have \(S(0)=bR\). Substituting \(\epsilon=e^{-u}\) gives \({\cal I}_b(t)=\mathbb E_P e^{-U}\), where \(P\) is the uniform digit law.

Change each coordinate's digit law independently to
\[
 q_a=r^{\,1-s}(rm_a)^\theta .
\]
Equation (3) says that these are probabilities with sum one. At the stopping vector of inspected prefixes of lengths \(k_i(U)\), the likelihood ratio is
\[
 \prod_{i=1}^b \exp[-s R k_i(U)+\theta B_{x_i}(k_i(U))].
\]
This change of measure is exact on a partition by countably many product cylinders: for a tuple of stopped prefixes, each terminal \(B_{x_i}(k_i(U))\) is strictly greater than \(U\). Any extension of that prefix tuple leaves the whole path \(S(u)\) unchanged for \(0\le u<\min_i B_{x_i}(k_i(U))\), hence leaves the first crossing and all inspected prefixes unchanged. For \(b=0\) one can just integrate directly. At the stop the log of \(e^{-U}\) times the likelihood ratio equals
\[
  -s S(U)+(s-1+b\theta)U
       +\theta\sum_{i=1}^b (B_{x_i}(k_i(U))-U).
 \tag{5}
\]
The last sum is uniformly bounded, and \(s-1+b\theta\le0\), with equality for \(b=p\). Integrate under the new probability and use the overshoot bound to conclude both assertions. For \(t>1\) the upper bound also holds trivially. For any fixed \(u_0<\infty\), \(S(u)\) is uniformly bounded for \(u\le u_0\), because \(L_{\min}>0\). Therefore at sufficiently small \(t\), replacing the inner integration endpoint \(1\) by any fixed \(\epsilon_0>0\) leaves \({\cal I}_p(t)\) unchanged.

## 3. From synchronized widths to the entire wet part

Take \(F(x)=\sum_{i=1}^p f(x_i)\), \(H=2+\max_{[0,1]^p}F\), and
\[
 K_0=\{(x,y): x\in[0,1]^p,\ F(x)\le y\le H\}.
\]
It is convex, compact, and has nonempty interior. The final body is its homothetic volume-one copy, which only changes constants in (1). We work with \(K_0\) first. Write \(z=(x,F(x)+\epsilon)\), \(\delta_i=\min(x_i,1-x_i)\). The full Macbeath region \(M_z=K_0\cap(2z-K_0)\) satisfies \(|M_z|\asymp_d v_{K_0}(z)\) by the classical Macbeath-volume comparison; see also the short proof in [the wet-part project, Eq. (4)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/LOCAL-ESTIMATES.md). For \(0<\epsilon\le\epsilon_0<1/4\) and \(u=-\log\epsilon\), we have the two-sided estimate
\[
 |M_z|\asymp \epsilon\prod_{i=1}^p \min\{\ell_{x_i}(u),\delta_i\}.
 \tag{6}
\]
Indeed, for displacement \((h,v)\) from \(z\) in \(M_z\), the side restrictions give \(|h_i|\le\delta_i\). Discarding the lid, the allowed vertical interval has width \(2\epsilon-\sum_i D_{x_i}(|h_i|)\), when positive. It is at most \(2\epsilon\), and (4) forces \(|h_i|\le C\ell_{x_i}(u)\). Conversely take \(|h_i|\le c\min\{\ell_{x_i}(u),\delta_i\}\) with \(c\) small. By (4) the displayed interval has width at least \(\epsilon\). Since \(F\) is uniformly Lipschitz on the box, both endpoints lie in \([-1,1]\) when \(c\) is small (each endpoint is a difference of two values of \(F\), plus or minus \(\epsilon\)). The lid leaves this whole interval available since \(H-y>1\). This proves (6).

The lower bound in (1) follows immediately by discarding side truncations in the product in (6) and using \({\cal I}_p(c t)\) for sufficiently small absolute \(c>0\), with the cutoff \(\epsilon_0\) allowed by §2. For the upper bound in this lower-face band separate the subset \(J\subseteq\{1,\ldots,p\}\) of clipped factors, for which \(\delta_i<\ell_{x_i}(u)\). For \(i\in J\) partition the coordinate into strips \(r^{j_i+1}<\delta_i\le r^{j_i}\), \(j_i\ge0\), each of length at most \(2r^{j_i}\). The wet condition implies
\[
 \epsilon\prod_{i\notin J}\ell_{x_i}(u)
     \le C t\,r^{-\sum_{i\in J}j_i},
\]
with a constant absorbing \(r^{-|J|}\). Ignore the clip-pattern conditions after this implication, and integrate the remaining independent coordinates by the upper bound on \({\cal I}_{p-|J|}\). The strip contribution is at most
\[
 C t^s\prod_{i\in J}r^{(1-s)j_i}.
\]
Since \(s<1\), summing all strips and the finitely many clip subsets gives \(O(t^s)\). This also treats the corner strata where several sides cut the same Macbeath region.

For \(\epsilon\ge\epsilon_0\), put \(\zeta=H-y\). A symmetric rectangle of displacements \(|h_i|\le c\delta_i\), \(|v|\le c\min(\zeta,\epsilon_0)\) is contained in \(M_z-z\), for sufficiently small constant \(c\): the sides and lid are automatic and the Lipschitz change of \(F\) plus the vertical displacement is less than \(\epsilon_0\). Thus \(v_{K_0}(z)\gtrsim\min(\zeta,\epsilon_0)\prod_i\delta_i\). The integral over the ambient box of the inverse \(s\)-th power of this product is finite, by one-dimensional integrations and \(0<s<1\). Markov's inequality bounds the wet volume in this remainder by \(O(t^s)\). This completes (1) including the lid and all sides.

## 4. Both sampling models and every expected face count

We include the transfer using only the classical economic cap covering and the common-cap tuple estimate. Work in the volume-one copy. For any \(a>0\), the volume of ordered \(d\)-tuples in a common cap of volume at most \(a\) is at most \(C_d a^{d-1}w_K(a)\). In barycenter coordinates the center \(z\) is in the wet part, and each point lies in the translate of \((d-1)(M_z-z)\), using the reflected centroid of the other points. Its volume is \(O_d(a)\), since the witnessing cap cuts at least half the symmetric \(M_z\). The linear-coordinate Jacobian is constant. This is the common-cap argument in [the wet-part project](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/discrete-geometry-and-tilings/r191-barany-reitzner-variance/PROOF.md). Count oriented facet-defining tuples grouped by outside cap volumes in the dyadic bands at \(a=2^j/n\), with the bottom band comprising volumes at most \(1/n\). An oriented facet requires all remaining points to miss its open cap, costing at most \(C_d e^{-c_d na}\) on each band, by the binomial formula or Poisson factorial moment formula. Thus
\[
 \mathbb E f_{d-1}(P_n)
 \lesssim_d n^d \sum_{j\ge0}(2^j/n)^{d-1}w_K(2^j/n)e^{-c_d 2^j}
 \lesssim_K n^{1-s}.
\]
Only bands reaching cap volume one are needed, and the formula with \(w_K(a)\le C a^s\) bounds the sum even if continued. Almost surely a full-dimensional hull is simplicial; each of its \(j\)-faces lies in a facet, giving the same upper bound for every \(j\). A Poisson hull of at most \(d\) points contributes an exponentially small expectation.

For the matching lower bound let \(a=1/n\). The [economic cap covering (Bárány–Reitzner Thm. 3.2 and its saturated Macbeath centers)](https://www.renyi.hu/~barany/cikkek/121.pdf#page=5) gives \(m\asymp_d w_K(a)/a\) centers \(z_i\) of depth \(a\) with pairwise disjoint half-Macbeath regions, and a minimal cap \(C_i\) through \(z_i\) for each. The covering caps covering the wet part have volume \(O_d(a)\); the reverse bound on \(m\) uses the disjoint cores of volume \(\gtrsim_d a\) in the wet part. We now specify the local facet event in each disjoint half-Macbeath region.

By an affine change of coordinates centered at \(z_i\), place the full Macbeath region between \(B\) and \(dB\), and let the minimal cap be \(C_i=K\cap\{z_d\ge0\}\). In these coordinates the cap lies in a fixed ball \(L_d B\). Indeed, the ball of radius 1/4 centered at e_d/2 lies in the cap. For any y in the cap, take the (d−1)-disk of radius 1/4 in that ball orthogonal to y−e_d/2. Its cone with apex y lies in the cap and has volume a fixed positive multiple of |y−e_d/2|. The cap volume is comparable to |M_0|≤|dB|, so |y| is bounded by a dimension-only constant. For any \(z\in K\) with \(z_d<0\), the segment to \(e_d\in K\) intersects the cap plane, giving \(|z'|\le L_d(1-z_d)\). In particular a halfspace \(\{u\cdot z\ge b\}\) with \(u\) sufficiently close to \(e_d\) and \(|b|\) sufficiently small excludes every \(z\in K\) with \(z_d\le-1\): use \(u_d\ge1/2\) and \(L_d|u'|\le1/8\). The original cap width is at least one, so such a cut is contained in the doubled cap \(2C_i\) (width doubled about the same supporting plane). This doubled cap has volume at most \(2^d a\) in the original coordinates.

In the half-Macbeath region choose disjoint tiny balls around the vertices of a fixed \((d-1)\)-simplex in the plane \(z_d=0\) and the ball \(\tfrac14 B\). They can be chosen, uniformly in the normalized coordinates, so that one point from each spans a plane of the preceding type with outside normal near \(e_d\). Each tiny ball has original volume \(\asymp_d a\). Require exactly one sample in each and no other sample in \(2C_i\), plus at least one sample outside \(2C_i\). This event has probability at least a dimension-only constant for large \(n\): use the multinomial formula for \(n\) points, or independent Poisson counts and \(|2C_i|\le 2^d/n\). On the event the chosen points form an exposed simplicial facet. For each fixed \(j\) choose a \(j\)-face of this facet. Faces chosen for distinct successful centers are distinct because their vertices lie in disjoint half-Macbeath regions; no independence between successes is required. Taking expectations gives \(\mathbb E f_j\gtrsim_d nw_K(1/n)\), as needed.

Finally, Efron's identity \(\mathbb E f_0(P_{n+1})=(n+1)\mathbb E|K\setminus P_n|\), or its Poisson Mecke counterpart \(\mathbb E f_0(P_n)=n\mathbb E|K\setminus P_n|\), gives the missed-volume assertion. The uniform variance theorem in the linked wet-part project also yields orders \(n^\gamma\) for every face count and \(n^{\gamma-2}\) for hull volume in these examples; no leading variance coefficient is asserted.
