# The mean absolute random determinant: a fourth-cumulant equivalent, including random \(0/1\) simplices

**Historical scope.** [Ziegler, *Lectures on 0/1-Polytopes*, §3.3, preprint p. 20](https://www.mi.fu-berlin.de/math/groups/discgeom/ziegler/Preprintfiles/067PREPRINT.pdf#page=20) asks for the expected volume of a simplex with independent uniform cube-vertex samples and discusses the classical Szekeres–Turán **second** determinant moment. The [2010 MathOverflow discussion](https://mathoverflow.net/questions/13008/expected-determinant-of-a-random-nxn-matrix) also distinguishes the zero signed mean, the second moment, and typical logarithmic order. [Nguyen–Vu](https://arxiv.org/abs/1112.0752) prove a CLT for the logarithm; that does not determine the first absolute moment. The expectation is reduced to zonoid volume by Vitale's classical identity, see [Breiding–Bürgisser–Lerario–Mathis, Theorem 5.4 and its Vitale specialization](https://arxiv.org/abs/2109.14996). The diffuse support/cap method comes from the companion to Reitzner's 2017 problems; here new integrated Fourier bounds handle arbitrary real entry laws, including the lattice laws in Ziegler's question, as well as common deterministic vector means. Targeted searches for the relative absolute first moment for Bernoulli matrices, the fourth-cumulant factor, and the general iid-entry result found no exact prior. These are geometric volume and distributional expectation assertions, not claims about computing determinants, matrix conditioning, or computational hardness.

**Theorem.** Let \(\xi\) be any fixed real law with \(\mathbb E\xi=0\), \(\mathbb E\xi^2=1\), and \(\mathbb E|\xi|^4<\infty\), and write \(\kappa=\mathbb E\xi^4-3\). Let \(A_n\) have independent columns each distributed as \((\xi_1,\ldots,\xi_n)+\mu_n\), where all entries of the centered column are independent and \(\mu_n\in\mathbb R^n\) is deterministic. If \(G_n\) is standard iid real Gaussian, then
\[
  \mathbb E|\det A_n|\ \sim\
       e^{-\kappa/8}\sqrt{1+\|\mu_n\|^2}\,\mathbb E|\det G_n|,
  \qquad
  \mathbb E|\det G_n|=\frac{2^{n/2}\Gamma((n+1)/2)}{\sqrt\pi}.
\tag{1}
\]
The ratio convergence is uniform in \(\mu_n\) for the fixed law \(\xi\). If \(X_0,\ldots,X_d\) are independent with law \((\xi_1,\ldots,\xi_d)\), then
\[
 \mathbb E\big|\operatorname{conv}(X_0,\ldots,X_d)\big|
   \sim e^{-\kappa/8}\frac{\sqrt{d+1}}{d!}\,\mathbb E|\det G_d|.
\tag{2}
\]
In particular a uniform random sign matrix has factor \(e^{1/4}\) relative to \(G_n\); a uniform random \(0/1\) matrix has mean absolute determinant asymptotic to \(e^{1/4} 2^{-n}\sqrt{n+1}\,\mathbb E|\det G_n|\). A simplex of \(d+1\) independent uniform vertices of \([0,1]^d\) has mean volume asymptotic to \(e^{1/4}2^{-d}\sqrt{d+1}\,\mathbb E|\det G_d|/d!\). The latter also follows from the fair \(0/1\) matrix formula by reflecting the cube after the first vertex is sampled. For biased iid Bernoulli \(p\in(0,1)\) matrices, (1) gives the same formula with \(2^{-n}\) replaced by \([p(1-p)]^{n/2}\), \(\sqrt{n+1}\) by \(\sqrt{1+np/(1-p)}\), and \(\kappa=1/[p(1-p)]-6\). Degenerate sampled simplices contribute zero; all assertions are unconditional.

## 1. Good directions, including caps, for any characteristic function

Let \(H\) have dimension \(d\), either all of \(\mathbb R^d\), or a hyperplane \(e^\perp\subset\mathbb R^{d+1}\) for an arbitrary deterministic unit \(e\). Set \(\eta=d^{-19/40}\). For a unit direction \(v\) in the ambient space put \(S_j(v)=\sum_i v_i^j\), and \(\phi(t)=\mathbb E e^{it\xi}\). We will show that there is a subset of the sphere in \(H\) of complementary probability smaller than any inverse power of \(d\), uniformly in \(H\), such that for every center \(u\) in the subset and every *ambient* unit \(v\) with \(|v-u|\le 3\eta\),
\[
 \|v\|_\infty\le 2d^{-9/20},
 \qquad
 \int_{d^{1/20}}^\infty \left|\prod_i\phi(tv_i)\right|\,\frac{dt}{t^2}
                   =O(d^{-5/4}).
\tag{3}
\]

Let \(\delta(x)=\operatorname{dist}(x,2\pi\mathbb Z)\). Since \(\xi\) is nondegenerate, the absolute difference of two independent copies has positive mass on some \([q_0,q_1]\subset(0,\infty)\). Denote its conditional law on that interval by \(\nu\). From \(1-|\phi(z)|^2=\mathbb E[1-\cos(z(\xi-\xi'))]\) and \(1-\cos x\ge 2\delta(x)^2/\pi^2\), for some \(b>0\),
\[
 |\phi(z)|\le \exp\left(-b\int\delta(qz)^2\,\nu(dq)\right).
\tag{4}
\]
This bound never assumes that \(\phi\) tends to zero at infinity.

Sample \(u=P_H g/\|P_H g\|\) with standard ambient Gaussian \(g\). With the required high probability, \(\sqrt d/2\le\|P_H g\|\le2\sqrt d\), \(\|u\|_\infty\le d^{-9/20}\), and \(\|g-P_H g\|\le d^{1/80}\) (the last norm is either zero or \(|\langle g,e\rangle|\)). In addition a positive fraction of the coordinates have \(1\le |g_i|\le2\), and \(\sum_i|g_i|=O(d)\). There is simultaneously a constant lower bound
\[
  \sum_i \delta(\tau g_i)^2\ \ge\ c_0 d\,\min(\tau^2,1),
        \qquad 0\le\tau\le 2q_1 d^{1/4}.
\tag{5}
\]
For \(0\le\tau\le\pi/4\) use the positive fraction with \(1\le|g_i|\le2\). For \(\tau\ge\pi/4\), the common expectation of the bounded terms is at least \(2(1-e^{-\tau^2/2})\) since \(\delta(x)^2\ge 2(1-\cos x)\). Apply the bounded-variable exponential tail on a mesh of width \(d^{-1}\) in this polynomial-sized parameter range, and extend using the Lipschitz bound \(2\pi\sum_i|g_i|\) for the sum in (5). All conditions so far fail with superpolynomially small probability; the max-coordinate bound follows from the Gaussian tail in each coordinate of \(P_H g\).

For \(v\) in the stated cap, its distance from \(g/\|P_H g\|\) is \(O(\eta)\). Since \(\delta\) is 1-Lipschitz, (5) at \(\tau=qt/\|P_Hg\|\) implies
\[
   \left(\sum_i\delta(qt v_i)^2\right)^{1/2}
        \ge c_1\min(t,\sqrt d)-O(qt\eta)
        \ge c_2\min(t,\sqrt d),
     \quad q\in[q_0,q_1],\quad 0<t\le d^{3/4}.
\]
Indeed \(t\eta=o(\min(t,\sqrt d))\) uniformly in this interval. Inserting in (4) gives an exponentially small integral from \(d^{1/20}\) to \(d^{3/4}\).

For larger frequencies at least \(m_0\ge c_3 d\) coordinates of \(v\) have magnitudes between \(c_4/\sqrt d\) and \(c_5/\sqrt d\): this holds for the indicated positive fraction of the Gaussian coordinates after scaling, and changing a coordinate by a fixed small multiple of \(d^{-1/2}\) consumes that much squared distance, so only \(O(d\eta^2)=o(d)\) coordinates can be lost. On any interval \([T,2T]\), Jensen in (4) gives for each of these coordinates
\[
 \int_T^{2T}|\phi(tv_i)|^{m_0}\,dt
 \le \int\int_T^{2T} e^{-b m_0\delta(q t v_i)^2}\,dt\,\nu(dq)
 \le C\frac{T+\sqrt d}{\sqrt d}.
\]
The second bound splits into full and partial periods of length \(\asymp\sqrt d\); the average of \(e^{-b m_0\delta^2}\) over its period is \(O(m_0^{-1/2})\). Hölder with the \(m_0\) retained coordinates bounds the integral of the product by the same upper bound. Multiply by \(T^{-2}\) and sum over dyadic \(T\ge d^{3/4}\), obtaining \(O(d^{-5/4})\). Together with the maximum bound and the intermediate frequencies, this proves (3).

## 2. Fourth cumulants at the height scale

Write \(c=\sqrt{2/\pi}\), \(G\sim N(0,1)\) and \(F(w)=\mathbb E|G+w|\). For the directions in (3), the Fourier identity for the absolute value and the Taylor expansion of \(\log\phi\) at zero give
\[
 \mathbb E\big|\langle v,X\rangle+w\big|
 =F(w)-\frac{c\kappa}{24}S_4(v)(1-w^2)e^{-w^2/2}
   +O(|w||S_3(v)|+S_3(v)^2+S_4(v)^2+d^{-5/4})
   +o(1) S_4(v),
\tag{6}
\]
where \(X=(\xi_i)_i\), with uniform errors on the caps, and \(o(1)\) depends only on the entry law. Indeed the Fourier integral is \((2/\pi)\int_0^\infty [1-\Re(e^{iwt}\prod\phi(tv_i))]\,dt/t^2\). For \(t\le d^{1/20}\), \(\log\phi(z)=-z^2/2-i(\mathbb E\xi^3)z^3/6+\kappa z^4/24+o(z^4)\) gives a total exponent error \(o(1)t^4 S_4(v)\) about the cubic-quartic approximation; the \(o(1)\) is uniform by the max-coordinate bound. All terms beyond \(-t^2/2\) are uniformly \(o(1)\) on the cutoff interval, by \(|S_3|\le\|v\|_\infty\) and \(S_4\le\|v\|_\infty^2\). The squared errors when exponentiating integrate to \(O(S_3^2+S_4^2)+o(1)S_4\). The odd cubic term is \(O(|w||S_3|)\), and \((2/\pi)\int_0^\infty t^2\cos(wt)e^{-t^2/2}\,dt=c(1-w^2)e^{-w^2/2}\). The remaining tail is exactly covered by (3) and the Gaussian bound. This uses only the finite fourth moment.

For \(u\) uniform on the sphere of \(H\), \(\mathbb ES_4(u)=3/d+O(d^{-2})\), \(\mathbb E S_3(u)^2=O(d^{-2})\), and \(dS_4(u)\to3\) in probability, uniformly over the possible \(e\). For the first two bounds, Gaussian numerator moments in \(H\) are \(3\sum P_{ii}^2\) and \(9p^\top Pp+6\sum_{ij}P_{ij}^3\), where \(P=P_H\), \(p=(P_{ii})_i\), by Wick's formula. The first is \(3d+O(1)\), and the second is \(O(d)\) by \(\|P\|\le1\), \(p_i\le1\), and \(\sum|P_{ij}|^3\le\sum P_{ij}^2=d\). Divide by the radial Gaussian moments of orders four and six. For concentration, the independent Gaussian coordinates satisfy the fourth-power and second-power laws of large numbers. Their normalized direction differs from \(u\) by \(O_{\mathbb P}(d^{-1/2})\) in the hyperplane case, and the quartic sum difference is \(o_{\mathbb P}(d^{-1})\) by the \(O(d^{-9/10})\) maximal-density-free gradient bound \(\|\nabla S_4(v)\|\le4\|v\|_\infty^2\|v\|_2\) on the segment between the directions, on the high-probability max-coordinate event.

Add \(|S_3(u)|\le d^{-3/4}\) and \(d S_4(u)=3+o(1)\) with a deterministic uniform \(o(1)\) to the good-center conditions; the resulting set has probability \(1-o(1)\). Throughout caps of radius \(3\eta\) about these centers, \(S_3\) varies by \(O(d^{-9/20}\eta)\) and \(S_4\) by \(O(d^{-9/10}\eta)\), by the corresponding gradient bounds. In particular (6) equals \(F(w)-c\kappa/(8d)+o(d^{-1})\) there for \(|w|=O(d^{-1/2})\).

## 3. Zonoid height sections, uniformly in the vector mean

We use two kinds of lifted random vector \(W\in H\oplus\mathbb R\). For (2) take \(H=\mathbb R^d,\ W=(X,1)\). For (1), put \(n=d+1\), take \(e\) in the direction of \(\mu_n\) (arbitrary if zero), \(H=e^\perp\), \(\lambda=\|\mu_n\|\), \(b_0=(1+\lambda^2)^{-1/2}\), \(a_0=\lambda b_0\), and
\[
             W=(P_H X,Q),\qquad Q=a_0+b_0\langle e,X\rangle .
\tag{7}
\]
This is the orthogonal decomposition of \(X+\mu_n\) followed by scaling its last coordinate by \(b_0\). Both cases have \(\mathbb E Q^2=1\). Let \(Z=\mathbb E[-W,W]\) and let \(Z_s\) be its section at height \(s\). Its height range is \([-\mathbb E|Q|,\mathbb E|Q|]\subset[-1,1]\). For interior heights the horizontal support is
\[
 h_{Z_s}(v)=\inf_w \{f_v(w)-sw\},\qquad f_v(w)=\mathbb E|\langle v,X\rangle+wQ|.
\tag{8}
\]
This follows by supporting the concave upper envelope at height \(s\) in the two-dimensional projection \((x,s)\mapsto(\langle v,x\rangle,s)\). The full zonoid contains a fixed ball around zero: every one-dimensional scalar projection of \(W\) has second moment one and bounded fourth moment for a unit direction, uniformly in \(H,a_0,b_0\). The second assertion follows by independence and the finite fourth moment of the entries (and the bounded constant shift). Interpolating first and fourth moments against the second gives the fixed support lower bound. Thus zero is interior to the horizontal section at all heights of order \(d^{-1/2}\).

For (7), the scalar \(f_v(w)\) is \(r\mathbb E|\langle v',X\rangle+ a_0w/r|\), with
\[
 r=\sqrt{1+b_0^2 w^2},\qquad v'=(v+b_0we)/r.
\]
At \(|w|\le D/\sqrt d\), \(v'\) is within \(O(d^{-1/2})=o(\eta)\) of \(v\), and true ambient cap estimates (3)–(6) apply. The Gaussian term is
\[
       r F(a_0w/r)=c+c w^2/2+O(w^4)
\]
uniformly, since \(a_0^2+b_0^2=1\). The same formula holds in the unpinned case with \(a_0=1,b_0=0\). Thus uniformly for the caps of radius \(\eta\) about the last good-center set of §2,
\[
 f_v(w)=c+c w^2/2-c\kappa/(8d)+o(d^{-1})\quad (|w|\le D/\sqrt d).
\tag{9}
\]
The same expansion holds for the spherical mean of \(f_v(w)\): first average (6) over the superpolynomial-probability Fourier set, changing \(S_3,S_4\) by \(O(d^{-9/20}|w|)\) and \(O(d^{-9/10}|w|)\), respectively, when passing to \(v'\). The moment bounds of §2 apply, and on the complementary set \(f_v(w)\le 1+|w|\) by Cauchy–Schwarz. This gives the stated \(o(d^{-1})\) averaged error, uniformly in the vector mean.

For fixed real \(y\) put \(s=y/\sqrt d\). On the good caps, minimize (9) minus \(sw\) in (8) with \(D\) sufficiently large: both endpoints have a positive order-\(1/d\) gap above the value at \(w=s/c\), so convexity excludes minima outside. The resulting section support on the caps is
\[
          h_{Z_s}(v)=B_d(s)+o(d^{-1}),\qquad
          B_d(s)=c-\frac{c\kappa}{8d}-\frac{s^2}{2c}.
\tag{10}
\]
Choosing \(w=s/c\) in (8) for every \(v\) gives the same upper bound for the mean support. Urysohn's inequality yields \(|Z_s|\le |B_d^{\rm Eucl}|(B_d(s)+o(d^{-1}))^d\), with \(B_d^{\rm Eucl}\) the unit Euclidean \(d\)-ball. For the lower bound the radial function at a good center \(u\) is \(\inf_{z\perp u}h_{Z_s}(u+z)\) over horizontal \(z\). On \(|z|\le\eta\) use (10) after normalization. On \(|z|=\eta\) the extra homogeneous factor \(\sqrt{1+\eta^2}\) makes \(h_{Z_s}(u+z)>h_{Z_s}(u)\), since \(d\eta^2\to\infty\). Convexity along rays excludes a lower value outside. Thus \(\rho_{Z_s}(u)\ge B_d(s)+o(d^{-1})\) for a set of directions of measure \(1-o(1)\). Radial integration shows that for fixed \(y\)
\[
 \frac{|Z_{y/\sqrt d}|}{|B_d^{\rm Eucl}|c^d}
       \longrightarrow e^{-\kappa/8-y^2/(2c^2)},
\tag{11}
\]
uniformly with respect to the mean parameters.

For height domination we need no individual projected density bound. The event \(\|P_H X\|<\epsilon_0\sqrt d\) has probability \(O(e^{-c_6 d})\) for a fixed sufficiently small \(\epsilon_0>0\), uniformly in \(H\) (with \(P_H=I\) in (2)). In the hyperplane case, in each disjoint coordinate pair choose a unit direction orthogonal to the restriction of \(e\); if the restriction is zero use either coordinate direction. These directions are orthonormal in \(H\). Their projections of \(X\) are independent with variance one and uniformly bounded fourth moments. Paley–Zygmund gives a uniformly positive probability that each square is at least \(1/2\), and a bounded-variable exponential tail for the number of successes proves the claim. The same proof works in the full space. Conditional on \(X\) off that rare event, its horizontal projection onto a uniform direction in \(H\) has an even density with maximum \(O(\sqrt d/\|P_HX\|)=O(1)\) (the elementary first-coordinate density of the sphere). The mean over the sphere of \(f_v(w)\) consequently exceeds its value at zero by at most \(Cw^2 \mathbb E Q^2+C|w|e^{-c_7d}=Cw^2+C|w|e^{-c_7d}\). Indeed Taylor with the conditional even density gives the quadratic bound for the shift by \(wQ\); on the short-norm event use Lipschitz of absolute value and Cauchy–Schwarz. In (8) choose \(w=s/(2C)\). By (9) averaged at zero, the mean support is at most \(c(1+C'/d)-c' s^2\), after absorbing the exponentially small term. Urysohn therefore dominates (11) by a constant times \(e^{-c'' y^2}\), extended by zero outside the height range. Dominated convergence, uniformly in the mean, gives
\[
               |Z|\ \sim\ 2 |B_d^{\rm Eucl}|c^d\,d^{-1/2}e^{-\kappa/8}.
\tag{12}
\]

## 4. Conversion to the original first moments

For (2), Vitale gives the multiplier \((d+1)/2^{d+1}\) from (12) to expected simplex volume (the determinant in dimension \(d+1\) is divided by \(d!\)). Since \(|B_d^{\rm Eucl}|c^d/2^d=\mathbb E|\det G_d|/d!\) by Gamma duplication, (2) follows. For (1), undoing (7) multiplies the \(n\)-volume of the zonoid by \(\sqrt{1+\lambda^2}\), and Vitale multiplies it by \(n!/2^n\) to give the first absolute determinant moment. With \(d=n-1\), the remaining factor is \((n/\sqrt{n-1})\,\mathbb E|\det G_{n-1}|\sim\mathbb E|\det G_n|\), since the ratio of successive Gaussian absolute moments is \(\mathbb E\chi_n\sim\sqrt n\). This proves (1).

For the historical normalization, the second moment in (1)'s model is exactly \(n!(1+\|\mu_n\|^2)\), by expanding against the second-moment matrix of one column. Thus the mean absolute value divided by the root second moment is of order \(n^{-1/4}\), rather than asymptotic to it. This distinguishes the first moment here from the second moment in the classical Szekeres–Turán discussion.
