# Solynin’s attainable-wire problem fails even on a bounded simply connected plate

In the **closed-obstacle harmonic-measure convention actually defined** on pp. 739–740 of [Solynin, *How to keep a spot cool?* (2021)](https://doi.org/10.5186/aasfm.2021.4648) ([author-uploaded full text](https://www.researchgate.net/publication/353682979_How_to_keep_a_spot_cool)), a wire is a compact continuum containing the anchor and meeting the plate boundary, and \(\omega(a,F,D\setminus F)\) includes first exits on \(F\cap\partial D\). His problem P2(a), printed p. 766, asks for an attainment theorem. We give a counterexample with a bounded simply connected planar plate and just one anchor. This mechanism is different from a half-plane wire escaping to infinity: the nonattainment is due to a nontrivial boundary impression carrying positive exit mass from its other side.

The introduction’s reduction of a simply connected plate to the disk is valid for interior-before-exit hitting, or for a Riemann map that extends homeomorphically to the boundary. In the printed closed-obstacle convention on a rough plate, distinct approaches can reach the same physical boundary point; this additional simultaneous exit is decisive here.

We use two disk facts proved in the companion *Solynin’s wire problem: existence, an analytic interior forest, and an unbounded obstruction*: (i) the closure in \(\overline{\mathbb D}\) of a connected interior wire has at most three accessible contacts on the plate circle, so the interior- and closed-hit objectives agree for it (§1); (ii) a compact disk continuum containing \(r\in(0,1)\) and touching the circle has harmonic measure at least
\[
 v_r=\frac2\pi\arcsin\frac{1-r}{1+r}
\]
at zero, with equality forcing its part inside the disk to be \([r,1)\) (§5, the strict Green-kernel proof of Beurling–Nevanlinna projection). The lower-bound value itself is classical and appears in Solynin (1.4). No quadratic-differential regularity from the companion is needed here.

## 1. The comb and its disk crosscuts

In the open rectangle \(R=(-1,2)\times(0,2)\), delete the vertical wall \(J=\{0\}\times[0,1]\), its horizontal arm \(H=[0,1]\times\{1\}\), and alternating teeth. For \(x_j=2^{-j}\), \(e_j=2^{-j-2}\), the \(j\)-th tooth is
\[
 \{x_j\}\times[0,1-e_j]\quad(j\ \text{odd}),\qquad
 \{x_j\}\times[e_j,1]\quad(j\ \text{even}).
\]
Call the remaining domain \(D\). The deletion is relatively closed: its only new possible limit points are in \(J\). Every corridor point with \(0<x<1,\ 0<y<1\) can reach \(x>1\) through finitely many gaps, and the latter region, the upper room and the left room are connected. Every deleted tooth is attached to the bottom boundary or to \(H\), and \(H\) is attached to \(J\), which meets the bottom boundary. Thus the sphere complement of this connected domain is connected, so \(D\) is simply connected.

Choose \(a=(-1/2,1/2)\), and let \(f:\mathbb D\to D\) be a Riemann map with \(f(0)=a\). The open vertical gap \(\gamma_j\) complementary to the \(j\)-th tooth inside the corridor is a crosscut, with length \(e_j\). The component beyond it is
\[
 D_j=D\cap\{0<x<x_j,\ 0<y<1\}.
\]
It is connected by the same finite-gap paths. The other component contains \(a\). The crosscut endpoint on \(H\) or on the bottom is locally a straight boundary point; its other endpoint is a straight slit tip, locally flattened by a square root. At either endpoint \(f^{-1}\) extends, from the interior of this chart, to a unique circle point, and \(f\) extends to that circle point with the given physical value. For an elementary verification, \(|f^{-1}(z)|\to1\) uniformly on approach to a compact patch of the physical boundary, since compact subdisks map away from that patch. In the local half-disk chart (after a square root at the tip), a branch of \(\log f^{-1}\) therefore has real part zero on the flat boundary; harmonic reflection and Hopf give the extension and a nonzero chart derivative. The endpoints correspond to distinct circle points, since they have different physical values.

It follows that \(f^{-1}(\gamma_j)\) is a disk crosscut. Write \(I_j\) for the closed circle arc on the \(f^{-1}(D_j)\) side of this crosscut. The \(I_j\) are nested, with \(I_{j+1}\) contained in the relative interior of \(I_j\): the endpoints of \(I_j\) have limiting physical abscissa \(x_j\), while \(\overline D_{j+1}\) lies in \(x\le x_{j+1}<x_j\). Their lengths tend to zero. Indeed a disk Brownian exit through the relative interior of \(I_j\) forces first crossing the interior crosscut, so by conformal invariance
\[
 \frac{|I_j|}{2\pi}\le \mathbb P_a(\tau_{\gamma_j}<\tau_D).
\]
The gaps shrink to the two points \((0,0)\) and \((0,1)\) along the two parities. The Brownian path stopped at finite \(\tau_D\) is compact and hits neither specified point, so the last probability tends to zero. Rotate the Riemann map so that \(\bigcap_j I_j=\{1\}\).

Approaching \(1\) radially in the disk eventually stays on the \(I_j\) side of each disk crosscut, since \(1\) is interior to \(I_j\); thus the physical radial path eventually remains in each \(D_j\). It must cross every \(\gamma_j\), whose heights tend to one and zero alternately. These crossings occur at radial parameters tending to one, since the image of a compact radial interval is contained in a compact subset of \(D\). By path continuity, the physical radial cluster set is consequently **all** of \(J\), and no other points. Choose \(r\in(0,1)\) so far out that \(f([r,1))\subset D_1\), and take the single anchor \(b=f(r)\).

## 2. The radial lower bound cannot be attained

Given any admissible compact wire \(K\subset\overline D\setminus\{a\}\) from \(b\) to \(\partial D\), let \(C\subset K\) be the closure of the component of \(K\cap D\) containing \(b\). Boundary bumping gives \(C\cap\partial D\ne\varnothing\), and \(C\cap D\) is connected. Then
\[
 \Gamma=\overline{f^{-1}(C\cap D)}^{\,\overline{\mathbb D}}
\]
is a compact continuum, contains \(r\), avoids zero, and touches the circle. Its interior part is \(f^{-1}(C\cap D)\), by relative closedness. It is therefore a trimmed disk wire and has no boundary tie. Interior-before-exit hitting probabilities are conformally invariant (equivalently exhaust the interior obstacle by compact subsets and use Brownian time change there). In particular
\[
  \omega(a,K,D\setminus K)\ \ge\ 
  \mathbb P_a(\tau_C<\tau_D)
  =\omega(0,\Gamma,\mathbb D\setminus\Gamma)\ \ge\ v_r .
\tag{1}
\]
Equality would force \(\Gamma\cap\mathbb D=[r,1)\). Then \(K\) contains \(K_*=\overline{f([r,1))}\), including \(J\).

But the interior-hit probability of \(K_*\) is \(v_r\), and it has an additional strictly positive boundary-hit probability. Brownian motion started at \(a\) has positive probability to exit the left rectangle \((-3/4,0)\times(1/4,3/4)\) through its open right side. Until that exit it stays in \(D\) and avoids \(f([r,1))\), which is in the right corridor. At that exit it hits \(J\subset K_*\) and exits \(D\) simultaneously. Hence \(\omega(a,K_*,D\setminus K_*)>v_r\). Monotonicity contradicts equality in (1).

## 3. Approaching the lower bound with genuine wires

For each \(j\), let \(\zeta_j\) be the endpoint of \(I_j\) mapping to the straight wall point of \(\gamma_j\). Then \(\zeta_j\ne1,\ \zeta_j\to1\) and \(f\) extends there with its finite physical boundary value. Choose \(\delta_j\downarrow0\) small, and take the disk wire
\[
 [r,1-\delta_j]\ \cup\ [1-\delta_j,\zeta_j].
\]
Its physical image plus the endpoint is a compact admissible arc touching the plate boundary at that single finite point. There is no Brownian tie at a single point. The disk wire differs from the optimal radial one only in a ball about \(1\) of radius tending to zero; the probability of visiting such balls before disk exit tends to zero by compactness of the stopped path and polarity of the point. Thus the physical wires have harmonic measures tending to \(v_r\). The sharp infimum is \(v_r\), but no wire attains it.

This yields a negative answer to unrestricted P2(a) in a bounded simply connected domain even if an endpoint at infinity would otherwise be permitted. It is compatible with attainment on finitely Jordan-bounded plates. It does not refute the interior-hit variant, nor does it settle the Jenkins–Strebel clause P2(b).
