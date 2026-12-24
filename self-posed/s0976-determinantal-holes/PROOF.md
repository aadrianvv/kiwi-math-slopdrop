# The number of holes in a two-eigenvalue determinantal range

For normal \(n\)-by-\(n\) matrices put
\[
 \Delta(A,B)=\{\det(A+UBU^*):U\in{\rm U}(n)\}.
\]
A hole is a bounded connected component of its complement in \(\mathbb C\). A noncentral hole is one that does not contain \(0\).

**Theorem.** For every sufficiently large \(n\), there are normal \(n\)-by-\(n\) matrices \(A,B\), each with just two eigenvalues and with their multiplicities as equal as possible, whose determinantal range has at least \((1-o(1))\sqrt{n/2}\) noncentral holes. The same lower bound holds for open sets of pairs in the space of normal matrices, including pairs with simple spectra. More precisely, for each closed interval \(I\subset(0,\pi/2)\) with nonempty interior, write
\[
 L_{a,b}=\{1+i\tan \theta:a\leq\theta\leq b\},\qquad
 \mathcal D_{k,a,b}=\{z_1\cdots z_k:z_j\in L_{a,b}\}.
\]
Then the maximum number of noncentral holes of \(\mathcal D_{k,a,b}\), over \(a<b\) in \(I\), is \((1+o(1))\sqrt{k}\) as \(k\to\infty\). Each such product is a two-eigenvalue determinantal range in size \(2k\), and up to a nonzero scalar in size \(2k+1\).

Bebiano’s 1985/86 Portugaliae Mathematica example (pp. 196–197; see also [Bebiano 1986](https://doi.org/10.1016/0024-3795(86)90248-X) and [Bebiano–da Providência 2025, §3](https://www.mdpi.com/2227-7390/13/5/711#sec3)) already shows that a determinantal range can have a hole: a twelfth-order pair with two eigenvalues each, using six equal rotations to wind about \(0\). The new scope is an unbounded number of simultaneous noncentral holes, their sharp order and constant in the indicated segment class, and persistence under spectral perturbations. This is a result about the actual range, not a new case of the Marcus–de Oliveira convex-hull inclusion. The product formulation is in the sense of [Farouki–Moon–Ravani, §6.8](https://doi.org/10.1023/A:1010318011860), which treats Minkowski powers generally but does not compute these hole counts.

## 1. Exact two-eigenvalue ranges

Let \(A=\alpha_0P+\alpha_1(I-P)\) and \(B=\beta_0Q+\beta_1(I-Q)\) where \(P,Q\) are rank-\(k\) orthogonal projections in dimension \(2k+r\), \(r=0,1\). The elementary two-projection canonical form ([Halmos 1969](https://doi.org/10.1090/S0002-9947-1969-0251519-5)) puts \(P,UQU^*\) simultaneously in \(k\) two-dimensional blocks, with respective ranks one, and \(r\) common-zero dimensions. For clarity, the nontrivial principal angles already give the rank-one blocks; of the remaining four common eigenspaces the \((1,0)\) and \((0,1)\) dimensions are equal by equal rank, and the \((0,0)\) dimension exceeds the \((1,1)\) dimension by \(r\). Pair as indicated to get endpoint blocks. Conversely all block angles can be realized independently by selecting \(U\) blockwise.

In a two-dimensional block the determinant is affine in the squared cosine of the principal angle, with endpoints
\[
 z_-=(\alpha_0+\beta_0)(\alpha_1+\beta_1),
 \qquad z_+=(\alpha_0+\beta_1)(\alpha_1+\beta_0).
\]
This follows by expanding the determinant with \(P=\operatorname{diag}(1,0)\) and the other projection onto \((\cos v,\sin v)\). Thus the entire range is \((\alpha_1+\beta_1)^r L^k\), where \(L=[z_-,z_+]\) and powers mean products of independently chosen points. Any distinct nonzero endpoints are realizable: take \(\alpha_0=0,\alpha_1=1\), let \(p\) be any root of \(p=(z_--p)(z_+-p)\), and set \(\beta_0=z_--p,\beta_1=z_+-p\). These are distinct, and the displayed endpoint products are nonzero, in particular \(1+\beta_1\ne0\).

## 2. A gap formula in the logarithmic covering

Set \(d=b-a,\ f(x)=-\log\cos x\), and write angles in radians. In coordinates \((s,u)\mapsto \exp(u+is)\), \(\mathcal D_{k,a,b}\) is the image of the closed strip
\[
 ka\le s\le kb,\qquad \ell(s)\le u\le h(s),\qquad
 \ell(s)=k f(s/k).
\]
For \(s=ka+(j+t)d,\ 0\le t\le1\), its upper edge is
\[
 h(s)=(k-j-1)f(a)+j f(b)+f(a+td)
      =k c_d(s/k)-D_d(t),                                     \tag{1}
\]
where \(c_d\) is the affine chord of \(f\) on \([a,b]\), and
\[
 D_d(t)=(1-t)f(a)+t f(b)-f(a+td).
\]
The formula at the right endpoint uses \(j=k-1,t=1\). Indeed, for the sum of \(k\) angles \(s\), their level set in \([a,b]^k\) is a convex polytope, so the continuous sum of their \(f\)-values fills an interval; its minimum is Jensen’s value and its convex maximum is at a vertex with at most one angle not at an endpoint. Both \(\ell\) and \(h\) strictly increase since \(0<a<b<\pi/2\).

If \(kd\le2\pi\), any point outside the range can reach \(0\) or infinity radially except possibly points on the single ray with two lifts when \(kd=2\pi\). At that exception the two endpoints are distinct points by strict radial increase, and any missing point on the ray can first perturb its argument in the open complement. In fact here a ray with no hit or the endpoint slit gives a path between \(0\) and infinity; no noncentral holes occur.

Suppose \(kd>2\pi\). On the overlap interval \(K=[ka,kb-2\pi]\) define
\[
 F(s)=h(s)-\ell(s+2\pi)
     =E(s)-D_d\!\left(\left\{\frac{s-ka}{d}\right\}\right),\quad
 E(s)=k\big[c_d(s/k)-f((s+2\pi)/k)\big].                        \tag{2}
\]
At a given physical ray the intervals \([\ell(s+2\pi j),h(s+2\pi j)]\) that exist are ordered by **both** endpoints. A missed point not radially below all or above all is consequently in a unique adjacent gap, whose two angles must be \(s,s+2\pi\) for a unique \(s\in K\). Each connected interval \(J\) of \(\{s\in K:F(s)<0\}\) gives a connected open gap (taking \(s\) in the interior of \(J\))
\[
 \{ (s,u):s\in J,\ h(s)<u<\ell(s+2\pi)\}.                     \tag{3}
\]
No other sheet meets it. Distinct gaps cannot be identified by the exponential: if \(s'=s+2\pi j>s\), then \(h(s')\geq\ell(s+2\pi)\), placing the second gap strictly above the first in log-radius. If both endpoints of \(J\) have \(F=0\), its whole boundary maps into the range. Its image is therefore a bounded component of the complement, disjoint from \(0\): it is connected and open, and relatively closed in the complement by compactness of its closure. If a gap has \(F<0\) at the left endpoint of \(K\), it reaches points below all sheets when the lower-angle sheet disappears to the left; similarly a gap with \(F<0\) at the right endpoint reaches points above all sheets. This last observation follows by moving with a strict radial margin just across the endpoint. The lower bound uses only gaps strictly inside \(K\); for the upper bound it already suffices that every noncentral hole contains a gap and that each gap is connected.

## 3. Sharp lower bound and persistence

Fix \(\alpha\in\operatorname{int} I\), take \(a=\alpha-d/2,\ b=\alpha+d/2\), and put \(g=f'(\alpha)>0,\ w=f''(\alpha)>0\). For \(d\asymp k^{-1/2}\) the maximum of \(E\) is attained in the interior of \(K\) at \(s_*=kx_*-2\pi\), where \(f'(x_*)=c_d'\). In fact \(x_*=\alpha+O(d^2)\) by Taylor expansion and \(s_*\) has distance tending to infinity from both ends of \(K\). Its value is
\[
 E_* = k\big[c_d(x_*)-f(x_*)\big]-2\pi c_d'
     =kwd^2/8-2\pi g+O(kd^4+d^2).                            \tag{4}
\]
Here symmetry of the endpoints gives \(c_d' = g+O(d^2)\), \(c_d(\alpha)-f(\alpha)=wd^2/8+O(d^4)\), and the shift to \(x_*\) changes chord deficit by \(O(d^4)\).

Fix any \(0<\epsilon<1/2\). By continuity in \(d\), comparing \(d=c_-/\sqrt k\) and \(d=c_+/\sqrt k\) with \(c_-<\sqrt{16\pi g/w}<c_+\), choose \(d=d_k\) with \(E_*=(1-\epsilon)wd^2/8\). In particular \(kd^2\to16\pi g/w\). Since \(E''(s)=-f''((s+2\pi)/k)/k\), throughout
\[
 |s-s_*|\le (1-\epsilon)d\sqrt k/2
\]
one has
\[
 0 < \frac{wd^2}{8}\big[(1-\epsilon)-(1+o(1))(1-\epsilon)^2\big]
 \ \le E(s)\le (1-\epsilon)wd^2/8.
\]
The upper bound on the Taylor loss uses \(f''=w+o(1)\) uniformly on \([a,b]\). On every grid cell \([ka+jd,ka+(j+1)d]\) fully contained in this band, \(F>0\) at the ends, whereas at the midpoint \(D_d(1/2)=(1+o(1))wd^2/8\), so \(F<0\). Thus every such cell supplies a distinct noncentral hole by (3). The count is \((1-\epsilon)\sqrt k+O(1)\) or more. Letting \(\epsilon\downarrow0\) gives the asserted lower asymptotic for the maximum.

These examples persist. In each selected grid cell form a simple closed loop from the two mean-log-radius graphs of the lower and upper strips, joined by vertical intervals at the cell endpoints. The graphs are strictly ordered; the joining intervals lie entirely in the union of the open strips because \(F>0\) at both endpoints. Under the exponential this loop is still simple (its angular width is \(d<2\pi\)), surrounds a chosen interior gap point at the cell midpoint, and surrounds no other chosen point. Every point of the loop is in the image of the interior of one strip. Each such image point is a regular value at some block-rotation parameter: for \(\ell(s)<u<h(s)\), interpolate between the uniform angle tuple and a maximizing tuple in (1), attaining \(u\) at an all-interior nonconstant angle tuple. The Jacobian of \((\sum\theta_i,\sum f(\theta_i))\) has rank two there because \(f'\) is strictly increasing. In this parametrization the \(\theta_i\) are the arguments of the individual determinant factors; they are smooth local coordinates equivalent to the interior principal angles because the straight segment avoids \(0\) and has strictly monotone argument. The implicit function theorem with \(A,B\) as parameters, and a finite subcover of each compact loop, keep all loops in the perturbed determinantal range. Each selected gap point remains omitted by uniform determinant continuity over the full compact unitary group. A path from one gap point to any other or to \(0\) or infinity must cross its loop; hence every selected hole persists, including under small diagonal perturbations making both spectra simple.

## 4. Matching upper bound on a fixed angular sector

Write \(m=\min_{[a,b]} f''>0\), \(M=\max_{[a,b]} f''\), and \(D=Md^2/8\). The chord bound gives \(0\le D_d(t)\le D\). For large \(k\), independently of \(a,b\in I\), \(F\) is strictly convex on each grid cell intersected with \(K\): away from endpoints
\[
 F''(s)=f''(a+td)-k^{-1} f''((s+2\pi)/k)>0.
\]
Thus at most one connected negative interval can meet the interior of each cell. As \(E''\le-m/k\), the set \(E<0\) in \(K\) consists of at most two intervals, each contained in \(F<0\). These contribute at most two components. Every other component of \(F<0\) lies in \(0\le E<D\). This transition set has at most two interval pieces, one on each monotonic branch of the strictly concave \(E\), and each has length at most \(\sqrt{2Dk/m}\). Indeed, integrate \(E''\le-m/k\) toward the end of such an interval with smaller absolute slope; the change over length \(l\) is at least \(ml^2/(2k)\). Counting cells met by the transition intervals shows
\[
 \#\{\text{noncentral holes}\}\le \sqrt{k\,M/m}+O(1).         \tag{5}
\]
The absolute endpoint adjustment also handles equality \(E=0\) at an isolated gridpoint or the ends of \(K\).

If \(d\to0\), then \(M/m\to1\) uniformly for endpoints in \(I\), giving the needed sharp upper. Along any sequence with \(d\ge d_0>0\) one gets only \(O_{I,d_0}(1)\) holes. Indeed, for \(x=s/k\),
\[
 E(s)\ge k\,m(x-a)(b-x)/2-2\pi\sup_I f',
\]
using the lower chord defect of a strongly convex function and the mean value bound for the shift \(2\pi/k\). Thus \(0\le E<D\) is possible only at distance \(O_{I,d_0}(1/k)\) from an endpoint in \(x\)-coordinates, hence in a bounded number of cells in \(s\)-coordinates. These two cases, by passing to subsequences of lengths \(d\) in a compact interval, prove the uniform \((1+o(1))\sqrt{k}\) upper bound for the maximum. No upper bound over arbitrary segments with angles approaching \(\pi/2\) or straddling \(0\) is asserted.