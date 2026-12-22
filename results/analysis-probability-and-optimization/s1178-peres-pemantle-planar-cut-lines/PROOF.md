# Planar Gaussian walks lose global cut lines, but not faster than the Peres–Pemantle scale

Proof draft, 19 December 2026.

## 1. Statement and priority

Let \(S_0=0,S_1,\ldots,S_n\) be a walk in \(\mathbb R^2\). Write \(C_n\) for the event that there are \(k\in\{0,\ldots,n\}\) and \(u\in\mathbb S^1\) such that
\[
 u\cdot S_i\le u\cdot S_k\le u\cdot S_j \qquad(0\le i\le k\le j\le n).
\]
Then \(\mathbb P(C_n)\to0\) for every centered iid increment law of finite positive-definite covariance. For a centered nondegenerate Gaussian law, there is an absolute \(c>0\) such that
\[
 \mathbb P\bigl(C_n\text{ with }n/3\le k\le 2n/3\bigr)\ \ge\ \frac{c}{\log\log n}
\]
for all sufficiently large \(n\). The lower bound is not a matching upper bound.

[Peres, *An Invitation to Sample Paths of Brownian Motion*, §13.1, printed pp. 32–33](https://math.bme.hu/~gabor/BMinvit.pdf#page=36) poses precisely the Gaussian question, separating convergence to zero from the conjectured \(O(1/\log\log n)\) rate and crediting unpublished calculations of Robin Pemantle for the suggested obstruction to faster decay. [Bass–Burdzy, *Cutting Brownian Paths*, Memoirs AMS 137 (1999), no. 657, equation (0.1) and Theorem 0.7](https://digital.lib.washington.edu/bitstreams/80280261-9e51-4059-9bba-57c4f1bd44ae/download#page=7) proved the stronger local **Brownian** no-cut-lines theorem, with weak inequalities. The qualitative discrete conclusion below is a compactness consequence of this theorem. The quantitative discrete lower uses two projected middle survival constraints and two angular outer constraints; it verifies the suggested lower order separately. The one-direction \(1/\log n\) law was already established by [Peres](https://www.math.stonybrook.edu/~bishop/classes/math331.F18/Projects/PointsOfIncrease.pdf#page=1).

## 2. Qualitative convergence and the endpoints

For \(f\in C([0,1],\mathbb R^2)\), set
\[
\Delta(f)=\min_{t\in[0,1],\,u\in\mathbb S^1}
 \max\left\{\sup_{s\le t}u\cdot(f(s)-f(t)),\
             \sup_{s\ge t}u\cdot(f(t)-f(s))\right\}.
\]
The two displayed suprema are continuous in \((t,u)\) by uniform continuity of \(f\) and are nonnegative. The minimum is attained, and \(\Delta\) is \(2\)-Lipschitz in the uniform norm. Thus \(\{\Delta=0\}\) is exactly the closed event of a weak cut at some time, including endpoints. An invertible linear change of coordinates preserves existence of a weak cut, since it sends a normal via the transpose map followed by normalization.

The Bass–Burdzy theorem excludes every interior cut time of standard planar Brownian motion. A cut at 0 would put the entire path in a closed half-plane through 0. There is strictly positive probability that the path visits small neighborhoods of \((1,0),(0,1),(-1,0),(0,-1)\) at four fixed times in \((0,1]\), because the four positions have a strictly positive joint density. For sufficiently small neighborhoods, this puts 0 in the interior of the convex hull. By scaling, this positive lower bound also holds for \([0,1/m]\), and these interior events decrease with \(m\). Their intersection belongs to the Brownian germ sigma-field, so Blumenthal's zero–one law implies that 0 is interior almost surely, even in each such short interval. The translated reversed Brownian path handles time 1. Hence \(\Delta(B)>0\) almost surely; this is also true of a Brownian motion with any invertible covariance.

Let \(f_n\) be the polygonal interpolation of \(S_j/\sqrt n\) at \(j/n\). Donsker's theorem and Portmanteau give \(\mathbb P(\Delta(f_n)=0)\to0\); a discrete cut implies \(\Delta(f_n)=0\) by linearity between vertices. In fact, cuts anywhere on the polygonal path with simultaneous tolerance \(a_n=o(\sqrt n)\) in both unscaled inequalities have probability tending to zero, since their event is \(\{\Delta(f_n)\le a_n/\sqrt n\}\). For a Gaussian law these marginal conclusions can also be coupled through interpolation of \(B(j/n)\) on one Brownian path; exact cuts are absent for every sufficiently fine mesh on that coupling. This does not assert eventual absence along a single infinite discrete walk.

## 3. Two auxiliary estimates

By the linear invariance reduce the Gaussian law to \(N(0,I)\). For its length-\(r\) planar Gaussian walk \(W\) put \(A_u(r)=\{u\cdot W_j\ge0:1\le j\le r\}\). The Sparre Andersen identity says \(p_r:=\mathbb P(A_u(r))=4^{-r}\binom{2r}{r}\), so \(p_r\asymp(r+1)^{-1/2}\). For each fixed \(q>0\), uniformly in \(u\) and \(r\),
\[
 \mathbb E[(1+|W_r|/\sqrt{r+1})^q;\ A_u(r)]\le C_q(r+1)^{-1/2}. \tag{1}
\]
For \(r\ge1\) set \(r_j=\lfloor r/2^j\rfloor\) and keep the terms up to the last \(j\) with \(r_j>0\). The telescoping differences \(D_j=W_{r_j}-W_{r_{j+1}}\) sum to \(W_r\). If \(|W_r|>y\sqrt r\), some \(|D_j|>a y\sqrt r\,2^{-j/4}\), where \(a>0\) makes the infinite weights sum to 1. The event \(A_u(r)\) implies \(A_u(r_{j+1})\), which is independent of \(D_j\). The latter is a centered planar Gaussian with coordinate variance at most \(r2^{-j}\); also \(p_{r_{j+1}}\le C2^{j/2}/\sqrt r\), including the last term since \(r_{j+1}+1>r/2^{j+1}\). The union bound is therefore at most \(C r^{-1/2}\sum_j 2^{j/2}e^{-c y^2 2^{j/2}}\le C' r^{-1/2}e^{-c' y^2}\) for \(y\ge1\). Tail integration together with \(p_r\) proves (1); \(r=0\) is immediate. The reversed sign version is identical.

Let \(W_\alpha\) be the open planar wedge of angle \(\alpha\in[3\pi/4,\pi]\) and \(\nu=\pi/\alpha\in[1,4/3]\). For standard Brownian motion started at \(x\in W_\alpha\),
\[
 \mathbb P_x(\tau_{W_\alpha}>T)\le C(|x|/\sqrt T)^\nu. \tag{2}
\]
The constant is uniform in \(\alpha\). For \(|x|\ge\sqrt T/2\) it suffices to enlarge \(C\). Otherwise put \(R=\sqrt T\). Under \(z\mapsto(z/R)^\nu\), the sector of radius \(R\) maps to the unit upper half-disk. Its semicircle harmonic measure is at most \(C|z|\) for \(|z|\le 1/2\) in the image, by odd reflection of the bounded harmonic function across the central diameter and the interior gradient bound. Thus the chance to exit the sector by its circular arc is at most \(C(|x|/R)^\nu\). The mean sector exit time is at most \(C R^{2-\nu}|x|^\nu\). To see this, in polar coordinates use
\[
 V(r,\theta)=C_0R^{2-\nu}r^\nu\sin(\nu\theta)
       +r^2\left(-\tfrac12+\frac{\cos(2(\theta-\alpha/2))}{2\cos\alpha}\right).
\]
The angular factor in parentheses vanishes at both sides and has uniformly bounded first derivative, hence its absolute value is at most \(C_1\sin(\nu\theta)\). For \(C_0>C_1\), \(V\ge0\) on the radius-\(R\) sector and \(V\le C_2R^{2-\nu}r^\nu\). Its Laplacian is \(-2\). Stopping Itô's formula on an increasing relatively compact exhaustion of the sector and at bounded times gives \(\mathbb E_x\tau_{W_\alpha\cap B_R}\le V(x)\). Combining the arc exit bound with Markov's inequality for \(\tau_{W_\alpha\cap B_R}\) proves (2). The case \(\alpha=\pi\) is allowed, as also follows directly by reflection in the half-plane.

## 4. Angular second moment

Write \(E_u(k)\) for the cut at direction \(u\) and time \(k\). Take \(M=\lfloor\log n\rfloor\) equally spaced directions in an arc of angle \(\pi/4\) and let \(Z\) count the pairs \((u,k)\) with \(E_u(k)\) and \(n/3\le k\le 2n/3\). Independent left and right increments give \(\mathbb P(E_u(k))=p_kp_{n-k}\asymp 1/n\), so \(\mathbb EZ\ge cM\).

Realize the Gaussian walk as standard planar Brownian motion at the integers. With probability at least \(1-n^{-6}\), the Brownian path remains within \(b=C_0\sqrt{\log n}\) of its polygonal interpolation on every unit interval of \([0,n]\). Indeed the residuals are standard planar Brownian bridges, each with a Gaussian maximum tail by one-dimensional bridge reflection and a coordinate union bound. Call this good event \(G\); the contribution \(\mathbb E[Z^2;G^c]\le (M(n+1))^2 n^{-6}\) is negligible. We will not condition the Brownian arms on \(G\).

Fix \(k<l\) in the central interval, put \(m=l-k\), and set \(D=S_l-S_k\). The middle length-\(m\) walk between them and the two outward walks
\[
 U_i=S_{k-i}-S_k,\qquad V_i=S_l-S_{l+i}
\]
are independent increment paths, of lengths \(m,k,n-l\), respectively. The joint event implies the two independent middle requirements
\[
 u\cdot(S_{k+i}-S_k)\ge0\quad(1\le i\le\lfloor m/2\rfloor),
 \qquad
 v\cdot(S_l-S_{l-i})\ge0\quad(1\le i\le\lceil m/2\rceil).
\]
Let \(H\) denote their conjunction and \(D_1,D_2\) the endpoints of these two middle walks, so \(D=D_1+D_2\). By (1), independence, comparability of both nonzero half-lengths to \(m\) for \(m\ge2\), and \(1+a+b\le(1+a)(1+b)\) for \(a,b\ge0\),
\[
 \mathbb E[(1+|D|/\sqrt m)^q;\ H]\le C_q/(m+1),\qquad m\ge1. \tag{3}
\]
For \(m=1\) the empty first half contributes 1. In the outer walks the joint event imposes
\[
 u\cdot U_i\le0,\quad v\cdot U_i\le v\cdot D;\qquad
 v\cdot V_i\le0,\quad u\cdot V_i\le u\cdot D .
\]
The first constraint in each pair alone, kept over the entire outer length, yields \(\mathbb P(E_u(k)\cap E_v(l))\le C/[n(m+1)]\). We use this when \(m\le(\log n)^2\).

For larger \(m\), keep just the first one-sided persistence constraint for the first \(r=\lfloor m/4\rfloor\) steps of each outer arm. Extend the arms continuously by reversing or negating the respective Brownian portions. On \(G\) all later times in each such arm stay in the same open wedge
\[
 \{x:u\cdot x<|D|+2b,\ v\cdot x<|D|+2b\}.
\]
This follows from the inequalities at integer times, their preservation under interpolation, and the bridge error \(b\). If \(\varphi=\angle(u,v)>0\), the opening is \(\pi-\varphi\), and the tip lies a distance \((|D|+2b)/\cos(\varphi/2)\) along the unit bisector from the origin. In particular that displacement is \(O(|D|+\sqrt m)\), with no degeneration as \(\varphi\to0\). If \(\varphi=0\), use the half-plane with the same threshold and take the point \((|D|+2b)u\) on its boundary as origin for (2).

Conditional on the middle path and the first \(r\) steps of an outer arm, the further continuous increments of that arm are fresh Brownian increments, independently between the arms. The enlarged event (which no longer requires \(G\)) implies the arm lies in the wedge throughout the remaining time, which is at least \(n/4\). Apply (2) conditionally, bounding displacement from the tip by \(C(|D|+\sqrt m+|U_r|)\) in the first arm, and analogously for \(V\). If the starting position is outside the wedge, the enlarged event is simply impossible. Averaging over the first \(r\) steps subject to their own one-sided persistence via (1), the bound in each arm is at most
\[
 C\,m^{-1/2}(m/n)^{\nu/2}(1+|D|/\sqrt m)^\nu,
 \qquad \nu=\pi/(\pi-\varphi).
\]
Multiply the independent conditional estimates and integrate the middle constraint with (3), using \(2\nu\le8/3\). This gives
\[
 \mathbb P(E_u(k)\cap E_v(l)\cap G)\le
 \frac{C}{nm}\left(\frac mn\right)^{\nu-1}
 \le \frac{C}{nm}\left(\frac mn\right)^{\varphi/\pi}. \tag{4}
\]

For each ordered angle pair there are at most \(n+1\) choices of \(k\) for any given \(m\). The small gaps sum to \(O(1+\log\log n)\) per angle pair, and the same-time pairs contribute \(O(1)\) per angle pair. For the larger gaps the sum from (4) is \(O(\min\{\log n,1/\varphi\})\), interpreted as \(O(\log n)\) for \(\varphi=0\). Indeed, for \(0<a=\varphi/\pi\le1/4\), \(\sum_{m\le n}m^{a-1}/n^a\le 1+1/a\), also bounded by the ordinary harmonic sum. Our equally spaced directions have separation proportional to \(|i-j|/M\); summation over distinct angular pairs is bounded by \(C M^2(1+\log M)\). The same angles contribute at most \(C M\log n\). It follows that \(\mathbb EZ^2\le C M^2(1+\log\log n)\). Cauchy–Schwarz now gives the claimed lower bound for \(\mathbb P(Z>0)\).