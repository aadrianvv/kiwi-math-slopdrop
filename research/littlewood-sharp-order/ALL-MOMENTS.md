# Littlewood's integral at every moment: the remaining lower bound

Research draft, pending independent review, companion to [the constant-factor theorem](PROOF.md). We use its notation and results, in particular §4 on probes with connected zero set.

**Theorem.** For every $0<h<2$,
$$
 A_{n,h}\asymp_h n^{\Pi(2-h)},\qquad n\ge1 .
$$
Thus the upper estimate of the first note is sharp also for $1<h<2$, where the elementary comparison with a nonnegative power of distance in (13) of that note does not apply. For the earlier upper bounds with a power loss see [Beliaev–Smirnov, p. 720, Remark](https://www.unige.ch/~smirnov/papers/littlewood-j.pdf#page=2).

Fix $t=2-h\in(0,1)$ and $\beta=\Pi(t)>0$. Constants below can depend on $t$. Our starting point is the two-sided bound
$$
 H(L)\asymp L^\beta\qquad(L\ge1)
 \tag{1}
$$
from [§4 of the first note](PROOF.md). The proof has two steps. We find a large collection of probes lying at comparable **conformal** depths in one domain, with a polynomial local bound on their total weights. We then obtain the needed polynomial approximation by using the zero of the dual Cauchy transform at infinity in a single conformal chart.

## 1. Putting probes in one domain

Take $L$ sufficiently large. By (1), there is a compact connected $K$ of diameter at least one, a subharmonic $0\le u\le1$ on $B(0,4)$ vanishing on $K\cap B(0,4)$, and interior-disjoint disks $B(x_i,r_i)$ centered on $K\cap\overline{\mathbb D}$, $r_i\le1/100$, with
$$
 y_i\in\overline B(x_i,10r_i),\qquad u(y_i)\ge1/L,\qquad
 \sum_i r_i^t\gtrsim L^\beta .
$$
All collections are finite. By area we may omit radii above any fixed positive cutoff; take $10^{-6}$ here. At successive selections we will keep a sum of weights bounded below by a fixed positive multiple of $L^\beta$.

For points $y,a$ in the same component of $\widehat{\mathbb C}\setminus K$ let $G_a(y)$ be its Green function with pole at $a$, and set it to zero otherwise, including on $K$. Each component is simply connected since its spherical complement is connected. The Green functions extend continuously across the boundary by zero, as follows from a disk map taking the pole to zero, and $G_a(y)=G_y(a)$. Away from the pole the extended functions are subharmonic. We shall use the uniform estimate
$$
 G_a(y)\le C\qquad(|y|\le3/2,\quad 7/4\le |a|\le13/4).
 \tag{2}
$$
To see this take a probability $\lambda$ on a bounded part of $K$, say within distance $1/4$ of one of the $x_i$, with $\lambda(B(z,s))\le C s$ by uniform radial projection as in (7) of the first note. The function
$$
 C_0-\log|y-a|+\int\log|y-b|\,d\lambda(b)
$$
is nonnegative for $C_0$ large uniformly in $a$, by radial integration on bounded sets and cancellation at infinity. It majorizes $G_a$ by comparison off $K$ (the pole singularities cancel), proving (2).

Let $E=\{2<|a|<3\}$ and $E'=\{7/4<|a|<13/4\}$. For $|y|\le 11/10$,
$$
 u(y)\le C\int_E G_a(y)\,dA(a).
 \tag{3}
$$
Indeed take a smooth nonnegative radial function $\chi$ equal to zero for $|y|\le2$ and one near and beyond $|y|=3$, with Laplacian supported in $E$. Then $\chi+C\int_E G_a\,dA(a)$ is superharmonic on $B(0,3)\setminus K$ for sufficiently large $C$, by $-\Delta G_a=2\pi\delta_a$ there for $a\notin K$. It dominates $u$ at the boundary and hence throughout. The kernels are measurable by separate continuity off the diagonal and locally integrable by the same logarithmic majorant as in (2); integrating the supermean inequality with the cutoff correction, or using the local Green representation, justifies the comparison.

Choose $0<p<\min(1,\beta)$. Then
$$
 c\le\int_{E'}(L G_a(y_i))^p\,dA(a).
 \tag{4}
$$
Indeed (3) gives a lower bound for the supremum over $E$, and the local sup estimate for nonnegative subharmonic functions applies to $a\mapsto G_{y_i}(a)$ with every positive exponent. For clarity, that estimate for $p<1$ follows by taking nested neighborhoods of $\overline E$ in $E'$ with successive gaps $c2^{-j}$. Their suprema $M_j$ satisfy $M_j\le C4^j M_{j+1}^{1-p}\int_{E'}G_{y_i}^p$ by submean. Iterating gives the estimate since $\sum (j+1)(1-p)^j<\infty$ and the suprema are bounded.

For fixed $a\in E'$ and $v>0$ we have
$$
 \sum_{L G_a(y_i)\ge v}r_i^t\lesssim (L/v)^\beta .
 \tag{5}
$$
Cover the centers by a fixed finite number of balls of radius $1/10$ centered in $\overline{\mathbb D}$. In each such chart scale lengths by ten and divide $G_a$ by the bound in (2); then the probes in (5) are admissible for $H(CL/v)$, giving the claim by (1), with empty sum if $v>CL$. Now sum (4) with weights $r_i^t$. By (5) the part where $L G_a(y_i)>B$ costs $O(B^{p-\beta}L^\beta)$ for $B\ge1$ by dyadic summation. The part where $L G_a(y_i)<b$ costs $O(b^p L^\beta)$ by (1). Choose $B$ large and $b>0$ small. Averaging yields one $a$ and a subfamily of total weight $\gtrsim L^\beta$ with
$$
 b/L\le G_a(y_i)\le B/L.
 \tag{6}
$$
In particular all retained $y_i$ belong to the component $\Omega$ containing $a$.

## 2. Discarding excessive local growth

Write $G=G_a$. Fix an exponent $A>(2-t)/\beta$ and take $D$ a large constant. For each retained index test the successive radii
$$
 R_k=10\cdot 2^k r_i\le1/10,\qquad k\ge0 .
$$
Call the test bad if
$$
 \max_{\overline B(x_i,R_k)}G>D\,2^{Ak}/L .
$$
We may discard all disks having a bad test. To verify this fix the first bad index $k$. If $k\ge1$, two enlarged open balls $B(x_i,R_k/10)$ and $B(x_j,R_k'/10)$ of this class can meet only if their radii are comparable within a factor four. Otherwise, say $R_k'\le R_k/4$, the entire bad test ball of $j$ lies inside the previous test ball of $i$, contradicting its upper bound. For $k=0$ all the radii are already disjoint at the original scale.

Greedily select disjoint open $B(x_i,R_k/10)$ in decreasing order. For $k=0$ this keeps every disk. For $k\ge1$ each rejected ball meets a selected one of comparable radius $R$, and there are $O(2^{2k})$ such rejections per selected ball, by area and original disjointness. In each chart the selected balls qualify for (1) with threshold $D\,2^{Ak}/(CL)$, except for the fixed upper cutoff on the rescaled radii; the larger selected balls number $O(1)$ by area, absorbed in the same bound by (2) whenever the class is nonempty. This bounds the weight lost at first bad index $k\ge0$ by
$$
 C\,2^{(2-t)k}\left(\frac{L}{D2^{Ak}}\right)^\beta .
 \tag{7}
$$

This sums to $O(D^{-\beta}L^\beta)$, an arbitrarily small fraction for $D$ large. Omit also $r_i>L^{-1/A}$, costing $O(L^{(2-t)/A})=o(L^\beta)$ by area.

For the remaining disks $d_i=\operatorname{dist}(y_i,K)\asymp r_i$. The upper bound is immediate from $x_i\in K$. If $d_i$ were much smaller than $r_i$, apply the continuum decay (7) of the first note repeatedly at a nearest point of $K$, starting at radius $r_i$ where the maximum is $\lesssim 1/L$ by the retained tests. This contradicts (6) when $d_i/r_i$ is small enough. That proof of decay is local and applies here by (2).

There is a fixed $J>t$ such that
$$
 \sum_{|y_j-y_i|\le R}r_j^t\le C r_i^t (R/r_i)^J\qquad (R\ge r_i).
 \tag{8}
$$
In fact take $J=t+A\beta$. By comparability of $d_j$ with $r_j$ and the Lipschitz property of distance, the contributing $r_j$ are $O(R)$ and $|x_j-x_i|=O(R)$. For small $R$ take a chart about $x_i$ of radius $C_1R$ with sufficiently large fixed $C_1$, so all these centers and radii fit the center and radius cutoffs of $H$ after scaling. On the fourfold enlargement $G\lesssim (R/r_i)^A/L$ by the retained tests, provided $R$ is below a fixed small constant. Hence (1), (6) give a bound $C R^t(R/r_i)^{A\beta}$. For larger $R$ the same follows from $\sum r_j^t\lesssim L^\beta$ and $r_i\le L^{-1/A}$.

We can retain a fixed fraction of the weight with $|y_i-y_j|\gtrsim\max(r_i,r_j)$: near pairs with $|y_i-y_j|<c\max(r_i,r_j)$ for small enough $c$ must have comparable radii by the distance bounds, and every disk has boundedly many such neighbors by the original disjointness. Color this bounded-degree graph.

Finally apply the Möbius map $\psi(z)=1/(z-a)$, uniformly bi-Lipschitz on $|z|\le11/10$. Write $U=\psi(\Omega)$, $w_i=\psi(y_i)$. Then $U$ is simply connected on the sphere, contains infinity, and admits a univalent meromorphic map $\phi:\mathbb D\to U$ with a simple pole at zero. Its Green function $g$ with pole at infinity satisfies
$$
 g(\phi(\zeta))=-\log|\zeta|,\qquad
 b/L\le g(w_i)\le B/L,\qquad
 \operatorname{dist}(w_i,\partial U)\asymp r_i .
 \tag{9}
$$
The distance estimate uses the map and its inverse in fixed small neighborhoods of the $y_i$ and $w_i$, since $|y_i-a|$ is bounded above and below. The $w_i$ lie in a fixed bounded disk, are separated by $c\max(r_i,r_j)$, and satisfy (8) in place of the $y_i$, with adjusted constants.

## 3. The weighted bound on a conformal circle

Take $\eta>0$ sufficiently small and $D_i=\overline B(w_i,\eta r_i)$. We can require the fourfold enlargements to be disjoint, to be contained in $U$, and to have $g\le2B/L$ throughout by Harnack. Write
$$
 \phi(\zeta_i)=w_i,\qquad \theta_i=\arg\zeta_i,\qquad
 b_0=10(B+1),\qquad \rho=e^{-b_0/L}.
$$
Consider any measure $\nu$ supported on the $D_i$ with $|d\nu|\le r_i^{t-2}\,dA$ there, annihilating all polynomials of degree at most $N$. Put
$$
 F(z)=\int\frac{d\nu(w)}{z-w}.
$$
Then $f(\zeta)=F(\phi(\zeta))$ is holomorphic on a neighborhood of $|\zeta|\le\rho$, vanishing to order at least $N+2$ at zero. We show that $N/L$ large makes $F$ uniformly small at scale $r_i^{t-1}$ on circles about $w_i$ of radii $4\eta r_i$.

Write, using shortest angular distance,
$$
 Y(\theta)=\phi(\rho e^{i\theta}),\quad
 d(\theta)=\operatorname{dist}(Y(\theta),\partial U),\quad
 m(\theta)=1+L\min_i|\theta-\theta_i|,\qquad
 W(\theta)=d(\theta)^{t-1}m(\theta)^H
$$
where $H>0$ is a large fixed exponent, unrelated to the function $H(L)$ of (1). The elementary distortion facts we need are as follows. For $\zeta,\zeta'$ of depths $-\log|\zeta|,-\log|\zeta'|$ in $[b/(2L),(b_0+3)/L]$ and $q=1+L|\arg\zeta-\arg\zeta'|$, let $z=\phi(\zeta)$ and $z'=\phi(\zeta')$. With $\delta(z)=\operatorname{dist}(z,\partial U)$, we have
$$
 \delta(z)\asymp |\phi'(\zeta)|/L,\qquad
 \delta(z')+|z'-z|\le C q^C\delta(z) .
 \tag{10}
$$
The first follows by Koebe's quarter theorem on disks about $\zeta$ and on the image side for the inverse. For the second, within the annulus $|\zeta|\ge1/2$, the pre-Schwarzian satisfies $|\phi''/\phi'|\lesssim1/(1-|\zeta|)$ by local distortion on disks avoiding the pole. Join the points by going radially to ordinary depth $\min(1/2,C_2 q/L)$, around a circular arc and back, choosing $C_2$ sufficiently large. The integral of $|d\zeta|/(1-|\zeta|)$ is $O(1+\log q)$ and the path length is $O(q/L)$. Integrate first the logarithmic derivative and then $\phi'$ to get (10). In particular,
$$
 W(\theta')/W(\theta)\le C(1+L|\theta-\theta'|)^C
 \tag{11}
$$
for fixed $H$, by (10) in both directions.

We record two estimates at $Y=Y(\theta)$, writing $d=d(\theta)$ and $m=m(\theta)$. First $\operatorname{dist}(Y,\operatorname{supp}\nu)\ge c d$, by Harnack on balls about $Y$ since $g(Y)=b_0/L$ but $g\le2B/L$ on every $D_i$. Second,
$$
 |\nu|(B(Y,Rd))\lesssim d^t m^H R^J\qquad (R\ge1)
 \tag{12}
$$
for sufficiently large fixed $H$. Indeed if $D_j$ meets $B(Y,Rd)$ then $r_j\lesssim Rd$ by (9) and the Lipschitz property of $\delta$, taking $\eta$ small. Its center therefore lies in $B(Y,C Rd)$. For $i$ of nearest angle, (10) gives $r_i\gtrsim d m^{-C}$ and $r_i+|w_i-Y|\lesssim d m^C$. Apply (8) at $w_i$ with radius $C' R d m^C$, using $|\nu|(D_j)\lesssim r_j^t$. This gives (12).

Put $M=\max_{\theta}|F(Y(\theta))|/W(\theta)$. For fixed $0<\tau_0\le\tau\le2$,
$$
 |f(\rho e^{-\tau/L+i\theta})|
 \le C_{\tau_0} M W(\theta)\exp(-\tau_0 N/L).
 \tag{13}
$$
This follows by applying the Poisson bound for $\log|f(\zeta)/\zeta^{N+2}|$ on $|\zeta|\le\rho$, using (11). The Poisson average of $\log(1+L|\theta-\theta'|)$ is bounded independently of $L$ since the kernel is at most $C_{\tau_0}L/(1+L^2|\theta-\theta'|^2)$. If $M=0$ the conclusion is immediate.

Choose a fixed integer $k>J$. At $Y$ form the degree-$k$ Taylor polynomial $T_Y$ of $F$. For $|z-Y|\le C_3 d$ with $\operatorname{dist}(z,\operatorname{supp}\nu)\ge c_3 d$,
$$
 |F(z)-T_Y(z)|\le C_{C_3,c_3} W(\theta).
 \tag{14}
$$
Indeed the absolute kernel remainder is
$$
 \frac{|z-Y|^{k+1}}{|Y-w|^{k+1}|z-w|}.
$$
For $|w-Y|\lesssim d$ (with a sufficiently large fixed implied constant) this is $O(1/d)$; on farther dyadic annuli at radii $R d$ it is $O(R^{-k-2}/d)$. Thus (12) suffices. This finite expansion requires no convergence disk containing $z$.

Choose a small fixed $\tau_0>0$ and $k+1$ equally spaced values of $\tau$ in $[\tau_0,2\tau_0]$. The points $\phi(\rho e^{-\tau/L+i\theta})$ are within $c d/2$ of $Y$ and mutually separated by at least $c' d$ by local univalent distortion, where $c$ is the support clearance above. By (13) and (14), interpolation bounds $T_Y$ throughout $|z-Y|\le C_3 d$ by
$$
 C_{C_3}(1+M e^{-\tau_0 N/L})W(\theta).
$$
Taking $z=Y$ gives $M\le C$ for $N/L$ sufficiently large, and therefore
$$
 |F(z)|\lesssim_{C_3,c_3} W(\theta)
 \quad\text{in the region of (14).}
 \tag{15}
$$

## 4. Propagation back to the individual disks

Fix $i$ and write $Y_i=Y(\theta_i)$. Then $d(\theta_i)\asymp r_i$ and $W(\theta_i)\asymp r_i^{t-1}$. At
$$
 Z_i=\phi(\rho e^{-1/L+i\theta_i})
$$
and throughout $B(Z_i,c_4 r_i)$, (13) gives
$$
 |F|\lesssim e^{-cN/L}r_i^{t-1}.
 \tag{16}
$$
Indeed the image of a small disk of radius $c'/L$ about the indicated parameter contains this ball by (10) and Koebe. The points of that parameter disk have $\tau\in[1/2,2]$ and angular difference $O(1/L)$, so (11) applies.

There is a path of length $O(r_i)$ from $Z_i$ to and then around the circle $\partial B(w_i,4\eta r_i)$, staying in $B(Y_i,Cr_i)$ and at distance at least $c_5r_i$ from all $D_j$. To see this, start with the image of the radial segment to $\zeta_i$. By (10) this segment's image has length $O(r_i)$ and stays at distance comparable with $r_i$ from $\partial U$. Any fourfold enlarged $D_j$ it meets must have $r_j\asymp r_i$ by (9) and smallness of $\eta$. Thus only boundedly many are met by separation. Stop on first reaching the fourfold enlarged $D_i$, detouring around the other fourfold enlarged disks by replacing the portion from first entry to last exit by an arc of the corresponding circle. These enlargements are disjoint and miss $Z_i$ by the Green values. Add the whole terminal circle. The resulting path retains length $O(r_i)$ and distance comparable to $r_i$ from $\partial U$, again by (9). If any $D_j$ comes within a sufficiently small multiple of $r_i$ of the path, (9) forces $r_j\asymp r_i$, and the fourfold enlargement then ensures clearance at least $3\eta r_j$. This proves the path assertion.

A tube about this path of radius a small fixed multiple of $r_i$ satisfies (15) with $\theta=\theta_i$. Propagate (16) along the path by a bounded number of applications of Hadamard's three-circles theorem. Explicitly, use successive centers at spacing at most $s=c_6r_i$, starting at $Z_i$, with $s\le c_4r_i$ and all balls of radius $4s$ in the tube. A bound on the $s$-ball propagates to the next $s$-ball by taking the geometric mean with the bound on the $4s$-ball. Thus
$$
 \sup_{\partial B(w_i,4\eta r_i)}|F|
 \le C e^{-c' N/L} r_i^{t-1}
 \tag{17}
$$
for some uniform $c'>0$; the last part of the chain covers the terminal circle.

## 5. Conclusion

Prescribe $p(z)=(z-w_i)/(\eta r_i)$ on each $D_i$. By the Cauchy integral formula, integrating $F(z)(z-w_i)/(\eta r_i)$ on the corresponding circle in (17) and dividing by $2\pi i$ gives $\int_{D_i}p\,d\nu$. Therefore
$$
 \left|\int p\,d\nu\right|
 \lesssim e^{-c' N/L}\sum_i r_i^t .
$$
Duality in $L^1$ of the area measure weighted by $r_i^{t-2}$ on $D_i$ gives, for $N=\lceil C_\epsilon L\rceil$, a polynomial $P$ of degree at most $N$ with
$$
 \sum_i r_i^{t-2}\int_{D_i}|P-p|\,dA\le\epsilon\sum_i r_i^t.
$$
As in [§5 of the first note](PROOF.md), for fixed $\epsilon$ small compared to $\eta^2$ this gives $|P|\le2$ and $|P'|\ge1/(2\eta r_i)$ on the half disks for indices accounting for at least half of the total $t$-weight. The integral of $(P^\#)^h$ on their union is $\gtrsim\sum_i r_i^t\gtrsim L^\beta$. The union lies in a fixed bounded disk; a fixed dilation gives the same estimate up to constants in $\mathbb D$. Taking $L=n/C_\epsilon$ for large $n$, then adjusting constants for bounded $n$, proves the claim.
