# Littlewood's spherical derivative integral: constant-factor order

Research draft. Proposed proof, pending independent review. Write $\mathbb D=B(0,1)$, let $dA$ denote ordinary planar area, and put
$$
 P^\#=\frac{|P'|}{1+|P|^2},\qquad
 A_{n,h}=\sup_{\deg P\le n}\int_{\mathbb D}(P^\#)^h\,dA .
$$
Here $n\ge1$ and the polynomials are complex. The supremum is unchanged if the degree must be exactly $n$, by adding an arbitrarily small multiple of $z^n$ to a polynomial of lower degree. Use the universal integral means spectrum of **bounded univalent** maps:
$$
 B_b(t)=\sup_\phi \limsup_{s\downarrow0}
 \frac{\log\int_0^{2\pi}|\phi'((1-s)e^{i\theta})|^t\,d\theta}{\log(1/s)},
 \qquad \Pi(t)=B_b(t)-t+1 .
$$

**Theorem.** For each $0<h<2$ and $t=2-h$,
$$
 A_{n,h}\lesssim_h n^{\Pi(t)}.
 \tag{1}
$$
For $0<h\le1$ this note proves a two-sided estimate up to constants depending only on $h$; the [all-moments companion](ALL-MOMENTS.md) supplies the remaining lower bound. In particular Littlewood's original quantity satisfies
$$
 \boxed{\displaystyle c n^{B_b(1)}\le A_{n,1}\le C n^{B_b(1)}}.
 \tag{2}
$$
No numerical evaluation of $B_b(1)$ or asymptotic equivalent is asserted.

**Prior work and scope.** See [Beliaev–Smirnov, *On Littlewood's constants* (2005), pp. 719–721](https://www.unige.ch/~smirnov/papers/littlewood-j.pdf), for Hayman's Problem 4.18, the earlier work including Lewis–Wu's strict saving over the square-root bound, and the identification of the **exponent** with the universal Green-line exponent. Their main theorem and the following remark give upper bounds with an arbitrary positive power loss in terms of the general-domain packing spectrum; the identification there uses an announced comparison of spectra. See also [Eremenko's dynamical lower bound](https://www.math.purdue.edu/~eremenko/dvi/small_lit.pdf). Our point is **no loss at the critical power, in both directions for (2) and at every degree**. We use the Whitney approach of Beliaev–Smirnov and a disk estimate from the companion work, not the general-domain comparison. In particular no unpublished result on packing spectra is assumed.

## 1. The disk estimate

Fix $0<t<2$, and abbreviate $\beta=\Pi(t)$. Consider finite families of closed disks $D_i=\overline B(x_i,r_i)$ such that
$$
 x_i\in\overline{\mathbb D},\qquad 0<r_i\le1,\qquad
 |x_i-x_j|\ge10\max(r_i,r_j)\quad(i\ne j).
$$
Let $G$ denote the exterior Green function of their union with pole at infinity, extended by zero, and $\omega_i$ the harmonic mass of disk $i$ viewed from infinity. We use
$$
 0<\beta\le1-t/2,\qquad
 \sum_i r_i^t\omega_i^\beta\le C_t .
 \tag{3}
$$

Here are precise dependencies and the extension of parameter range in (3).

* The upper bound on $\beta$ follows from Hölder and the area integral. As explained in [the spectrum note, §1](../eremenko-polynomial-deficiencies/SPECTRUM.md), for these positive moments one may equivalently use meromorphic univalent maps of the disk with a simple pole at zero. The reciprocal after subtracting the central value gives one direction; the bounded square-root transform of a cross-ratio with two omitted values gives the other.
* For disks of common radius $r$, [the spectrum note, §2, (7)](../eremenko-polynomial-deficiencies/SPECTRUM.md) gives $\sum r^t\omega_i^q\le C_{t,q}$ if $q>\max(\beta,0)$. Though stated there for $1<t<2$, the proof works unchanged for $0<t<2$: the rounding and escaping-critical-point construction are independent of $t$; [Binder–Makarov–Smirnov, (1.10), (1.12), (1.16)](https://www.unige.ch/~smirnov/papers/bms-j.pdf#page=6) give the same pressure inequality for positive $t$; the balancing step needs only $\sigma t<\xi$ and the final split at $w=r^{t/2}$ uses only $t>0$. Centers on the unit circle can be included by a fixed dilation.
* Apply [the critical packing argument, §1](../eremenko-polynomial-deficiencies/ENDPOINT.md) with $p=\max(\beta,0)$. Its proof uses $t>0$ for bounded logarithmic energy and $t\le2$ for the disk growth bound; no relation $t=1+p$ is used there. To recall the limit step, localization and rescaling yield disks of radii $b_i$ and masses $\alpha_i$ in a small ball, with capacity bounded below, retaining at least a fixed fraction of the original weighted sum. In the $m$-fold repetition of this normalized configuration, radii are products and masses are at least $c_0^m\prod\alpha_{i_j}$. For $q>p$, sorting the final disks into $O_K(1+m)$ dyadic radius classes and shrinking within each class to common radius costs at most a factor two in the individual masses, by the radial Green mean formula. The preceding equal-radius estimate gives
$$
 \left(c_0^q\sum_i b_i^t\alpha_i^q\right)^m\lesssim_{K,q}1+m.
$$
First $m\to\infty$, then $q\downarrow p$ gives a uniform bound even if $p=0$. That last case is impossible by taking a planar grid of $\asymp r^{-2}$ disks of radius $r$. This proves (3); no clearing or deficiency argument is needed.

For $L\ge1$ let $\mathcal P_t(L)$ be the supremum of $\sum_i r_i^t$ over these families with **each** $\omega_i\ge 1/L$; put $\mathcal P_t(L)=0$ for $L<1$. Thus
$$
 \mathcal P_t(L)\lesssim_t L^\beta.
 \tag{4}
$$
We shall also prove the matching lower estimate at every $L\ge1$. Harmonic masses always refer to the particular retained finite union.

## 2. A threshold estimate for zero disks

Fix a number $D\ge10$. Consider subharmonic $0\le u\le1$ on $B(0,4)$ and finitely many disks centered at $x_i\in\overline{\mathbb D}$, disjoint in their interiors, of radii $0<r_i\le1/(100D)$. Suppose
$$
 u=0\ \text{on }\overline B(x_i,r_i),\qquad
 \max_{\overline B(x_i,D r_i)}u\ge1/L .
$$
Denote the supremum of $\sum r_i^t$ by $X_D(L)$. Fix $A>1$ so large that $16^4 A^{-\beta}<1$, and put $\gamma=(2-t)\log_A16<\beta$. For $L\ge1$ we claim
$$
 X_D(L)\lesssim_{D,A}
 L^\gamma+\sum_{k,l\ge0}16^{4k}
 \mathcal P_t\!\left(\frac{C_D(k+1)L}{A^k2^l}\right)
 \lesssim_{t,D,A} L^\beta.
 \tag{5}
$$

For each disk take the successive radii $R_k=D16^k r_i$ through the last index $m$ with $R_m\le1/10$. Put $b_k=\max_{\overline B(x_i,R_k)}u$. Stop at the first $k<m$ for which $b_{k+1}\le A b_k$. Without a stop, $A^m/L\le1$, so $r_i\gtrsim_D L^{-\log_A16}$. Such disks in total cost $O_D(L^\gamma)$ by area.

For stopped disks fix $k$ and a dyadic range $v\le b_k<2v$ with $v=A^k2^l/L$, $l\ge0$. The corresponding closed balls $\overline B(x_i,2R_k)$ have point overlap $O_{D,A}(16^{4k})$. Indeed, at any common point $y$ put $M(s)=\max_{\overline B(y,s)}u$. Writing $R=R_k$ for any of these disks, we have
$$
 v\le M(3R)\le\left(1-\frac{c}{D^2 16^{2k}}\right)M(10R),
 \qquad M(10R)\le2Av .
$$
The loss follows from the submean inequality on a disk of radius $6R$ about each point of $\overline B(y,3R)$, seeing the entire zero disk. The upper bound uses containment in $\overline B(x_i,16R)$. Only $O_{D,A}(16^{2k})$ dyadic bins of $R$ are possible: use every third occupied bin, for which the intervals $[3R,10R]$ are disjoint, and telescope the growth. In each bin disjointness of the original interiors gives $O_D(16^{2k})$ disks by area.

The doubled balls can therefore be colored with $O_{D,A}(16^{4k})$ colors so that within each color they are pairwise disjoint. Greedily color in decreasing order of radius: every intersecting ball of at least the current radius covers a fixed fraction of the current ball's area inside its triple dilate, so bounded overlap bounds the number of earlier neighbors.

In a single color the original zero disks satisfy the separation in §1. The Green function $G$ for their union satisfies $u\le C G$ in $B(0,3)$ by comparison, since the union lies in $B(0,1.1)$ and $G\ge c$ on $|z|=3$. On the circle of radius $3R/2$ about $x_i$ the mean of $G$ equals $\omega_i\log(3R/(2r_i))$, by the radial mean formula since the other disks are outside $2R$. Harnack on that circle and the maximum principle inside now give
$$
 v\le b_k\le C_D(k+1)\omega_i .
$$
This gives the first inequality of (5). The second follows from (4) by summing the convergent series with factors $16^{4k}(k+1)^\beta A^{-k\beta}2^{-l\beta}$.

## 3. From zero disks to the spherical integral

Write $h=2-t$. If $\beta=h/2$, the upper bound follows immediately from Hölder and $\int_{\mathbb C}(P^\#)^2\,dA\le\pi n$ by change of variables with multiplicity. Suppose then $\beta<h/2$.

For a nonconstant polynomial $Q$ of degree at most $n$ put
$$
 u=\frac1n\log\frac{|Q|}{2},\qquad M=1+\max_{|z|\le8}u^+ .
$$
First we show
$$
 \int_{\mathbb D\cap\{|Q|<2\}} |Q'|^h\,dA\lesssim_h (nM)^\beta .
 \tag{6}
$$
Use a Whitney decomposition of $\Omega=B(0,4)\cap\{|Q|<2\}$ into squares with disjoint interiors, diameter at most the distance to the complement and that distance at most four times the diameter. Retain squares $S$ meeting $\mathbb D$. Write $\ell$ for the side length and $x$ for the center of $S$. The squares above any fixed small side cutoff give a bounded contribution by area and Cauchy's estimate $|Q'|\lesssim1/\ell$. For the remaining squares take $C=32$ and
$$
 b_S=\max_{\overline B(x,C\ell)} u^+ .
$$
Take the side cutoff small enough throughout. We have
$$
 \int_S |Q'|^2\,dA\lesssim\min(1,n b_S).
$$
Indeed Cauchy's estimate gives the first bound. With a smooth cutoff equal to one on $S$, supported in the concentric $3/2$-dilate $S^*$ and of Laplacian bounded by $C'\ell^{-2}$, integrate $\Delta|Q|^2=4|Q'|^2$ by parts after subtracting $4$. This bounds the integral by
$$
 C'\ell^{-2}\int_{S^*}(4-|Q|^2)\,dA
 \lesssim n\ell^{-2}\int_{S^*}(-u)\,dA\lesssim n b_S.
$$
For the last inequality, take a nearest complement point to $S$, at which $|Q|=2$ since the square is small and near $\mathbb D$. The disk of radius $10\ell$ about that point contains $S^*$ and lies in $B(x,C\ell)$. The submean inequality there bounds the integral of $u^-$ by that of $u^+$. Hence
$$
 \int_S |Q'|^h\,dA\lesssim_h \ell^t\min(1,n b_S)^{h/2}.
$$

Apply (5) to $u^+(2z)/M$, centers $x/2$, radii $\ell/8$ and $D=4C$, decreasing the side cutoff if necessary. The zero disks lie within the rescaled squares. Thus for $0<s\le M$,
$$
 \sum_{b_S\ge s}\ell^t\lesssim_t(M/s)^\beta,
$$
by taking finite subfamilies. Summing first over $b_S\ge1/n$, then over $2^{-j-1}/n\le b_S<2^{-j}/n$, $j\ge0$, gives (6) since $\beta<h/2$.

We can remove $M$ in (6). Only large $M$ needs attention. Let $\nu=n^{-1}\sum_{Q(a)=0}\delta_a$ with multiplicities, so $\|\nu\|\le1$. Comparing a point of maximum in the definition of $M$ to any $z\in\mathbb D$ with $|Q(z)|<2$ gives
$$
 M-1\le\log 10+\int\log^+(1/|z-a|)\,d\nu(a),
$$
using $|w-a|\le9+|z-a|$ for $|w|\le8$. Put $d=e^{-M/2}$. At each such $z$ some $0<r\le d$ satisfies $\nu(B(z,r))\ge(r/d)^t$; otherwise the integral by layer cake is at most $M/2+1/t$, impossible for $M$ large depending on $t$. The disjoint selection lemma gives disjoint balls $B(z_i,r_i)$ from these with their fivefold enlargements covering the set. Thus $R_i=5r_i$ satisfy $\sum R_i^t\le 5^t d^t$. The polynomials $Q(z_i+R_i z)$ have their parameter in (6) at most $M$, since $1+8R_i\le8$. Scaling (6) back and adding gives an upper bound $C_h(nM)^\beta d^t\lesssim_h n^\beta$.

Finally split into shells $2^{j-1}\le|P|<2^j$, $j\in\mathbb Z$, and take $Q=2^{-j}P$. On this shell $P^\#\le4\,2^{-|j|}|Q'|$. The improved (6) and a geometric sum prove (1).

## 4. A submultiplicative probe with connected zero set

For $L\ge1$ define $H(L)$ as one plus the supremum of $\sum_i r_i^t$ for the following data:

* A compact connected set $K$ of diameter at least one and a subharmonic $0\le u\le1$ on $B(0,4)$ vanishing on $K\cap B(0,4)$;
* Finitely many interior-disjoint disks of radii $0<r_i\le1/100$ centered at $x_i\in K\cap\overline{\mathbb D}$, with
$$
 \max_{\overline B(x_i,10r_i)}u\ge1/L .
$$

We use the following uniform decay at such a point $x$ of $K$. For $0<R\le1/10$,
$$
 \max_{\overline B(x,cR)}u\le \tfrac14\max_{\overline B(x,R)}u
 \tag{7}
$$
with an absolute $c>0$. Here is a proof. Write $R=2d$ and choose a probability $\lambda$ on $K$ with $|a-x|$ uniformly distributed on $[d/4,d/2]$. Such a measure exists by connectedness, for instance by taking a weak limit of empirical measures with equally spaced radii. Then $\lambda(B(z,s))\le8s/d$, so the potential
$$
 V(z)=\int\log(d/|z-a|)\,d\lambda(a)
$$
is continuous and bounded above by an absolute constant $C_0$ by radial integration. It is nonpositive on $|z-x|=2d$ and bounded below by a positive constant on $\overline B(x,d/8)$. Comparison off $K$ with $(1-V/C_0)\max_{\overline B(x,2d)}u$ gives a fixed contraction from scale $2d$ to $d/8$; iterate a fixed number of times for (7).

Split the probes into classes $s\le\max_{\overline B(x_i,10r_i)}u<2s$, $s=2^j/L$, $j\ge0$. By (7), $(u-s/2)^+$ vanishes on $\overline B(x_i,c' r_i)$ for a fixed $0<c'<1$ and reaches at least $s/2$ in the test ball. Taking $D=10/c'$ and discarding the bounded number of $r_i>1/1000$ if necessary, this gives
$$
 H(L)\lesssim 1+\sum_{j\ge0:\,2^j\le L} X_D(2L/2^j)\lesssim_t L^\beta
 \tag{8}
$$
by (5).

The crucial scale inequality is
$$
 H(LM)\le C_t H(L)H(M)\qquad (L,M\ge1).
 \tag{9}
$$
Indeed, in data for $LM$, the probes already reaching $1/L$ cost at most $H(L)$. For each remaining probe choose $10r_i\le R_i\le1/10$ to be the first radius reaching $1/L$, or $1/10$ if there is no such radius up to this cap. The radial maximum is continuous for positive radii, by convexity in log radius. In each case $u\le1/L$ throughout $\overline B(x_i,R_i)$. Select disjoint open balls $B(x_i,R_i/10)$ in order of decreasing radius, assigning each rejected $j$ to an earlier selected $i$ with intersecting balls, and each selected index to itself. The selected balls whose larger test reached $1/L$ qualify for $H(L)$; those not reaching it have fixed radius and bounded count. Thus $\sum_{\rm selected}R_i^t\lesssim H(L)$.

Within a group assigned to $i$, we have $R_j\le R_i$ and $|x_j-x_i|\le R_i/5$. Rescale by $z\mapsto x_i+(R_i/4)z$, multiplying $u$ by $L$. This gives data for $H(M)$, including the rescaled continuum of diameter at least one and centers in $\mathbb D$, except that radii $4r_j/R_i>1/100$ must be omitted. These larger rescaled radii are all bounded by $4/10$ and number only $O(1)$ by area. Hence the group costs at most $C R_i^t H(M)$ before rescaling. This proves (9).

We next prove
$$
 \limsup_{L\to\infty}\frac{\log H(L)}{\log L}\ge\beta .
 \tag{10}
$$
Use a univalent map $\phi$ with a pole at zero as in §1. By similarity normalize the complementary continuum $K$ to have diameter one and lie in $\overline{\mathbb D}$. Its Green function $G_K(\phi(\zeta))=-\log|\zeta|$ extends continuously by zero to $K$: approaching the boundary forces $|\zeta|\to1$ by compactness. Its zero extension is subharmonic, and $u=G_K/C$ is admissible with fixed $C$ on $B(0,4)$, by compactness for each map (or uniformly by the logarithmic capacity lower bound from the radial probability in (7)).

Take an angular net $\zeta_i$ of mesh comparable to $s$ around $|\zeta|=1-s$, writing $y_i=\phi(\zeta_i)$ and $d_i=\operatorname{dist}(y_i,K)$. By Koebe's quarter and distortion theorems,
$$
 d_i\asymp s|\phi'(\zeta_i)|,\qquad
 \sum_i d_i^t\gtrsim_t s^{t-1}\int_0^{2\pi}|\phi'((1-s)e^{i\theta})|^t\,d\theta ,
$$
and the disks $B(y_i,c_1d_i)$ are disjoint for fixed small $c_1>0$. Indeed one applies the quarter theorem both on disjoint disks of radii comparable with $s$ about the $\zeta_i$ and to the inverse on $B(y_i,d_i)$; bounded local distortion along the mesh gives the integral comparison. Also $\max_i d_i\to0$ by compactness, since the image near $|\zeta|=1$ stays bounded and cannot accumulate inside the image domain.

For any $0<\epsilon<\beta$, choose the map and a sequence $s\downarrow0$ so that the last lower bound is $\gtrsim s^{-\beta+\epsilon}$. Discard $d_i<s^{3/t}$ at cost $O(s^2)$ and retain a dyadic class of the remaining $d_i$ losing at most a factor $O(\log(1/s))$. Shift centers to nearest points $x_i\in K$. Among the resulting $B(x_i,d_i)$ one can keep a fixed fraction disjoint, because all radii are comparable and the initial $B(y_i,c_1d_i)$ were disjoint. These probes qualify for $H(C/s)$ since $u(y_i)\ge s/C$. This proves (10).

For every fixed $L>1$, (9) and monotonicity give $H(N)\le C_t^{m-1}H(L)^m$ with $m=\lceil\log N/\log L\rceil$ for $N>1$. By (10) this forces $C_t H(L)\ge L^\beta$. Substitute (5) in (8). The contributions from $1$ and $L^\gamma$ are $o(L^\beta)$, since $\gamma>0$ and $\gamma<\beta$. By (4) the triple series after division by $L^\beta$ is dominated by a fixed summable series, with terms proportional to
$$
 2^{-j\beta}16^{4k}(k+1)^\beta A^{-k\beta}2^{-l\beta}.
$$
Thus the part outside a fixed finite set of indices costs less than half the lower bound for $H(L)$, uniformly in $L$. The finite part is at most $C'\mathcal P_t(C''L)$ by monotonicity. After rescaling $L$ and using a single disk for bounded $L$, we have proved
$$
 \boxed{\displaystyle\mathcal P_t(L)\asymp_t L^\beta\qquad (L\ge1).}
 \tag{11}
$$

## 5. Polynomial approximation at the threshold degree

Suppose $1\le t<2$ and set $a=t-1\ge0$. Take a disk family as in §1 with $\omega_i\ge1/L$, and prescribe
$$
 g(z)=(z-x_i)/r_i\quad (z\in D_i).
$$
For each $\epsilon>0$ there is a polynomial $P$ of degree $\le N=\lceil C_\epsilon L\rceil$ such that
$$
 \sum_i r_i^{t-2}\int_{D_i}|g-P|\,dA\le\epsilon\sum_i r_i^t.
 \tag{12}
$$
We prove this using the $L^1$ dual with the indicated area weights. Consider any complex measure $\nu$ supported on the disks with $|d\nu|\le r_i^{a-1}\,dA$ there and annihilating all polynomials of degree at most $N$. Let
$$
 F(z)=\int\frac{d\nu(\zeta)}{z-\zeta},
 \qquad M=\max_i r_i^{-a}\sup_{D_i}|F| .
$$
The transform is continuous by local integrability of the kernel and bounded densities for this fixed finite family. It is holomorphic outside the disks and $O(|z|^{-N-2})$ at infinity by the moment conditions. If $M=0$ the exterior transform vanishes. Otherwise, for each fixed $i$,
$$
 |F(z)|\le M|z-x_i|^a e^{-NG(z)}\qquad(z\notin\textstyle\bigcup_j D_j).
 \tag{13}
$$
Indeed on $\partial D_j$, $|z-x_i|\ge r_j$ by separation (equality for $j=i$), and $a\ge0$. Apply the maximum principle to $\log|F|-a\log|z-x_i|+NG$, tending to $-\infty$ at infinity.

On the circle of radius $2r_i$ about $x_i$, $G\gtrsim\omega_i$ by Harnack and the radial mean $\omega_i\log 2$. Thus the transform there is bounded by $2M r_i^a e^{-cN/L}$. The part of the transform from $D_i$ is $O(r_i^a)$ throughout the double disk by integration of the absolute kernel. All remaining terms are holomorphic there and so are bounded by their maximum on the double circle. This yields $M\le C+2Me^{-cN/L}$, hence $M\lesssim1$ for $C_\epsilon$ large. Integrate $F(z)(z-x_i)/r_i$ on each double circle and divide by $2\pi i$: by Cauchy's formula this gives $\int_{D_i}g\,d\nu$. Summing the bounds gives
$$
 \left|\int g\,d\nu\right|\lesssim e^{-cN/L}\sum_i r_i^{1+a}.
$$
This proves (12) by duality, with the constant chosen large enough.

On disks accounting for at least half the total $\sum r_i^t$, the mean area error is at most $2\epsilon/\pi$. In unit disk coordinates the holomorphic difference $P(x_i+r_i z)-z$ and its first derivative are therefore $O(\epsilon)$ on the half disk, by the mean inequality and Cauchy's formula. Fix $\epsilon$ sufficiently small. Then $|P|\le2$ and $|P'|\ge1/(2r_i)$ on the corresponding half disks. Their contributions to $\int(P^\#)^h\,dA$ are at least $c_h r_i^{2-h}=c_h r_i^t$ each. All disks are in $\overline B(0,2)$, so replacing $P(z)$ by $P(2z)$ loses only a factor $2^{-t}$. Consequently (11) yields
$$
 A_{\lceil C_\epsilon L\rceil,h}\gtrsim_h \mathcal P_t(L)\gtrsim_h L^\beta .
$$
Taking $L=n/C_\epsilon$ for sufficiently large integer $n$ and using $P(z)=z$ for bounded $n$ completes the lower bound. The argument in (13) uses the sign of $a$; for the matching lower bound when $1<h<2$, see [the separate conformal-circle proof](ALL-MOMENTS.md).
