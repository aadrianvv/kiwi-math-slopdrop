# Sharp parameters for round self-similar Antoine necklaces

In [the 2007 Będlewo problem session, published 2009, Problem 9, p. 219](https://www.impan.pl/shop/media/volume_intro/bc84-0-003.pdf#page=3), Włodzimierz Kuperberg asks for the minimum number of similar links in an Antoine necklace, and for its Hausdorff dimension. For the minimum, [Kuperberg’s 2017 formulation](https://mathoverflow.net/questions/284323/a-perfectly-round-and-optimal-version-of-antoine-s-necklace) explicitly asks about congruent round links; in its comments Aaron Meyerowitz asks about 19 links and an incremental turn of \(10\pi/19\). We use the original **round, regular-center** model: the host is a standard solid torus, each child is a similar standard solid torus, its core center is a successive vertex of a regular polygon on the host core, the closed children are pairwise disjoint, and their neighboring cores are Hopf linked. Nonneighbors are unlinked. These are the simple-chain conditions in [Frolkina, Definitions 2.1–2.4 and quotation of Antoine, pp. 4–6](https://arxiv.org/pdf/2212.02372#page=4). The iterated attractor of such a round chain is an Antoine Cantor set; see also Frolkina §3 for the classical wildness fact. The broader problem with nonround links or arbitrary centers is not meant here.

**Results.** In this model the minimum is \(20\), allowing unequal similarity ratios and arbitrary core-plane orientations. In the alternating regular subclass (the odd core planes are horizontal, the even ones vertical and tangent to the host core), we determine the exact parameter region and hence the complete Hausdorff-dimension interval for each link count. In the larger class, write \(\Delta_N\) for the infimum of Hausdorff dimensions among \(N\)-link examples when these exist. For all sufficiently large integers \(N\), including odd \(N\), they exist and
\[
 \lim_{N\to\infty}(\Delta_N-1)\log N=\log\pi.
\]
Thus the infimum over all link counts is \(1\), not attained.

**Prior.** Rubinstein–Soper's [2001 REU report, §8 table, printed p. 146](https://sites.science.oregonstate.edu/math_reu/proceedings/REU_Proceedings/Proceedings2001/2001rubinstein-soper.pdf#page=19) already lists the \(N=20\), zero relative-twist parameter case computationally. Željko's [2005 publisher abstract](https://www.pphmj.com/abstract/799.htm) asserts a lower bound of at least 20 in a symmetric geometric model; we have not located its full text to compare how broadly its symmetry is defined. Frolkina [p. 7](https://arxiv.org/pdf/2212.02372#page=7) reports the Željko bound as strict \(N>20\) while also reporting the Rubinstein–Soper \(N=20\) example, and explicitly says that an exact parameter description seems unavailable. Our point is the exact alternating region, a short verified witness, an orientation-independent lower proof with possibly unequal scales, and the sharp first correction to dimension, not first construction of 20 links. Frolkina Theorems 2.7–2.8 prove existence for large even counts at fixed sufficiently thin aspect ratio and \(s\asymp 1/N\) under those constructions, without the optimized constant. [Rushing 1992](https://doi.org/10.1090/S0002-9947-1992-1162104-8) gives wild Antoine-type dimension-one examples in a different, non-self-similar model. [Das–Simmons–Urbański (2017)](https://doi.org/10.1016/j.aim.2016.12.034) prove the strict dimension lower bound \(>1\) for a broader dynamically defined class; we do not claim that threshold itself as new. Rubinstein–Soper §§5 and 7 already use cyclic tangential twisting; our all-count result optimizes the limiting scale constant.

## 1. Elementary bounds with no plane or equality restriction

Normalize the parent core radius to \(1\), write \(t\) for its tube radius, and write \(s_i\) for the radius of child core \(C_i\); its tube radius is \(ts_i\). All centers lie on the parent core. In the plane of \(C_i\), take a unit direction in the meridian plane at its center, choosing the sign with nonnegative outward radial component. The point a distance \(s_i(1+t)\) along this direction belongs to the child and is exactly this far from the parent core (its horizontal radius is \(1\) plus the outward displacement). Consequently
\[
 s_i\le s:=\frac{t}{1+t}.
\tag{1}
\]
Conversely any child satisfying (1) fits in the parent: its distance to its own center is at most \(s_i(1+t)\), so its distance to the parent core is at most \(t\).

Set \(q=\sin(\pi/N)\). Adjacent centers have distance \(2q\). Since adjacent cores are linked, each core intersects the interior of the plane disk spanned by the other. (A disjoint loop that misses a spanning disk has zero linking number.) The distance from a crossing point in disk \(j\) to its rim \(C_j\) is \(s_j\) minus its distance to center \(p_j\). Disjoint closed tubes require this clearance to exceed \(t(s_i+s_j)\). Using the triangle inequality from the centers through either crossing point, and using both crossing points to see that \(t<1/2\), gives
\[
 s<\tfrac13,\qquad 2q<(1-t)(s_i+s_j)\le 2\frac{t(1-t)}{1+t}.
\tag{2}
\]
The maximum of the last half expression over \(t>0\) is \(3-2\sqrt2\) at \(t=\sqrt2-1\). Since \(\sin(\pi/18)>3-2\sqrt2\), this excludes \(4\le N\le18\). This step uses neither symmetry of the child planes nor congruence.

## 2. An odd-cycle obstruction at 19

Suppose \(N=19\) and use now \(q=\sin(\pi/19)\), \(c=\cos(\pi/19)\). For a candidate adjacent pair write \(x=s_i,y=s_j\). Let \(n_i\) be a unit core-plane normal with nonnegative vertical component, and let \(e\) be the unit vector along the centers' chord. The squared distance from \(p_j\) to \(C_i\) is
\[
 4q^2+x^2-4qx\sqrt{1-(n_i\cdot e)^2}.
\]
The crossing in disk \(j\) lies within radius \((1-t)y-tx\) of \(p_j\). This radius is positive; replace \(y\) by the upper bound \(s\). Put \(B=(1-t)s\). Thus the square root on the left is bounded below by
\[
 {\cal M}_t(x):=
 \frac{4q^2-B^2}{4qx}+\frac{(1-t^2)x+2Bt}{4q}.
\tag{3}
\]
The bound applies to both incident chords at each center. The following convenient estimates, certified at the end of this section, suffice:
\[
 \begin{array}{ll}
 .24<s\le .26: & |n_i\cdot e|<.12,\\
 .26\le s<1/3: & |n_i\cdot e|<.128.
 \end{array}
\tag{4}
\]
Indeed (2) gives \(q<s(1-2s)/(1-s)\), ruling out \(s\le .24\) (the last function is increasing up to \(.24\)). Also
\[
 \begin{gathered}
 x,y\ge \frac{2q(1-s)}{1-2s}-s>.24,\qquad
 |x-y|<D(s):=2\left(s-\frac{q(1-s)}{1-2s}\right)<.025. 
 \end{gathered}
\tag{5}
\]
For the first bound, the function of \(s\) on the right before \(>.24\) is increasing for \(s\ge.24\) and is already \(>.24\) there. For the second, \(D(s)\le1-2\sqrt q-q<.025\), by differentiating.

Write \(p_i\) for the radial unit vector at the center and \(u_i\) for its counterclockwise unit tangent. The two outgoing unit chord directions are \(-q p_i\pm c u_i\). With \(\delta\) the corresponding upper bound from (4) we obtain
\[
 q|n_i\cdot p_i|+c|n_i\cdot u_i|\le\delta.
\tag{6}
\]
In particular the vertical component of \(n_i\) is positive, since \(\delta<q<c\). The 19-cycle has an adjacent pair whose radial components have the same sign (assign zeros either sign). For their chord \(e\), the perpendicular midplane has horizontal radial direction \(c p_i+q u_i=c p_j-q u_j\). From (6), if the two radial components are nonnegative, the projection of either normal onto that direction lies between \(-q\delta/c\) and \(c\delta/q\). For the upper bound use \(c/q\ge q/c\) on the two terms in (6). If the two radial components are nonpositive, reverse both bounds' signs instead. The projected normals, both pointing into the upper half-plane, have norm \(\ge\sqrt{1-\delta^2}\). Their angle gap is therefore at most
\[
 A(\delta)=\arcsin\!\frac{c\delta}{q\sqrt{1-\delta^2}}
      +\arcsin\!\frac{q\delta}{c\sqrt{1-\delta^2}}.
\tag{7}
\]

Each core meets this perpendicular midplane in two points. Relative to the chord midpoint their radii are \(r_x=\sqrt{x^2-q^2}\) and \(r_y=\sqrt{y^2-q^2}\). For each core these two angles are \(\theta_i\pm(\pi/2+\xi_i)\), where \(\theta_i\) is its projected normal angle and \(|\xi_i|\le\arcsin(q\delta/(r_x\sqrt{1-\delta^2}))\); the sign of \(\xi_i\) absorbs which side of the midplane the center is on. This follows by projecting the plane equation, whose offset from the chord midpoint is at most \(q\delta\). Taking the closer of the two same-sign pairings gives an angle gap at most \(\max(A(\delta),|\xi_i-\xi_j|)\), since \(\min(|a+b|,|a-b|)=\big||a|-|b|\big|\). The elementary bounds \(r_x,r_y>.174\) from (5) give \(|\xi_i-\xi_j|<.25\). Using \(.164594<q<.164595\), \(.986<c<.987\), formula (7) gives \(A(.12)<.814+.021<.84\) and \(A(.128)<.887+.022<.91\). These decimal inequalities, and the two bounds \(\sin(.42)<.408,\ \sin(.455)<.44\) below, follow directly from the alternating sine series; the bounds on \(q,c\) use \(3.1415926<\pi<3.1415927\).

Put \(w=(x+y)/2\), \(r_w=\sqrt{w^2-q^2}\). By concavity \(r_xr_y\le r_w^2\). The function \(x\mapsto r_x\) has derivative \(<1.38\) for \(x>.24\), so (5) bounds the difference of radii by \(1.38\cdot.025\). In the first range \(r_w>.174\), hence this difference is \(<2r_w\, .1\). In the second range, \(w>q/(1-t)\), \(t\ge .26/(1-.26)\) imply \(r_w>.193\); the difference is then \(<2r_w\, .09\). The two selected points consequently have squared distance divided by \(4r_w^2\) at most
\[
   .408^2+.1^2<.43^2,\quad\text{or}\quad .44^2+.09^2<.45^2,
\]
respectively, by the Euclidean chord formula and (7). But clearance of the closed tubes requires distance \(>t(x+y)=2tw\), and
\[
 \frac{tw}{r_w}\ \ge\ \frac{ts}{\sqrt{s^2-q^2}}
      =\frac{s^2}{(1-s)\sqrt{s^2-q^2}}
      > \begin{cases}.43& s>.24,\\ .45&s\ge .26.\end{cases}
\]
The displayed function is increasing on \([.24,1/3]\), because the sign of its derivative is that of \(s^2-q^2(2-s)>0\); test the two rational endpoints with \(q>.164594\). This contradiction excludes \(19\).

**Certificate for (4).** If \(s\le .31\), \(4q^2\ge 2s^2(1-t)=B^2+(1-t^2)s^2\). Indeed \(2s^2(1-2s)/(1-s)\) is increasing up to \(.31\), and there is less than \(4(.164594)^2\). Hence (3) decreases to its minimum at \(x=s\), where it equals \(q/s+s^2(1-2s)/(q(1-s)^2)\). For \(q_-=.164594,\ q_+=.164595\), positivity of
\[
 P_m(s)=q_-q_+(1-s)^2+s^3(1-2s)-m q_+s(1-s)^2
\]
implies \({\cal M}_t(x)>m\). In the respective intervals, use \(m=.993\) and \(m=.9918\). The following are rational lower bounds on \(10^6\) times **each** degree-four Bernstein coefficient of \(P_m\) on the indicated interval:
\[
 \begin{array}{c|c|r}
 m&\text{interval}&\text{lower bound}\\\hline
 .993&[.24,.26]&1\\
 .9918&[.26,.27]&2.9\\
 .9918&[.27,.28]&.5\\
 .9918&[.28,.30]&7\\
 .9918&[.30,.31]&77
 \end{array}
\]
For reproduction, if \(\sum_{j=0}^4 b_j z^j=P_m(a+(b-a)z)\), the \(i\)th coefficient is \(\sum_{j=0}^i b_j\binom{i}{j}/\binom4j\).

If \(s\ge .31\), (3) is at least \([\sqrt{(4q^2-B^2)(1-t^2)}+Bt]/(2q)\) by AM–GM. This exceeds \(m=.9918\) as follows (if \(2qm-Bt\le0\) this is immediate). After squaring the remaining inequality, it suffices to check the positivity on \([31/69,1/2]\) of
\[
 4q_+^2(1-m^2-t^2)(1+t)^2
  +4q_-m\,t^2(1-t)(1+t)-t^2(1-t)^2 .
\]
Here \(1-m^2-t^2<0\), and \(B=t(1-t)/(1+t)\). On that interval its five scaled Bernstein coefficients exceed \(1752\) by the same rational formula. Thus the two lower bounds on \({\cal M}_t(x)\) are valid. Taking \(\sqrt{1-{\cal M}_t(x)^2}\) in (3) gives (4).

## 3. Exact alternating region and a rational witness

Now \(N\ge6\) is even, all child radii are \(s\), and the odd circles are in the parent core plane; the even planes are vertical and meet the parent core plane in their center tangents. Set \(\theta=2\pi/N,\ k=\sin\theta,\ h=1-\cos\theta\). The following conditions are jointly necessary and sufficient:
\[
 s(1+t)\le t,\qquad s(1+t)<k,\qquad
 s-\sqrt{h^2+(k-s)^2}>2st .
\tag{8}
\]
Use a strict first inequality if the children are required to lie in the parent's interior. Containment was checked in (1). The odd circles are coplanar, so two nearest odd tubes are disjoint exactly when their center separation \(2k\) exceeds the sum \(2s(1+t)\) of their outer radii. Here if the core disks met (centers at distance \(\le2s\)), their equal rims would meet. The same strict inequality guarantees disjoint balls around all even-even pairs and all nonadjacent odd-even pairs, whose center separations are no smaller; it guarantees they are unlinked.

For an adjacent pair, use the even center's radial and tangent coordinates. The horizontal odd center is displaced by \((-h,-k)\) from the even one, choosing an orientation of the tangent. A point on the even circle has tangent-coordinate \(s b\), vertical-coordinate \(\pm s\sqrt{1-b^2}\) and radial-coordinate zero, where \(-1\le b\le1\). Its squared distance to the odd core is
\[
 h^2+k^2+2ksb+2s^2-2s\sqrt{h^2+(k+sb)^2}.
\]
Its derivative in \(b\) is at least \(2s(k-s)>0\) since \(s<k\). The minimum occurs at \(b=-1\), at distance \(\left|s-\sqrt{h^2+(k-s)^2}\right|\). The other even point in the odd disk's plane (at \(b=1\)) lies outside the disk. Thus the circles are Hopf linked precisely if \(b=-1\) lies inside it, which fixes the positive sign in (8). The circle crossing test gives a Hopf link here: two round circles in transverse planes with interlacing line intervals can be slid along the common line and their in-plane centers moved continuously onto the line while keeping the interval endpoints interlaced, then normalized to the usual Hopf pair. One explicit motion keeps each interval fixed while moving its center perpendicularly to the line and adjusting its circle radius by the Pythagorean formula. The strict clearance test then follows from the minimum just computed.

At \(N=20\), take \(s=47/200=.235,\ t=77/250=.308\). Then \(s(1+t)=.30738<\min(t,k)\). Since \(k\in(.309,.310)\), \(h<.049\), we have \(h^2+(k-s)^2<.049^2+.075^2<(.09024)^2\), and \(s(1-2t)=.09024\). These trigonometric bounds follow from the sine and cosine series at \(\pi/10\). This provides 20 strict child inclusions and proves the minimum with §§1–2.

For \(N\ge20\) even, write \(S=k/(1+k)\), and let \(s_*\) be the unique root in \((0,S)\) of
\[
 \Phi(s)=s-\frac{2s^2}{1-s}-\sqrt{h^2+(k-s)^2}=0.
\]
In (8) the least admissible \(t\) for a given \(s\) is \(s/(1-s)\), and strict increase of \(t\) makes the other inequalities harder (an arbitrarily small increase is available for an interior inclusion). Accordingly the exact scale interval is \((s_*,S)\). To check the root, for \(0\le s\le S\), the ratio \((k-s)/\sqrt{h^2+(k-s)^2}\) exceeds \(4/5\), since \((k-s)/h\ge(1+\cos\theta)/(1+k)>4/3\). The derivative of \(2s^2/(1-s)\) is \(4t_0+2t_0^2\) with \(t_0=s/(1-s)\le k<1/3\); hence \(\Phi'>0\). We have \(\Phi(0)<0\); \(\Phi(S)>0\) for \(N=20\) by the strict witness, and for all larger \(N\) because the sign is the sign of
\[
 1-2k-k\sqrt{1+\left(\frac{1+k}{1+\sqrt{1-k^2}}\right)^2},
\]
decreasing in \(k\). This proves the claimed exact region. The children have positive separation and their parent has nonempty interior. Thus the standard similarity-dimension theorem, e.g. [Hutchinson §5.3](https://doi.org/10.1512/iumj.1981.30.30055), gives the full attainable open interval
\[
   \left(\frac{\log N}{\log(1/s_*)},\ \frac{\log N}{\log(1/S)}\right)
\]
of alternating Hausdorff dimensions. For \(N=20\) the endpoints are about \(2.0428\) and \(2.0751\), respectively; the root formula, not these rounded values, specifies them.

## 4. Optimal dimension asymptotics, arbitrary orientations

The similarity dimension \(d_H\) solves \(\sum_i s_i^{d_H}=1\), by strong separation. Summing (2) gives \(\bar s=N^{-1}\sum_i s_i>q/(1-t)>q\). Since \(Nq>1\), this first implies \(d_H>1\); then Jensen gives \(d_H\ge\log N/\log(1/q)\). With \(Nq\to\pi\) this proves
\[
 \liminf_{N\to\infty}(\Delta_N-1)\log N\ge\log\pi.
\]
To match it, fix \(0<\varepsilon<1\), take \(s=(1+\varepsilon)\pi/N\) for every child and \(t=2s\) for the host. For large \(N\) containment is strict and nonadjacent circumscribed balls are disjoint because their center separations are at least \(2\sin(2\pi/N)>2s(1+t)\). Let plane \(i\) span the tangential unit vector at \(p_i\) and the vector \(\cos(\alpha_i)p_i+\sin(\alpha_i)e_z\), where \(\alpha_i=i\pi/2\) for even \(N\) and \(\alpha_i=i(\pi/2+\pi/(2N))\) for odd \(N\). These are cyclic plane prescriptions modulo \(\pi\); in particular the wraparound adjacent pair has the same relative phase. After subtracting one center and rescaling by \(1/s\), each adjacent pair is uniformly close (up to a rotation) to unit circles centered a distance \(2/(1+\varepsilon)\in(1,2)\) apart along the intersection line of their perpendicular planes. Uniformity follows because adjacent tangent frames differ by \(O(1/N)\), the chord approaches the common tangent, and rotation about that line normalizes the first plane, independently of \(\alpha_i\). The limiting circles are a disjoint Hopf link with positive clearance: one endpoint of either circle on the axis lies in the other disk, the other lies outside. Link type persists by small perturbation of this disjoint pair, and normalized tube radii \(t\) tend to zero. Thus these chains work for all sufficiently large \(N\). Their dimension is \(\log N/\log[N/((1+\varepsilon)\pi)]\); send \(\varepsilon\downarrow0\) to finish. No general minimum dimension at a fixed small \(N\) outside the alternating class is claimed.