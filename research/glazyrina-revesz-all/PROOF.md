# Order-$n$ boundary oscillation on every compact convex domain

Research draft. This addresses [Glazyrina and Révész, Conjecture 1 (2015 preprint, p. 30)](https://arxiv.org/pdf/1512.08268#page=30), in the precise all-$q$ formulation of [their polygon paper, §5, Conjecture 1](https://arxiv.org/pdf/2407.18404#page=18). The latter gives the polygonal result; see also its Theorems D, F and H for the known sup-norm, general logarithmic-loss and local depth estimates. The proof below uses a limiting supporting face and a transfer of mass to the opposite branch near its endpoint. For a separate argument that also proves the absolute width-over-squared-diameter estimate of Conjecture 2, see [WIDTH.md](WIDTH.md).

## Theorem

Let $K\subset\mathbb C$ be compact and convex with nonempty interior, $\Gamma=\partial K$, and $q_0>0$. There is $c=c(K,q_0)>0$ such that for every $n\ge1$, every polynomial $p$ of **exact degree** $n$ with all roots in $K$, and every $q_0\le q\le\infty$,
$$
 \|p'\|_{L^q(\Gamma)}\ \ge\ c n \|p\|_{L^q(\Gamma)}
$$
for arc length, using the usual power functional also when $q<1$.

## 1. The limiting face

Normalize the diameter to one. It suffices to prove the assertion for finite $q$; the endpoint then follows by a limit. If false, there are monic polynomials and exponents with
$$
 \epsilon=\frac{\|p'\|_q}{n\|p\|_q}\longrightarrow 0 .
$$
We suppress sequence indices. Necessarily $n\to\infty$: at bounded degree pass to a subsequence of fixed degree, convergent root lists and $q$ tending to a limit in $[q_0,\infty]$; uniform convergence of the polynomials and derivatives gives strictly positive limiting norms, also for $q$ tending to infinity. Pass to weak probability limits
$$
 \mu_n=\frac1n\sum_{p(a)=0}\delta_a\longrightarrow\mu,\qquad
 \nu_n=\frac{|p|^q\,ds}{\|p\|_q^q}\longrightarrow\nu ,
$$
counting multiplicities. The sets
$$
 E_n=\{z\in\Gamma:p(z)\ne0,\ |p'(z)/p(z)|\le n\sqrt\epsilon\}
$$
satisfy $\nu_n(\Gamma\setminus E_n)\le\epsilon^{q/2}\to0$.

Fix $\zeta\in\operatorname{supp}\nu$. There are points of $E_n$ tending to $\zeta$ after subselection. For any inward unit supporting normal $N_z$ at $z\in E_n$,
$$
 0\le\int N_z\cdot(a-z)\,d\mu_n(a)
 \le\int\frac{N_z\cdot(a-z)}{|a-z|^2}\,d\mu_n(a)
 \le\sqrt\epsilon .
 \tag{1}
$$
Here the last inequality projects the logarithmic derivative, identifying the plane with $\mathbb C$. Taking a limiting normal $N$ shows that $\mu$ is carried by the face $K\cap L$ on the supporting line $L=\zeta+N^\perp$.

Put $U(z)=\int\log|z-a|\,d\mu(a)$. For each nondegenerate boundary arc $I$ we have
$$
 U(\zeta)\ \ge\ \fint_I U(w)\,ds(w) .
 \tag{2}
$$
Indeed, if $y_n\to\zeta$ in $\Gamma$, truncating the logarithm from below gives $\limsup n^{-1}\log |p(y_n)|\le U(\zeta)$. For every such fixed arc, the function $a\mapsto\fint_I\log|w-a|\,ds(w)$ is finite and continuous on $K$. This follows by truncation since
$$
 |\Gamma\cap B(a,r)|\le 2\pi r
 \tag{3}
$$
by perimeter monotonicity applied to the intersection of $K$ with a closed disk (or by an arbitrarily small enlargement). Thus Jensen gives
$$
 \liminf\frac{1}{n}\log\|p\|_q\ge\fint_I U(w)\,ds(w).
$$
If $U(\zeta)$ were less than this average, all $|p|$ on some fixed neighborhood of $\zeta$ would be exponentially smaller than $\|p\|_q$, so its $\nu_n$ mass would tend to zero, a contradiction. In particular $U(\zeta)>-\infty$.

No nontrivial inward perpendicular segment can start at $\zeta$: extending such a segment until it meets $\Gamma$ again gives a point at which every distance to the supporting face has strictly increased. There $U$ is continuous, so a short arc violates (2). In particular $\zeta$ is an endpoint of that face: at a relative interior point, taking a triangle with base in the face and third vertex in the interior gives such a perpendicular. The face has positive length because $\mu\ne\delta_\zeta$.

## 2. Opposing arcs

Use coordinates $\zeta=0$, $K\cap L=[0,b]$ on the real axis, $K$ above that axis. Then $K$ is in the first quadrant: a point with negative real part could be joined to $b$ to produce a positive imaginary point in $K$. In fact $K$ contains no positive imaginary point. The branch of $\Gamma$ other than the straight side approaches $0$ with limiting direction $e^{i\theta}$, where
$$
 \theta=\sup_{a\in K\setminus\{0\}} \arg a\in(0,\pi/2].
$$
Indeed any fixed direction strictly between $0$ and $\theta$ lies in a triangle with vertices $0,b,a$ with $\arg a$ larger; the whole open sector of sufficiently small radii between the positive real direction and that fixed direction lies in the interior of this triangle.

All inward supporting normals on that other branch tend to $(\sin\theta,-\cos\theta)$ as the point tends to $0$. For any limiting normal $N_*$ at $0$, testing the supporting inequality with $0$ before passing to the limit gives $N_*\cdot e^{i\theta}\le0$, while support at $0$ gives the reverse by taking limiting directions. The sign follows by testing with $b$. Since $\int\operatorname{Re}a\,d\mu(a)>0$, (1) shows that in a fixed small neighborhood this other branch contains **no** points of $E_n$ for all sufficiently large indices (otherwise take a diagonal sequence).

For every sufficiently small $x>0$ on the straight side, there is a portion $I_x$ of the other branch satisfying, with fixed positive constants,
$$
 |I_x|\asymp x,\qquad
 c_1x\le |w|\le C_1x,\qquad
 |w|^2-x^2\ge c_2x^2,\qquad x-\operatorname{Re}w\ge c_2x
 \quad(w\in I_x).
 \tag{4}
$$
Choose $1<c_1<C_1$ with $C_1\cos\theta<1$ and take the part of the other local branch in this closed annulus. The last two inequalities follow by the limiting direction. The lower length bound follows by continuity and the radial span, the upper by (3).

## 3. Logarithmic transfer

For $x\in E_n$ on this side sufficiently close to $0$, we claim
$$
 \fint_{I_x}\log\frac{|p(w)|}{|p(x)|}\,ds(w)\ge0 .
 \tag{5}
$$
All constants in the argument are fixed independently of $x,n,q$. For a root $a=u+iv$ write $d_a=|x-a|$ and $h_a=xv/d_a^2$. We have $0\le u,v\le1$ and
$$
 \frac{|w-a|^2}{d_a^2}
 =1+\frac{|w|^2-x^2+2(x-\operatorname{Re}w)u-2\operatorname{Im}(w)v}{d_a^2}
 \ \ge\ 1+c x-C h_a .
$$
Indeed $d_a^2\le x^2+u+v$, and (4) gives a positive contribution at least $c'(x^2+xu)$ in the numerator. If $C h_a\le1/2$, the log distance ratio is therefore at least $c' x-C'h_a$, with possibly adjusted constants. Otherwise $d_a\le 2C x$ because $v\le d_a$. By (3) and $|I_x|\gtrsim x$,
$$
 \fint_{I_x}\log^+\frac{d_a}{|w-a|}\,ds(w)
 \ \le\ \int_0^\infty\min(1,C''e^{-s})\,ds<\infty .
$$
As $h_a>1/(2C)$ in this case, we again get an average log distance ratio at least $c' x-C'h_a$, enlarging $C'$ if necessary. Summing, and using the vertical normal at $x$ in (1), gives
$$
 \fint_{I_x}\log\frac{|p(w)|}{|p(x)|}\,ds(w)
 \ge n x(c'-C'\sqrt\epsilon),
$$
which proves (5) eventually.

Jensen now gives $|p(x)|^q\le\fint_{I_x}|p(w)|^q\,ds(w)$. Integrate over $x\in E_n\cap(0,r)$ for fixed sufficiently small $r$. The right side integrated in $x$ is bounded by a fixed constant times the integral of $|p|^q$ over the other branch with $|w|\le C_1 r$: for each $w$ the kernel is bounded by $C/x$ and only $|w|/C_1\le x\le |w|/c_1$ occurs. Take $r$ small enough so that the latter branch portion is disjoint from $E_n$. After division by $\|p\|_q^q$, this proves $\nu_n(E_n\cap(0,r))\to0$. Since the other local branch and the complement of $E_n$ also have vanishing mass and singletons have zero $\nu_n$ mass, this contradicts $0\in\operatorname{supp}\nu$.

This proves the theorem.
