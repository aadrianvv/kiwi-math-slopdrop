# The missing angles for entire functions with zeros and ones on three rays

Research companion to [the main proof](PROOF.md). This gives a relaxed-indicator and angular-curvature route to the same exclusion and exceptional-angle functional equation, with full radial growth normalization. The main note separately treats positive-dilation uniqueness within the ray class.

## 1. Statement

Write $L_j=\{t e^{ij\alpha}:t\ge0\}$, $j=0,\pm1$, with $0<\alpha<\pi/2$.

**Theorem.** There is a transcendental entire function $f$ with all zeros on $L_0$ and all $1$-points on $L_1\cup L_{-1}$ if and only if
$$
 \alpha\in(0,\pi/3]\ \cup\ \{2\pi/5\}.
$$
At $\alpha=2\pi/5$, every such $f$ is real on the real line and satisfies
$$
 f(\omega z) f(\omega^{-1}z)=1-f(z),\qquad \omega=e^{2\pi i/5}.    \tag{1}
$$

The exclusion answers [Eremenko's question, p. 1](https://www.math.purdue.edu/~eremenko/dvi/radial.pdf), “Do there exist such entire functions with $\alpha\in(\pi/3,\pi/2)\setminus\{2\pi/5\}$?” in the transcendental setting specified in [Bergweiler–Eremenko–Hinkkanen (BEH), p. 5](https://arxiv.org/pdf/1509.03283#page=5). The formulation with infinitely many zeros and $1$-points is equivalent here. Without the transcendental qualification, quadratics are immediate examples at every such angle: take $(z-a)(z-b)/(ab-y^2)$ with distinct $a,b>0$ and $y=(a+b)/(2\cos\alpha)$.

The existence direction was already known: [Eremenko, Theorem 1](https://arxiv.org/pdf/1510.02504#page=1) covers $(0,\pi/3]$, and [BEH, Theorem 3](https://arxiv.org/pdf/1509.03283#page=3) includes $2\pi/5$. Equation (1) uses the sign in [Eremenko, p. 3](https://arxiv.org/pdf/1510.02504#page=3), which records the known Stokes-multiplier example. The opposite sign displayed in the question sheet cannot hold for a real radial example at a positive zero. We do not assert uniqueness among unrestricted entire solutions of a functional equation.

We use the radial growth theory of BEH. The additional step is to iterate two entire-function identities and compare the angular curvatures of their upper indicators. It will not be necessary to assume completely regular growth of the auxiliary entire functions.

## 2. The growth profile

By [BEH, Theorems A, B and 4](https://arxiv.org/pdf/1509.03283#page=2), $f$ has finite order, and when both values are taken infinitely often both one-rays are needed and the order is
$$
 \rho=\pi/(2\pi-2\alpha)\in(1/2,1).
$$
Indeed, if just one of the two one-rays is needed, the two accumulation directions for zeros and ones contradict Theorem B. The largest gap in the three-ray configuration is $2\pi-2\alpha$. If one of the values were taken only finitely often, subtracting it would give a polynomial times $e^{Q}$ with a nonconstant polynomial $Q$ by finite-order factorization. Preimages of the other value would have limiting directions including an antipodal pair: along either sign of $n\to\pm\infty$ solve $Q(z)+\log P(z)=c+2\pi i n$, where $P$ is the polynomial factor and $e^c$ the nonzero target. For clarity, rescale $z=|n|^{1/\deg Q}u$ and use Rouché near each nonzero root of the leading monomial equated to $\pm2\pi i$, choosing the logarithm with bounded imaginary part there. The combined directions are equally spaced in number $2\deg Q$. This is impossible here.

Put
$$
 \theta=\rho\alpha,\qquad l=\pi\rho=\pi/2+\theta,\qquad
 k=2\cos\theta,\qquad
 p(t)=\sin(|t|-\theta)\quad(-l\le t\le l)
$$
and extend $p$ periodically with period $2l$. Note that
$$
 p(t+\theta)+p(t-\theta)=k p(t)^+ .                              \tag{2}
$$
The canonical product is $f(z)=c z^d\prod_j(1-z/x_j)$ with $x_j>0$, $c\ne0$. Put $L(R)=\log M(R,f)=\log |f(-R)|$, positive for large $R$. We record the convergence
$$
 \frac{\log|f(Rz)|}{L(R)}\longrightarrow U(z):=
 |z|^\rho p(\rho\arg z)=\Re(-z)^\rho,\qquad
 \frac{\log|1-f(Rz)|}{L(R)}\longrightarrow U(z)^+                 \tag{3}
$$
in $L^1_{\rm loc}$, with the real part taken using the principal branch off the positive ray. Also $L(sR)/L(R)\to s^\rho$ for each $s>0$.

Here are details of this specialization of the subharmonic argument of [BEH, §2](https://arxiv.org/pdf/1509.03283#page=6). The product gives $L(sR)=O_s(L(R))$ for fixed $s\ge1$ by $\log(1+st)\le s\log(1+t)$. On any sequence $R\to\infty$ the scaled logarithms are locally bounded above and, by subharmonic compactness, have joint subsequential limits $u,v$ in $L^1_{\rm loc}$; collapse to $-\infty$ is excluded by evaluation at $-1$. The limits are harmonic off the respective rays, with local uniform convergence there. We have $u(-1)=v(-1)=1$, $u$ is symmetric across the real line, $u^+=v^+$ and they cannot both be negative at a point of joint harmonicity. The last two facts follow by the triangle inequality and almost-everywhere convergence along a subsequence.

In the exterior sector $\alpha<\arg z<2\pi-\alpha$ the limits coincide by harmonic continuation from $-1$, so are positive. If $u$ is positive anywhere on a bounding ray away from zero, it is positive near that point and its reflection. Then $u=v$ on both halves of the inner sector by harmonic continuation separately, hence $u$ is harmonic through the positive ray as well (the functions agree almost everywhere there in a neighborhood, and $v$ is harmonic). Thus $u$ is nonnegative harmonic on the punctured plane, bounded near zero, and is constant one. Otherwise $u$ vanishes on both bounding rays. Its exterior restriction is then $U$: map the sector to the right half-plane by $(-z)^\rho$ and use the positive harmonic representation, with zero continuous boundary data away from the origin and boundedness near the origin. Only a multiple of the real part remains, fixed by $u(-1)=1$. Harmonic continuation determines $u$ throughout the slit plane, and $v=0$ on the inner sector since $u<0$ there.

The possible limit values for the continuous function $L(2R)/L(R)$ are now $1,2^\rho$. Its limit set is connected, and limit one would give order zero by iteration on dyadic radii. Thus the constant profile is excluded. Evaluation at $-s$ proves the scaling law and we obtain (3).

## 3. Rotated products and upper indicators

Work in the lifted variable $\zeta$ with $z=\zeta^2$ so that a zero of $1-f$ at the origin, even of odd multiplicity, causes no difficulty. Write
$$
 F(\zeta)=f(\zeta^2),\qquad G_j(\zeta)=G(e^{ij\alpha/2}\zeta),
 \qquad N(r)=L(r^2)/k .
$$
A superscript $\#$ denotes conjugation of the coefficients. Set
$$
 P_*(\zeta)=|\zeta|^{2\rho} p(2\rho\arg\zeta).
$$
After division by $N(r)$ the logarithm of $|F(r\zeta)|$ tends to $kP_*$, that of $|1-F(r\zeta)|$ to $kP_*^+$. This follows from (3) off zero and subharmonic compactness at zero. In what follows a **profile** is such a limit of scaled logarithms in $L^1_{\rm loc}$, possibly along a subsequence.

We explain a useful factorization observation. Suppose $A$ is a nonzero even or odd entire function with only real zeros, with $\log M(r,A)=O(N(r))$ and
$$
 A_1 A_{-1}=C(1-F)\quad\text{or}\quad
 A_1 A_{-1}=C(1-F)(1-F^\#),\qquad C\ne0 .
$$
Then its unique profile is $P_*$ in the first case and $2P_*$ in the second. Indeed, for each subsequential profile $V$, the sum of its rotations is $kP_*^+$ or $2kP_*^+$ by the factorization. These are the sums for the proposed profiles by (2). Since the Laplacian of $V$ is supported on the real line and its two rotated supports are disjoint except at zero, the same equation for Laplacians determines the whole Laplacian, including any atom at zero. Thus the difference from the proposed profile is entire harmonic. It is bounded above by $O(1+|\zeta|^{2\rho})$ by the scaling law and the growth bound, and is even. Since $2\rho<2$, it is constant by harmonic estimates, and its rotated sum is zero. This proves the observation.

We will apply it to genus-zero products over the positive radii $y$ of $1$-points, in factors $1-\zeta^2/y$, with a constant and possibly a power of $\zeta$. These products have the asserted growth since
$$
 |1+t e^{i\alpha}|\ge 1+t\cos\alpha\ge(1+t)^{\cos\alpha}\quad(t\ge0);
$$
apply this in the product for $1-f$ at $-r^2$. Polynomial factors contribute $O(\log r)=o(N(r))$.

For any nonzero entire $G$ with $\log M(r,G)=O(N(r))$, set
$$
 \mathcal H_G(\zeta)=
 \limsup_{\substack{r\to\infty\\ \zeta'\to\zeta}}
 \frac{\log|G(r\zeta')|}{N(r)}.
$$
It is subharmonic and homogeneous of degree $2\rho$. Indeed it is upper semicontinuous, the submean inequality follows by reverse Fatou on disks with the locally uniform upper bound, and homogeneity follows from the scaling law. Its value at zero is zero, by scaling the upper bound on arbitrarily small disks and testing at any fixed nonzero value of $G$. Every subsequential profile is at most $\mathcal H_G$, and at each given point equality is attained by some profile: take a sequence realizing the upper limit, pass to a subsequence of the scaled functions converging in $L^1_{\rm loc}$, and use the submean inequality on successively smaller disks. Here subharmonic compactness applies as before, since testing $G$ at a fixed point excludes collapse.

For even or odd $G$ write $\mathcal H_G=|\zeta|^{2\rho} h_G(t)$, $t=2\rho\arg\zeta$, so $h_G$ has period $2l$. The elementary angular subharmonicity condition is
$$
 h_G''+h_G\ge0                                                     \tag{4}
$$
in the sense of measures, by taking the Laplacian in polar coordinates. In particular the angular function is continuous with one-sided derivatives (solve the distributional ODE against the measure locally). It lies below the sine interpolant between any two values at distance less than $\pi$. When $G^\#$ is a unimodular multiple of $G$, the angular function is even.

We will use the upper bound $\mathcal H_{GH}\le\mathcal H_G+\mathcal H_H$, with equality at a point if all profiles of one factor agree there. This follows by taking joint profiles with one maximizing the other factor at the point. Likewise $\mathcal H_{1-G}\le\max(0,\mathcal H_G)$, with equality if $\mathcal H_G>0$ by the reverse inequality. On an open set where every profile of $G$ equals the same strictly positive continuous function, every profile of $1-G$ also equals it: take a subsequence with almost-everywhere convergence and use the triangle inequality. These rules avoid any regular-growth assumption on differences of entire functions.

## 4. Reality and the first auxiliary function

From now on suppose $\alpha>\pi/3$. Thus $\pi/4<\theta<\pi/2$ and $0<k<\sqrt2$.

First $c$ in the product for $f$ must be real. Otherwise $F^\#=\kappa F$ with $\kappa=\bar c/c\ne1$. In this case $f(0)\ne1$, and conjugate nonzero points cannot both be $1$-points. Let $A$ be the product of $1-\zeta^2/y$ over **all** $1$-point radii, with multiplicities. Factoring $(1-F)(1-F^\#)$ as in §3 gives $A$ the unique profile $2P_*$. The function
$$
 J=\frac{1-\kappa F_1 F_{-1}}{A}
$$
is entire. Indeed at a real $\zeta$ over such a radius one of $F_1,F_{-1}$ equals $1$ and the other equals $1/\kappa$, with the corresponding multiplicities by reflection. The numerator is not identically zero since $F$ has zeros. This quotient also has the required growth: the circular mean of $\log^+(1/|A|)$ is bounded by $\log^+M(r,A)+O(1)$ by Jensen, and the circular mean of $\log^+|J|$ at $2r$ bounds $\log M(r,J)$ up to a factor three by Poisson.

By (2) the product $\kappa F_1 F_{-1}$ has profile $k^2 P_*^+$. On the exterior angles $\theta<|t|\le l$ this is positive, so
$$
 h_J(t)=(k^2-2)p(t)<0.
$$
It is zero at $\pm\theta$ by continuity and nonpositive between them by (4), since $2\theta<\pi$. This is impossible: a subharmonic function bounded above by zero on the plane and equal to zero at the origin is constant. This proves reality.

Now $1$-points occur in conjugate pairs away from zero. Write
$$
 P(\zeta)=C_0\zeta^n\prod_y(1-\zeta^2/y),\qquad
 1-F=P_1P_{-1},                                                    \tag{5}
$$
where the radii are taken from one ray only with multiplicities, $n=\operatorname{ord}_0(1-f)$, and $C_0^2$ is the nonzero real constant in the product for $1-f$. Thus $P^\#=\pm P$, and $P$ has unique profile $P_*$. The lift in (5) works also when $f(0)=1$.

Form the two entire functions
$$
 Q=P_2+P_{-2}-P P_2 P_{-2},\qquad
 S=1-P_1P_3-P_{-1}P_{-3}-F P_3P_{-3}.
$$
Then
$$
 1-F_1F_{-1}=P Q,\qquad 1-Q_1Q_{-1}=F S.                          \tag{6}
$$
Indeed $Q_1=P_{-1}+F P_3$, and similarly for $Q_{-1}$. The functions have the required growth. $Q$ has the parity of $P$ and $Q^\#=\pm Q$, while $S$ is even and real. Also $Q\not\equiv0$ since $F$ has zeros.

Put $q=k^2-1$ and $v=h_Q$. The first equation of (6) implies that on the exterior angles $\theta<|t|\le l$,
$$
 v(t)=q\,p(t),                                                     \tag{7}
$$
and **all profiles** of $Q$ agree there, since both $P$ and $F_1F_{-1}$ have unique profiles and the latter's is strictly positive there. If $q<0$, this gives the same contradiction as for $J$. If $q=0$, (4) gives $v\le0$ everywhere, hence $v=0$. We treat this last possibility in §6.

## 5. The angular curvature obstruction

Suppose $1<k<\sqrt2$, so $0<q<1$. Then $S$ cannot be identically zero: near $t=l$ both shifted profiles of $Q$ are strictly positive, so $Q_1Q_{-1}$ cannot be constant. Write $h=h_S$. By the second equation of (6) and the unique profile of $F$,
$$
 h(t)+k p(t)\le\max\{0,v(t+\theta)+v(t-\theta)\}.                  \tag{8}
$$
There is equality if the sum is positive and one of the shifted arguments lies strictly in the exterior, by (7) and the profile rules of §3.

On $0\le t\le\theta$ put $d(t)=v(t)-q p(t)$, and let $\mu$ be the restriction of the nonnegative measure $v''+v$ to $(0,\theta]$, **including** any atom at $\theta$. Since $p(t)=\sin(t-\theta)$ on $[0,l]$ and $d$ extends by zero to the right of $\theta$, integration of the ODE gives
$$
 d(t)=\int_{(t,\theta]}\sin(s-t)\,d\mu(s),\qquad
 \int_{(0,\theta]}\cos s\,d\mu(s)\le q\cos\theta .                  \tag{9}
$$
The inequality follows by taking the right derivative at zero and using $v'(0+)\ge0$ by evenness and (4).

If $\mu=0$ then $v=q p$ everywhere. Equations (2) and (8) give $h(t)\le k(q-1)p(t)<0$ on the exterior, again impossible by (4) and the maximum principle. Thus let $a\in(0,\theta]$ be the supremum of the support of $\mu$, and $b=\theta-a$. By (9), $d$ is strictly positive for $0\le t<a$ and zero for $a\le t\le\theta$. For $b<t<\theta$ we have
$$
 v(t+\theta)+v(t-\theta)=d(\theta-t)>0,
$$
as $t+\theta$ is exterior and the two sine terms cancel. Therefore (8) is an equality and
$$
 h(t)=k\sin(\theta-t)+d(\theta-t)\qquad(b<t<\theta).
$$
In particular $h(b)=k\sin a$ and $h'(b+)=-k\cos a+\mu(\{a\})$ by (9), even if $b=0$.

For an even angular function satisfying (4),
$$
 h'(b+)\cos b+h(b)\sin b\ge0\qquad(0\le b<\pi/2).
$$
Indeed at zero this is the nonnegative right derivative, and the derivative of the expression as a distribution is $\cos b\,(h''+h)$. Substitution yields
$$
 \mu(\{a\})\cos b\ge k\cos\theta.
$$
But then (9) gives
$$
 q\cos\theta\ge \mu(\{a\})\cos a
 \ge k\cos\theta\,\frac{\cos a}{\cos b}
 \ge k\cos^2\theta .
$$
This requires $k^2-1=q\ge k^2/2$, a contradiction.

## 6. The exceptional angle

The only remaining possibility with $\alpha>\pi/3$ is $k=1$, i.e. $\theta=\pi/3$ and $\alpha=2\pi/5$. Here $v=0$ as noted after (7). If $S$ were not identically zero, (8) would give $h_S\le -p$ on the exterior and hence the same maximum-principle contradiction. Thus $Q_1 Q_{-1}=1$. This implies $Q(e^{i\alpha}\zeta)=1/Q(\zeta)$; the rotation has odd order five, so $Q$ is constant $1$ or $-1$.

Replace $P$ by $-P$ if needed so that $Q=1$. In particular $P$ is even by parity, so $P_{j+5}=P_j$. From $1=Q_1=P_{-1}+F P_3$ and $F_{-1}=1-P P_{-2}$ we get, with $D=P-F$,
$$
 D_{-1}=D P_{-2},\qquad D_1=D P_2
$$
where the second identity follows in the same way from $Q_{-1}=1$. Hence $D=D_1P_{-1}=D P_2P_{-1}$. As $P$ has zeros, $D\equiv0$. Equation (5) now gives (1) in the original variable, completing the proof.
