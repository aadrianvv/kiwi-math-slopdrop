# Three rays for the zeros and 1-points of an entire function

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r406.md). This is not peer review or formal verification.

Research draft. We address the angle question of [Bergweiler, Eremenko and Hinkkanen, p. 5](https://arxiv.org/pdf/1509.03283#page=5) and [Eremenko's three-ray problem](https://www.math.purdue.edu/~eremenko/dvi/radial.pdf). Our functional equation has the sign in [Eremenko, *Entire functions, PT-symmetry and Voros's quantization scheme*, p. 3](https://www.math.purdue.edu/~eremenko/dvi/avila4.pdf#page=3). The uniqueness statement below is within the specified ray class, not for arbitrary entire solutions of a functional equation.

## 1. Statement

Suppose $g$ is transcendental entire, all its zeros lie on $[0,\infty)$, all its 1-points lie on $e^{\pm i\alpha}[0,\infty)$, $0<\alpha<\pi$, and both values are taken infinitely often.

**Theorem.** The possible angles are precisely
$$
 0<\alpha\le\pi/3,\qquad\text{and}\qquad \alpha=2\pi/5 .
$$
At $\alpha=2\pi/5$ the function is unique up to a positive dilation of its variable. It has no zero or 1-point at the origin, $g(0)=-(1+\sqrt5)/2$, and
$$
 g(\omega z)g(\omega^{-1}z)=1-g(z),\qquad \omega=e^{2\pi i/5}.
 \tag{1}
$$

The existence range is known: see [Eremenko, Theorem 1](https://www.math.purdue.edu/~eremenko/dvi/avila4.pdf) and [Bergweiler–Eremenko–Hinkkanen, Theorem 3](https://arxiv.org/pdf/1509.03283#page=3) with $m=3,4$ for the two endpoints. Their Theorem 2 already gives $\alpha<\pi/2$. We prove necessity in the remaining open interval and rigidity at its exceptional angle. Put
$$
 \pi/3<\alpha<\pi/2,\qquad
 \omega=e^{i\alpha},\quad
 \beta=\pi-\alpha,\quad
 \rho=\pi/(2\beta),\quad
 \gamma=\rho\alpha,\quad b=2\cos\gamma.
$$
Thus $3/4<\rho<1$, $\pi/4<\gamma<\pi/2$ and $\rho\pi=\pi/2+\gamma$.

## 2. A scaling limit

The order is $\rho$. Indeed [Edrei's theorem as quoted in Bergweiler–Eremenko–Hinkkanen, Theorem A](https://arxiv.org/pdf/1509.03283#page=2) gives finite order. Their [Theorem 4](https://arxiv.org/pdf/1509.03283#page=4) gives the order by the largest gap. Both 1-rays must be in the minimal system, since with just one the odd-sector boundaries required by that theorem could not both come from the same value. The largest gap is $2\beta$. In particular we have genus-zero products. Write $g=\kappa h$ with $h$ real entire and $|\kappa|=1$.

We give details on the scaling to avoid assuming normal type or completely regular growth. Use $z=re^{i\theta}$, $|\theta|\le\pi$, with angular coordinate centered at the **negative** ray of the original variable, i.e. evaluate at $-z$. Choose $R_j\to\infty$ among the positive zeros of $g$, and set $m_j=\log M(R_j,g)=\log|g(-R_j)|$. We use subharmonic limits of
$$
 u_j(z)=m_j^{-1}\log|g(-R_j z)|,\qquad
 v_j(z)=m_j^{-1}\log|1-g(-R_j z)|.
$$
These are locally bounded above, with limiting upper bounds $O(1+|z|)$, since the positive-root product and $\log(1+t x)\le t\log(1+x)$ for $x\ge0,t\ge1$ give $\log M(tR_j,g)\le t m_j+O(t)$ (up to the harmless factor at zero). Both values at $z=1$ tend to one. Use the standard subharmonic compactness argument of [Bergweiler–Eremenko–Hinkkanen, §2](https://arxiv.org/pdf/1509.03283#page=7): on subsequences we have $L^1_{\rm loc}$ limits $u,v$, with locally uniform convergence off the respective zero rays and zero, by harmonicity. These limits are subharmonic on the plane, satisfy $u^+=v^+$, and are not simultaneously negative at any point off the rays. These last properties follow immediately from the two quantities inside the logarithms.

In each open sector cut out by the rays, if one limit is positive somewhere, both agree there and hence throughout by harmonic continuation. They are then positive throughout by the minimum principle and exclusion of simultaneous negativity. Where neither is positive, one is identically zero. In our case $u=v>0$ for $|\theta|<\beta$ since $u(1)=v(1)=1$. In the complementary sector around the negative $z$-axis $v$ is harmonic including that axis, and $v(-1)=0$ by the choice of radii. Thus $v=0$ throughout that sector: if it were positive anywhere in either open half, the two limits would agree and be positive there, and on both halves by symmetry of $u$ and equality of positive parts, contradicting the minimum principle at $-1$.

Consequently $u$ vanishes on the rays $\theta=\pm\beta$ by continuity across them. A positive harmonic function on this sector, zero on its sides, bounded near zero, is a multiple of $r^\rho\cos(\rho\theta)$: map by $z^\rho$ to the right half-plane and use the positive harmonic representation (or odd reflection and the growth bound, since $1/\rho<2$). Harmonic continuation gives
$$
 u=r^\rho\cos(\rho\theta)\quad(|\theta|<\pi),\qquad
 v=\begin{cases}u&|\theta|<\beta,\\0&\beta<|\theta|\le\pi.\end{cases}
 \tag{2}
$$
Continuous formulas set the values on the remaining rays by subharmonicity and equality almost everywhere.

## 3. Factorization on the 1-rays

If $g$ is real take $B=1-g$ and $d=1$. If $g$ is not real take
$$
 B=(1-g)(1-g^*),\quad g^*(z)=\overline{g(\bar z)},\qquad d=2.
$$
In either case $B$ has reflected pairs of nonzero zeros, so
$$
 B(z)=C(\omega z)C(\omega^{-1}z),\qquad
 C(z)=z^{\nu/2} C_\star(z),\quad \nu=\operatorname{ord}_0 B,
 \tag{3}
$$
where $C_\star$ is a nonzero constant times the genus-zero product over their positive radii, one from each pair with multiplicities. For half-powers use arguments on the universal cover with opposite rotations by $\pm\alpha$. In the nonreal case $\nu=0$. The scaled logarithm of $B$ has limit $d v$ by (2).

For $C$ with the same scaling the logarithmic limit is
$$
 w=\frac{d}{b}\,r^\rho\cos(\rho\theta).
 \tag{4}
$$
Indeed use subharmonic compactness as before. The upper bounds are locally uniform with limiting growth $O(1+r)$: for each product factor use
$\log|1+t e^{i\alpha}|\ge c_\alpha\log(1+t)$ for $t\ge0$, where $c_\alpha>0$ since $\cos\alpha>0$, and (3) at negative arguments (the two factors have equal modulus there by reflection, up to their common constant). A collapse to $-\infty$ is impossible by (3). Any subsequential limit $w_*$ is harmonic off the negative ray, and
$$
 w_*(\omega z)+w_*(\omega^{-1}z)=d v(z).
$$
The function in (4), with angles folded to $[-\pi,\pi]$, satisfies the same relation, since $\cos(\rho\beta)=0$. Subtracting, the difference is harmonic across the negative ray away from zero: in the relation the two rotated cuts do not coincide. Its distributional Laplacian is thus supported at zero and is a signed measure, so the same relation makes it zero there too. The difference is entire harmonic with upper bound $O(1+r)$, hence affine; the relation and $\cos\alpha\ne0$ force it to vanish. This proves (4).

## 4. Two continuants and an angular bound

Use subscripts for rotation, $C_j(z)=C(\omega^j z)$ in this section (so the unshifted function is written just $C$). Throughout, limits of logarithms mean division by $m_j$ and evaluation at $-R_j z$ as in §2, with a further common subsequence whenever needed. For any nonzero entire function in use, polynomial factors at zero do not affect these limits, since $m_j/\log R_j\to\infty$. If the logarithms are locally bounded above, the limits cannot collapse to $-\infty$: remove the factor at zero and use the circular mean bound from below at zero. Their subharmonic limits have value at zero at least zero. This applies likewise to half-powers times entire functions by taking squares.

Write $A^\pm(z)=A(\omega^{\pm1} z)$. First form
$$
 J=\frac{h^+h^- -1}{C} .
 \tag{5}
$$
At a positive zero $x$ of $C$, one of the two values $h(\omega^{\pm1}x)$ is $\kappa^{-1}$ and the other $\kappa$, with the prescribed multiplicity by reflection. Thus the quotient is holomorphic away from zero. In the real case choose $\kappa=1$, $h=g$ and put
$$
 A_2=C_1 C_{-1}-1=-g,\qquad
 A_3=J=C_2 C C_{-2}-C_2-C_{-2}.
$$
In particular $A_3$ is $z^{\nu/2}$ times an entire function. In this case also set
$$
 A_4=C_3 C_1 C_{-1} C_{-3}-C_3 C_1-C_3 C_{-3}-C_{-1} C_{-3}+1 .
$$
It is entire. Direct multiplication gives
$$
 A_2^+A_2^-=1+C A_3,\qquad
 A_3^+A_3^-=1+A_2 A_4,\qquad
 A_4=C_3 A_3^- - A_2(\omega^{-2}z).
 \tag{6}
$$
These identities are a further iteration of the rotated products used in the cited work of Eremenko. In all cases $J$ cannot vanish identically since $h$ has zeros.

The scaled logarithms of $J$ are locally bounded above. For the nonreal quotient in (5), one can use the submean inequality on a fixed surrounding disk: the numerator has locally bounded normalized log from above, and the normalized log of the denominator is bounded in local $L^1$ by §3. The real-case expressions already have the bounds by their formulas. With $U$ a limit for $J$, we have
$$
 U(z)\le\max(0,u(\omega z)+u(\omega^{-1}z))-w(z).
 \tag{7}
$$
In the real case, if $A_4$ does not vanish identically, its corresponding limit $V$ satisfies
$$
 V(z)\le\max(0,U(\omega z)+U(\omega^{-1}z))-u(z).
 \tag{8}
$$
Indeed take the logarithmic inequalities from (5) and (6) in local $L^1$. They hold pointwise for the limits by averaging over shrinking disks; maxima of subharmonic functions and sums on moving the subtracted term to the left are subharmonic. In particular all these limits are bounded above by a constant times $r^\rho$.

We use the following elementary comparison. In a sector of opening $<\pi/\rho=2\beta$, if a subharmonic limit with this growth is bounded on both sides by a homogeneous harmonic function of degree $\rho$, it is bounded by that function inside. Subtract the harmonic function and use a positive harmonic barrier $\epsilon r^{\rho'}\cos(\rho'(\theta-\theta_0))$ with central angle $\theta_0$ and $\rho'>\rho$ sufficiently close; then let $\epsilon\downarrow0$. The vertex upper bound follows from the growth and the mean inequality.

For $|\theta|<\beta$, (7) reads
$$
 U\le (b-d/b)r^\rho\cos(\rho\theta).
 \tag{9}
$$
If $d=2$ this is strictly negative since $b^2<2$. Likewise for $d=1$ and $\alpha>2\pi/5$, since then $b^2<1$. The complementary sector has opening $2\alpha<2\beta$, so comparison with zero gives $U\le0$ everywhere, contradicting $U(0)\ge0$ and strict negativity somewhere. Thus $g$ is real and it remains to consider $\pi/3<\alpha\le2\pi/5$.

## 5. Strict improvement across the positive ray

Now $d=1$ and $1\le b^2<2$. Write $\widetilde U=b U$, $\widetilde V=b V$. Folding the angles in (7), we have
$$
 \frac{\widetilde U}{r^\rho}\le
 \begin{cases}
 (b^2-1)\cos(\rho\theta), &|\theta|\le\beta,\\
 -\cos(\rho\theta), &\beta\le|\theta|<\pi .
 \end{cases}
 \tag{10}
$$
In fact the sum of the shifted $u$ values is identically zero in the second range. This last bound can be **strictly improved at both $\theta=\pm 2\alpha$**. Choose
$$
 \pi-2\alpha<\delta<\alpha ,
$$
possible exactly because $\alpha>\pi/3$. Use sector comparison centered at $\pi$ with edges $\pi\pm\delta$. At angular distance $\eta<\delta$ from $\pi$ it gives
$$
 \frac{\widetilde U}{r^\rho}\le
 -\cos(\rho(\pi-\delta))\,\frac{\cos(\rho\eta)}{\cos(\rho\delta)}
 < -\cos(\rho(\pi-\eta)).
 \tag{11}
$$
The improvement is $\sin(\rho\pi)\cos(\rho\eta)(\tan(\rho\delta)-\tan(\rho\eta))>0$. Take $\eta=\pi-2\alpha$.

Suppose $A_4\not\equiv0$. At angle $\alpha$, (8), (10) and (11) now give
$$
 \frac{\widetilde V}{r^\rho}
 \ \le\ \max(0,\,b^2-1-\cos(2\gamma)-\epsilon)-b\cos\gamma
 \ <\ 0
$$
for some $\epsilon>0$, since $b^2-1-\cos(2\gamma)=b\cos\gamma>0$. The continuous bounds give the same strict negativity at angles $\pm(\alpha+\epsilon')$ for all sufficiently small $\epsilon'>0$. At angle zero the upper bound in (8) after multiplication by $b/r^\rho$ is
$$
 2(b^2-1)\cos\gamma-b=b(b^2-2)<0 .
$$
These three rays divide the plane into sectors each of opening $<2\beta$, including the exterior one since $2\pi-2\alpha-2\epsilon'<2\beta$. Comparison gives $\widetilde V\le0$ throughout, again impossible. Therefore $A_4\equiv0$.

By (6), $A_3^+A_3^-=1$. This first forces $\nu=0$, then $A_3$ to be zero-free, hence constant $\sigma=\pm1$ since its order is $<1$. For $\alpha<2\pi/5$ this is impossible: the first identity in (6) evaluated in direction $\theta=0$ gives $U(1)=b-1/b>0$, since the shifted $u$ sum is positive there and the normalized logarithms converge uniformly near that point away from the cuts. We conclude $\alpha=2\pi/5$. The last identity in (6) and $\omega^5=1$ give $C=\sigma A_2$. Inserting this into the first identity yields (1).

## 6. Uniqueness in the ray class

Equation (1) at zero gives the two roots of $g(0)^2=1-g(0)$. The positive one is impossible since $g(-x)$ would increase from a value in $(0,1)$ to infinity by the genus-zero product. Put
$$
 H=g/g(0)=\prod_n (1-z/x_n),\qquad
 \Theta(t)=\arg H(\omega^{-1}t)\quad (t>0),
$$
where we start with argument zero. This is the strictly increasing sum of the individual angles $\arg(1-\omega^{-1}t/x_n)$, each with positive derivative, and tends to infinity. At any zero $x>0$, (1) applied at $\omega x$ gives $g(\omega x)=1$. This 1-point is simple by strict positivity of the phase derivative, so $x$ is simple too by the same identity. Conversely, if $g(\omega x)$ is real positive, say $s$, then $g(x)=1-s^2$. If $s\ne1$ then $g(\omega^2 x)=1/(1+s)$, impossible since $\cos(2\alpha)<0$ gives $|g(\omega^2 x)|\ge|g(0)|>1$ by the product. Hence with zeros in increasing order,
$$
 \Theta(x_n)=(2n-1)\pi .
 \tag{12}
$$

At this exceptional angle the limits (2) hold as $R_j\to\infty$ with **no restriction**. Indeed for any subsequential limit the same sector argument applies. On the sector containing $-1$ the other possibility would be positivity of $v$ somewhere in an open half, hence positivity of $u=v$ on both halves by symmetry. Then $u=v$ almost everywhere on the plane, so the common limit is harmonic off zero (the two cuts are disjoint there), and is positive. Such a harmonic function on the punctured plane is constant, hence one by normalization. But (1) gives $v(z)=u(\omega z)+u(\omega^{-1}z)$, impossible for the constant one. Nor can $v$ be negative in either open half if it is nowhere positive there: this would force $u=0$ on an open set and hence on the slit plane, contradicting $u(1)=1$. Thus (2) follows in every case. In particular $|g(x)|\to0$ on the positive ray, by the upper limit inequality for subharmonic convergence at $\theta=\pi$.

On the sector $|\arg z|<\beta$, $\log|g(-z)|$ is harmonic with bounded boundary values: at the sides (1) gives $|g(\omega^{\pm1}x)|^2=1-g(x)>0$, tending to one. This harmonic function is bounded below throughout the sector: for fixed radius the product modulus decreases in $|\arg z|$, so the side bound suffices. Add a constant to make it positive. Under $z\mapsto z^\rho$ Poisson representation in the right half-plane, with bounded continuous boundary data and continuous extension at zero, therefore gives
$$
 \log|g(-z)|=c\,\operatorname{Re} z^\rho+O(1),\qquad c>0.
$$
Here $c$ cannot vanish since $|g(-x)|\to\infty$. The analytic logarithm of $H(-Rz)$, real for $z>0$, divided by $\log M(R,g)$ converges on compact subsets of the slit plane to $z^\rho$: its real parts converge by (2), and the imaginary constants are fixed. Thus $\Theta(t)\sim c t^\rho$, evaluating at angle $\beta$ which is interior to the slit plane. Consequently $x_n\sim((2n-1)\pi/c)^{1/\rho}$.

Normalize two candidate functions by a positive dilation to have the same $c$. Their ordered zero arrays $x_n,y_n$ then satisfy $x_n/y_n\to1$. If the supremum of this ratio exceeds one, it is attained at some index $k$, and $x_k/x_n\ge y_k/y_n$ for every $n$, strictly for some. Summing the increasing individual angles contradicts (12). Interchanging the arrays proves equality, and the product and common initial value give the asserted uniqueness. This last comparison is in the spirit of the Voros–Avila phase equations discussed in the cited work of Eremenko.

## Reviewed companion from the December campaign

Full read: functional equation and positive zeros imply 1-points exactly on rotations, so original ray uniqueness is already incumbent R406 §6. New refinement N(r)=Cr^(5/6)+O(1) with universal error 5/7: exact phase staircase and Mellin kernel P; signed remainder sums via uniform interval occupation, weighted contraction E e^(−ρX)=3/10; positive harmonic function after adding constant identified by Deny as A+B e^(−2ρs), negative-time boundedness removes B. Thus valid explicit zero-count bound, independent route to uniqueness. See [sibuya-pentagon-positive-zero-rigidity](supporting/sibuya-pentagon-positive-zero-rigidity.md).
