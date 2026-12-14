# A modulus-independent bound for the unitarizable Heun parameters

Research draft. The estimate is explicit and very large. The main point is that no separation of the prescribed singularities is required.

## 1. Statement and scope

Consider
$$
 y''+\left(\sum_{j=0}^2\frac{1-\alpha_j}{z-a_j}\right)y'
       +\frac{Az-q}{(z-a_0)(z-a_1)(z-a_2)}\,y=0,
$$
where the $a_j$ are distinct complex numbers, $\alpha_j>0$, and the exponents at infinity are real with product $A$ and sum $2-\sum_{j=0}^2\alpha_j$. Write $\alpha_3$ for their absolute difference. The accessory parameter $q$ is allowed to be complex.

**Theorem.** Put
$$
 K=1+\left\lceil\sum_{j=0}^3|\alpha_j^2-1/4|\right\rceil,\qquad
 B=10^8 K,\qquad m=2^{B^4},\qquad T_*=2^{m^6}.
$$
The number of distinct $q$ for which the projective monodromy is conjugate into $\mathrm{PSU}(2)$ is at most $T_*^{100}$.

This addresses the upper-estimate question in [Eremenko, *Accessory parameter of the Heun equation*](https://www.math.purdue.edu/~eremenko/dvi/heun.pdf), including the real case. Indeed $\alpha_3^2=(2-\sum_{j=0}^2\alpha_j)^2-4A$, so the bound involves only the data specified in the last two lines of that question. It is not a criterion for nonemptiness or an exact count. We count equations, not different metrics with the same equation. Finiteness for fixed data is due to [Eremenko, Theorem 1](https://arxiv.org/pdf/1905.02537#page=3); the elliptic form and the use of two monodromy traces are from that paper. For much broader finiteness results see [Tan, in particular Corollary 5.7](https://arxiv.org/pdf/2610.17116), which treats uniform counting on compact subsets of smooth marked families. For sharper results in special cases see for instance [Chen–Lin on integral Lamé equations](https://arxiv.org/pdf/2610.07830). For closely related period-trace asymptotics and a spectral lattice, see [Darrow–Chen–Zitzewitz, Theorem V.1, Lemmas V.2–3 and Corollary V.5](https://arxiv.org/pdf/2412.07932v4#page=24); the form preserved at the large Heun eigenvalues in their corollary is indefinite. The lattices in §3 below instead count auxiliary intersections of complexified trace tests, not Heun eigenvalues. Here the same numerical bound for the compact-group problem works all the way out the cusp in the four-point moduli space.

We prove the bound using only two trace tests. For bounded moduli we complexify their simultaneous reality and deform to the lattice of intersections of two pairs of families of lines. For long tori we parametrize by the short-period trace. The long trace then gives an exponential sum with a controlled nonzero leading coefficient, including at the branch points of the short-period parametrization.

## 2. Two periods and preliminary bounds

Use the double cover branched at the four singularities and periods $1,\tau=\theta+iT$ in a standard fundamental domain, so $|\theta|\le1/2$ and $T\ge\sqrt3/2$. In elliptic normal form the equation is
$$
 Y''(z)=(V(z)-w^2)Y(z),\quad
 V(z)=\sum_{\nu\in\mathbb Z} U_{\nu\bmod 2}(z-\nu\tau/2),\qquad
 U_j(z)=\pi^2\left(\frac{k_{j0}}{\sin^2\pi z}+
                          \frac{k_{j1}}{\cos^2\pi z}\right).        \tag{1}
$$
Here the four real coefficients $k_{jl}$ are a permutation of $\alpha_j^2-1/4$ and $w^2$ is a nonsingular affine function of $q$. Indeed, see [Eremenko (1)–(2)](https://arxiv.org/pdf/1905.02537#page=2): the exponent differences double at the branch points, and the spectral coefficient becomes constant since the squared derivative of the covering is proportional to the cubic in the denominator. The row sum in (1) is elliptic and differs from the sum of the corresponding shifted Weierstrass functions only by a constant, by the principal parts. Projective unitarity implies that the determinant-one transfers around all period loops have trace in $[-2,2]$, by restriction of the projective monodromy and the two lifts of each rotation.

We choose
$$
 \omega_1=1,\qquad \omega_2=\tau+2=2\beta+iT,\qquad
 3/4\le\beta=1+\theta/2\le5/4 .
$$
Let $H(w)$ be the horizontal trace at height $T/4$, and $J(w)$ the trace along a straight period $\omega_2$ through $1/4$. These are even entire functions. Neither test asserts sufficiency. The tilt by 2 is important: the periods are neither parallel nor orthogonal, and both rows on the second path are crossed at offset $1/4$ modulo one.

Here and below bounds for matrices use the Euclidean operator norm. Along either straight path,
$$
 \int |V(z)|\,|dz|\le10^4 K,\quad
 \int_{\text{horizontal}} |V(z)|\,|dz|\le10^4 K e^{-3T/2}.         \tag{2}
$$
Indeed at vertical distance $d$ from a row its contribution is bounded by $2000K e^{-6d}$ if $d\ge1/32$, using $|\sin\pi(x+id)|^2=\sin^2\pi x+\sinh^2\pi d$ and similarly for cosine. For $d<1/32$ on the tilted path the horizontal distance from the nearest pole in that row is at least $1/8$, since the slope in horizontal distance per unit height is less than 3. The same bound follows. On a full vertical period the integral of $\sum_\nu e^{-6|y-\nu T/2|}$ is $2/3$; arc length introduces a factor less than 4. At the halfway heights use $2e^{-3T/2}/(1-e^{-3T})$.

Write $\chi_j=H,J$ respectively. For $|w|\ge1$,
$$
 |\chi_j(w)-2\cos(\omega_j w)|
 \le 2e^{|\Im(\omega_j w)|}\left(e^{10^4K/|w|}-1\right).            \tag{3}
$$
In the state $(Y,Y'/w)$ free transfer through $z$ is a complex rotation of norm $e^{|\Im(wz)|}$, and the perturbing matrix has norm $|V|/|w|$. Iterate the integral equation: on ordered pieces of a straight path the free exponential factors multiply to the same bound as on the full segment. This proves (3), including near the oscillatory directions. For $|w|<1$ the state $(Y,Y')$ gives $|\chi_j|\le 2\exp(|\omega_j|+10^4K)$ directly. A candidate with $|w|\ge B$ must have $|\Im(\omega_jw)|<2$ for both $j$ by (3) and $|\cos z|\ge\sinh|\Im z|$. This implies $T|\Re w|<7$, a contradiction. Thus
$$
 |w|<B.                                                          \tag{4}
$$

## 3. Bounded $T$: a quantitative intersection count

Suppose $T\le T_*$. Put $\Gamma=2T_*$ and $R=\Gamma^{20}$. For $0\le t\le1$ interpolate
$$
 C_j(w)=2\cos(\omega_j w)+t(\chi_j(w)-2\cos(\omega_j w)).
$$
Use $f^\#(v)=\overline{f(\bar v)}$. In $\mathbb C^2$ consider the two holomorphic equations
$$
 C_j(w)-C_j^\#(v)=0,\qquad j=1,2.                                \tag{5}
$$
At $t=1$ every candidate gives a solution $(w,\bar w)$.

Use the maximum norm. At a common zero of norm at least $R$, both coordinates have modulus at least $\Gamma^{18}$. In fact the larger coordinate, say of size $L$, has one of the two absolute imaginary projections at least $L/6$ (use the conjugate periods for $v$). Its corresponding trace has modulus at least $\tfrac12 e^{L/6}$ by (3). The other coordinate of size $l$ has traces bounded by $2\exp(10^4K+\Gamma(1+l))$, which forces $l\ge L/(20\Gamma)$.

Set $z=\omega_j w,\ z'=\bar\omega_j v$. By (3),
$$
 |\cos z-\cos z'|\le\Gamma^{-15}e^{\max(|\Im z|,|\Im z'|)} .
$$
Factor the difference into two sines. The elementary bound
$$
 |\sin(u/2)|\ge\tfrac1{10} e^{|\Im u|/2}
                   \min(1,\operatorname{dist}(u,2\pi\mathbb Z))
$$
follows by considering $|\Im u|\le1$ and its complement. Since $|\Im(z+z')|+|\Im(z-z')|=2\max(|\Im z|,|\Im z'|)$, one of $z\pm z'$ is within $\Gamma^{-6}$ of $2\pi\mathbb Z$. Thus our point is within $1/(100\Gamma)$ of one of the four discrete lattices
$$
 w+\epsilon v=2\pi n,\qquad
 \omega_2 w+\delta\bar\omega_2 v=2\pi l,
 \qquad \epsilon,\delta\in\{1,-1\},\quad n,l\in\mathbb Z.           \tag{6}
$$
Indeed the two possible absolute determinants are $2T$ and $4\beta$, both greater than one, so the inverse norm is at most $2\Gamma$.

Within each lattice distinct points are separated by at least $\pi/\Gamma$. Take open balls of radius $1/(50\Gamma)$ about all their points. A connected cluster contains at most four distinct centers: otherwise a connected group of five has two centers of the same lattice at distance at most $8/(50\Gamma)$. Let $\mathcal O$ be the union of the open ball of radius $2R$ about zero and all clusters meeting it. It lies in the ball of radius $3R$, and no solution of (5), for any $t$, lies on its boundary. Indeed every solution there would be in one of the smaller balls just proved sufficient, and a cluster containing such a point is either included or disjoint from the open set.

The holomorphic zero count in $\mathcal O$ with multiplicity is constant by homotopy invariance of degree. For clarity, every zero set in this domain is compact and hence finite, since a compact analytic subset of $\mathbb C^2$ is finite; all isolated complex zeros have positive local degree. At $t=0$ the equations factor into sines as above and all intersections are (6). Each contributes at most four by the two factorizations and transversality of each pair of linear factors (or perturb each sine factor by a small translation). The indices $n,l$ of a point of norm $<3R$ satisfy $|n|,|l|<2\Gamma R$. Hence the count is at most $16(4\Gamma R+1)^2<\Gamma^{50}<T_*^{100}$, as required by (4).

## 4. Long tori: transfer through the two rows

In the rest of the proof $T>T_*$. The following constants leave considerable slack:
$$
 b=1/100,\qquad r=10^{-5},\qquad M=2^{B^3}.
$$
Throughout this range $M^{100}(1+T)^{100}<e^{T/10^6}$. The short trace satisfies
$$
 H(w)=2\cos w+O_1(e^{-T})\qquad(|w|\le3B),                        \tag{7}
$$
where $O_1(E)$ denotes an error of absolute value at most $E$. Indeed use (2) in the unscaled state, with free norm bounded by $e^{1+9B^2}$ per unit length.

We prove two forms of the long-trace estimate. There are functions $B_0,B_1$, holomorphic in $\Re w>0$, real on the positive real line, with
$$
 |B_j(w)-1|\le e^{1000K/|w|}-1 .
$$
Put $A_\beta(w)=e^{-2i\beta w}B_0(w)B_1(w)$. Then
$$
 e^{-Tw}J(w)=A_\beta(w)+O_1(e^{-T/5000})
      \quad(\Re w\ge b/4,\ |w|\le3B).                             \tag{8}
$$
On $|w|\le 5b$ we have instead
$$
 w^2 J(w)= e^{Tw}a_\beta(w)+a_0(w)+e^{-Tw}a_-(w)+O_1(e^{-T/2}).   \tag{9}
$$
The three coefficients in (9) are holomorphic, bounded by $M$, and $a_\beta=w^2 A_\beta$ in the overlap. In particular
$$
 P(w)=w^2B_0(w)B_1(w)
$$
extends holomorphically through zero to $|w|<5b$, is real on the real axis there, and is bounded by $M^2$ both there and on the region of (8).

**Choice of paths.** Compute $J$ by two vertical row crossings with short horizontal joins. For $j=0,1$ the vertical parts are
$$
 z=1/4+j\omega_2/2+i t,\qquad -T/4\le t\le T/4,
$$
each followed by a horizontal step $\beta$ to the next part, closing up modulo $\omega_2$. Indeed this loop is freely homotopic to the tilted one: start at a crossing with row 0, and between successive rows deform the path with the same endpoints inside the open slab, which has no poles. In the vertical state $(Y,iY')$ free transfer through a vertical distance $t$ is
$$
 G(t)=\begin{pmatrix}\cosh wt&\sinh(wt)/w\\
                 w\sinh(wt)&\cosh wt\end{pmatrix}.
$$
This includes the removable value at zero; for a horizontal step use $t=-i\beta$. The perturbing matrix on the $j$th vertical part has only a lower-left entry $-V(z)$. Replacing $V(z)$ by
$$
 W_j(t)=U_j(1/4+i t)
$$
makes pointwise error $\le 10^4K e^{-3T/2}$, by summing the other rows as in (2). Here $|W_j(t)|\le 2000K e^{-6|t|}$ and $W_j(-t)=\overline{W_j(t)}$. On a horizontal join $|V|\le10^4K e^{-3T/2}$.

**Proof of (8).** In the basis with columns $(1,w)^t,(1,-w)^t$ the free matrix divided by $e^{wt}$ for $t\ge0$ is
$$
 D(t)=\operatorname{diag}(1,e^{-2wt}),\qquad \|D(t)\|\le1 .
$$
In this basis write $R_j(t)$ for the perturbation from $W_j$: it is $W_j(t)$ times a fixed rank-one matrix, of norm $|W_j(t)|/|w|$. Denote by $P_+$ the projection onto the first coordinate. Define $B_j$ by
$$
 B_j=1+\sum_{n\ge1}\int_{t_1<\cdots<t_n}
 \left[R_j(t_n)D(t_n-t_{n-1})R_j(t_{n-1})\cdots
          D(t_2-t_1)R_j(t_1)\right]_{11}dt_1\cdots dt_n .           \tag{10}
$$
The order-one integrand is simply $[R_j]_{11}$. The ordered integrals are bounded by $(1000K/|w|)^n/n!$, proving holomorphy and the stated size bound. For real $w>0$, reversal $t_i\mapsto-t_{n+1-i}$ conjugates the scalar product of potentials. It does not otherwise affect the entry in (10): writing the constant rank-one matrix as $u v^t$ leaves the product of real scalar factors $v^t D(t_{i+1}-t_i)u$ and the fixed endpoint factor $u_1v_1$. Thus $B_j$ is real there.

Let $M_j$ be the actual vertical transfer in this basis. Uniformly on the region of (8),
$$
 e^{-wT/2} M_j=B_j P_+ + O_1(e^{-T/3000})                         \tag{11}
$$
in operator norm. To see this expand the left side as in (10), with endpoints $-T/4,T/4$, including the free factors at both ends. Replacing the actual potential by $W_j$ and restricting all insertions to $|t|\le T/8$ costs at most
$$
 e^{10^7 K}\cdot 400\,(10^4KT e^{-3T/2}+1000K e^{-3T/4}) .
$$
Indeed changing an integrable perturbation of norm integral $N$ by one of norm integral $N'$ costs at most $e^{N+N'}$ times the integral of the norm of the difference, by telescoping the ordered series. The same bound suffices for cutting (10) down to this interval. Each exterior free factor can now be replaced by $P_+$ at cost $\le e^{-T/1600}$ before the series bound, since $2\Re w\ge1/200$ and the gaps are at least $T/8$. The term with no insertions has the same estimate. This proves (11).

The joins in this basis have free matrix $\operatorname{diag}(e^{-i\beta w},e^{i\beta w})$, norm $\le e^{4B}$, and error at most $e^{-T}$ by the same expansion and the bound on the horizontal potential. Multiplying the two normalized row transfers and the two joins and taking the trace gives (8).

**Proof of (9).** Work in the original vertical state on $|w|\le 5b$. Write
$$
 L_j(t)=G(-t)\begin{pmatrix}0&0\\-W_j(t)&0\end{pmatrix}G(t).
$$
Let $S_j$ be the ordered exponential of $L_j$ on the full real line, i.e. identity plus the sum of the ordered integrals of $L_j(t_n)\cdots L_j(t_1)$. Since
$$
 \|G(\pm t)\|\le 2(1+|t|)e^{0.05|t|},\qquad
 \int\|L_j(t)\|\,dt\le10^5 K ,
$$
it is holomorphic and bounded by $e^{10^5K}$. The actual vertical block is
$$
 G(T/4)\left(S_j+O_1(e^{-T})\right)G(T/4).
$$
Indeed the change of state by $G(-t)$ removes free propagation. The deleted tails and the added rows have total interaction norm at most
$$
 8\cdot10^4 K(1+T)^4 e^{-1.4T},
$$
by integrating the preceding bound for $G$ against $2000K e^{-6|t|}$ on the tails and $10^4K e^{-3T/2}$ on the central interval. The ordered-series difference estimate proves the assertion. Horizontal joins have error at most $e^{-T}$ relative to free transfer in the sense of absolute norm.

By cyclicity of trace, up to error $e^{-T/2}$ the left side of (9) is
$$
 \operatorname{tr}\big(wG(T/2-i\beta) S_1\ wG(T/2-i\beta) S_0\big).
$$
Expand
$$
 wG(d)=e^{wd}J_+(w)+e^{-wd}J_-(w),\qquad
 J_\pm=\tfrac12\begin{pmatrix}w&\pm1\\ \pm w^2&w\end{pmatrix}.
$$
This gives (9) and the bounds there. To check the leading coefficient on the overlap, in the basis of (11) $J_+$ becomes $wP_+$ and $[S_j]_{11}$ in that basis is exactly (10), by expanding the interaction terms. Hence $a_\beta=e^{-2i\beta w}w^2B_0 B_1$ as asserted. Reflection across the real axis gives the reality statement for $P$ by continuation. We also have $|J(w)|\le e^{T/10}$ for $|w|\le 5b$ directly from the two block formulas, without division by $w$.

## 5. The real parameter and the resonances

Every candidate has $H(w)=2\cos s$ for a real $s$. By (4), (7) and the sine product bound in §3, choosing the appropriate representative $\pm s\bmod 2\pi$ and changing $w$ to $-w$ if necessary, we have
$$
 0\le s\le B+1,\qquad |w-s|\le e^{-T/3}.
$$
We will use real intervals with coordinate $x$, in three cases:

* $0\le x=s\le b$;
* the intervals of $b\le x=s\le B+1$ of distance $\ge b$ from $\pi\mathbb Z$;
* $0\le x\le b$ near each $s_0=j\pi$, $j\ge1$, $s_0\le B+2$. Here use $s=s_0+x$, $s'=s_0-x$: they have the same cosine, so both sides are covered.

On each interval we construct a real analytic test $Q_T(x)$ whose zeros include the candidates in that interval. Each real $x$ used in a test contributes at most two distinct $w^2$ there. In the formulas below, on the complex $1/T$-neighborhood of each interval the test has the form
$$
 Q_T(x)= F_0(x)+e^{-\sigma Tx}F_1(x)+e^{-2\sigma Tx}F_2(x)
                      +O_1(e^{-T/10^5}),                        \tag{12}
$$
where $\sigma=1$ or $2$, all three coefficients are holomorphic and bounded by $M^{20}$ on the $4r$-neighborhood, and $F_0$ is real on the interval. The variable $x$ is measured from zero or, in the last case, from the resonance. In particular $x\ge0$ is always used for real testing.

Here are details of the local inversions. For $|x|\le 2b$ in case one the equation $H(w)=2\cos x$ has exactly two roots with multiplicity in $|w|<4b$. In case three the same holds in $|w-s_0|<4b$ for $H(w)=2\cos(s_0+x)$. This follows by Rouché and (7) on the respective circles. The roots can be paired with $\pm x$ or $s_0\pm x$ within $5e^{-T/3}$: each is within $e^{-T/3}$ of one of the unperturbed roots by the sine product, and if their separation exceeds $4e^{-T/3}$, Rouché on the two circles of radius $e^{-T/3}$ gives one in each. In case two, on the $4r$-neighborhood, Rouché on $|w-x|=b/4$ gives just one root, within $e^{-T/3}$ of $x$. All these comparisons use $|w|<3B$. Symmetric functions of the roots used below are holomorphic even at a collision: their power sums, or the sums of powers of any fixed holomorphic function of them, are holomorphic by the argument principle. The conjugate equations with $H^\#$ obey the same conclusions. In particular all conjugate roots below are treated as holomorphic symmetric data in the **same complex variable** $x$, not in $\bar x$. On the real testing interval their unordered list is the conjugate list of the original roots.

**Near zero.** The two roots are opposite by evenness, so $J(w)$ has a common holomorphic value $L(x)$ there. Use
$$
 Q_T(x)=e^{-Tx} x^2(L(x)-L^\#(x))/(2i).
$$
The factor $x^2$ does not matter even if it introduces an extra zero. Apply (9) replacing $w$ by $x$ on the right: use the paired root and the bound $|J|\le e^{T/10}$ for replacing $w^2$ by $x^2$ on the left. These changes cost less than $e^{-T/6}$ on $|x|\le 2b$, by the root error, Cauchy estimates on the coefficients of (9), and the exponential factors of size at most $e^{4bT}$. Thus (12) holds with $\sigma=1$ and
$$
 F_0(x)=\frac{a_\beta(x)-a_\beta^\#(x)}{2i}
             =-\sin(2\beta x)P(x).                               \tag{13}
$$

**Off resonance.** Use $L(x)=J(w)$ at the unique nearby root, and
$$
 Q_T(x)=e^{-Tx}(L(x)-L^\#(x))/(2i).
$$
Equation (8) gives (12) with $\sigma=1$, $F_1=F_2=0$ and
$$
 F_0(x)=-\sin(2\beta x)P(x)/x^2 .                                 \tag{14}
$$

**At a positive resonance.** Denote the two roots by $w_+,w_-$ and the roots of the conjugate equation by $v_+,v_-$. Use
$$
 Q_T(x)=e^{-T(2s_0+2s)}
   \prod_{\epsilon,\delta\in\{+,-\}}
      \big(J(w_\epsilon)-J^\#(v_\delta)\big).                      \tag{15}
$$
The product is symmetric separately in each pair and real for real $x$ by conjugation (four sign changes). If any of the candidate roots has a real long trace, this product vanishes, regardless of the pairing of roots across a branch point.

Write $A=A_\beta$, $\Delta=A-A^\#$, and $E=e^{-2Tx}$. Applying (8) to the paired roots, (15) equals
$$
 \Delta(s)\Delta(s')\,
   (A(s)-E A^\#(s'))(E A(s')-A^\#(s))
    +O_1(e^{-T/10^5}).                                           \tag{16}
$$
Indeed assign the two same-sign factors the normalizations $e^{-Ts}, e^{-Ts'}$, and the two mixed ones $e^{-Ts}$ each. On the $1/T$-neighborhood $|E|\le e^2$. After normalization the error per trace term from (8) and replacing a root by its paired center is at most $e^{-T/10^4}$: the center displacement is at most $5e^{-T/3}$, $|e^{T(w-s)}-1|\le 10T e^{-T/3}$ for such a displacement, and Cauchy on radius $r$ bounds the derivative of $A$ there by $M^2/r$. These estimates apply also in (14). The four-factor expansion then gives the error stated. Thus (12) holds with $\sigma=2$ and
$$
 F_0(x)=-\Delta(s)\Delta(s')A(s)A^\#(s).                           \tag{17}
$$
Throughout (13)–(17) the claimed coefficient bounds follow from §§4–5; in particular the nonzero denominators involving $s,s'$ are used only a fixed distance away from zero.

## 6. A quantitative nonflatness estimate

For every real $x$ in any testing interval,
$$
 \max_{0\le j\le m}|F_0^{(j)}(x)|>e^{-m}.                          \tag{18}
$$
We include details to avoid any implicit dependence on $\tau$, or on how close a coefficient is to a special integral value.

Consider the two analytic functions
$$
 P(z),\qquad \sin(2\beta z).
$$
Both have modulus $\le M^2$ on the $4r$-neighborhood of the real segment $[0,B+3]$ and the vertical segment from $B$ to $B+i/4$. At $B+i/4$ both have modulus $>1/10$, by (10) and $2\beta\ge 3/2$. Along these segments pass from the latter point to any desired real center in steps of length $\le r$, in fewer than $B^2$ steps. Hadamard's three-circles inequality at radii $r,2r,4r$ at the new center propagates a lower bound $p$ on the previous radius-$r$ supremum to $p^2/M^2$. Thus at every such real center the radius-$r$ supremum for each function is at least
$$
 \exp(-2^{2B^2}).
$$
The same applies to their compositions with $s_0+x$ or $s_0-x$ at the relevant centers.

For a factor $f$ of this kind, the average over the radius-$r$ disk of $\log(M^2/|f|)$ is at most $4(2^{2B^2}+2\log M)$. Indeed center a radius-$2r$ disk at a point of the smaller closed disk attaining the supremum. It contains the smaller disk, stays in the $4r$-neighborhood, and the integrand is nonnegative and superharmonic. This controls products without needing a simultaneous pointwise lower bound on the individual factors.

Each $F_0$ in (13), (14), (17) is a constant of absolute value at least one times a product of at most ten such factors divided by powers of the arguments of total degree at most eight (in (17) use $\Delta(s)=-2i\sin(2\beta s)P(s)/s^2$). The denominators have modulus at most $(2B)^8$ on the disk. Adding the logarithmic estimates gives
$$
 \sup_{|z-x|\le r}|F_0(z)|\ge\exp(-2^{3B^2}).
$$
But if the derivatives through $m$ at $x$ are all at most $e^{-m}$ in modulus, the Taylor polynomial on this disk has modulus at most $e^{r-m}$, and the tail at most $M^{20}2^{-m}$ by Cauchy at $2r$. This contradiction proves (18).

## 7. Counting by Rolle's theorem

Write $D=d/dx$ and apply
$$
 \mathcal L=\left(1+\frac{D}{\sigma T}\right)^{2m}
             \left(1+\frac{D}{2\sigma T}\right)^{2m}
$$
to (12). With the $C^m$ norm defined as the maximum of the derivative suprema of orders $0$ through $m$ on the real interval, we claim
$$
 \|\mathcal L Q_T-F_0\|_{C^m}<e^{-2m}.                            \tag{19}
$$
Indeed all derivatives of the $F_j$ up through $5m$ are bounded by $e^{m^2}$ by Cauchy at radius $r$. Thus the change to $F_0$ costs at most $e^{m^2}((1+1/T)^{4m}-1)$. On an exponential term $e^{-j\sigma T x} F_j$, $j=1,2$, passing $\mathcal L$ through the exponential replaces $D$ by $D-j\sigma T$. One of the two factors is now a pure $2m$th derivative divided by $(j\sigma T)^{2m}$. The sum of the absolute coefficients of the other factor is at most $3^{2m}$. Including up to $m$ further derivatives of the product therefore costs at most
$$
 e^{m^2} T^{-2m}3^{2m}(1+4T)^m
$$
per term, since $x\ge0$. Finally the holomorphic error in (12) contributes at most
$$
 2^{4m}(5m)!(2T)^{5m} e^{-T/10^5}
$$
by Cauchy on radius $1/(2T)$. With $T>2^{m^6}$ these bounds sum to less than $e^{-2m}$, proving (19).

Partition each real interval into pieces of length at most $e^{-3m^2}$. At the left endpoint of a piece, choose an order $j\le m$ as in (18). By the derivative bound on $F_0^{(j+1)}$ the same derivative of $F_0$ changes by at most $e^{-2m^2}$ there. By (19) the $j$th derivative of $\mathcal L Q_T$ has no zero on the piece. Thus $\mathcal L Q_T$ has at most $m$ distinct real zeros per piece. Each factor $D+c$ with real $c$ loses at most one distinct real zero on the whole interval by applying Rolle to $e^{cx}$ times the function. Hence $Q_T$ has at most
$$
 4m+m\big(1+(B+2)e^{3m^2}\big)
$$
zeros per interval. There are fewer than $2B+5$ intervals, and at most two values of $w^2$ per tested real parameter in each. The resulting count is less than $T_*$.

This proves the claimed bound, including coalescing Floquet roots and degenerating four-point configurations, without assuming either a lower bound on distances between trace roots or that the two trace tests characterize unitarity.
