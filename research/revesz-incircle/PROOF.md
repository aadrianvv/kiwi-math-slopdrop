# The asymptotic norm of polynomial extension from an incircle to a triangle

*Proposed proof. The result is asymptotic, with an explicit error order for each fixed triangle.*

## Problem and answer

Let $\Delta$ be a nondegenerate Euclidean triangle with side lengths $a_1,a_2,a_3$, semiperimeter $s$, and incircle $C$. Let $\mathcal P_n$ be the bivariate polynomials of total degree at most $n$, with real or complex coefficients, and use supremum norms. Write

$$
M_n(\Delta)=
\sup_{\substack{f\in\mathcal P_n|_C\\\|f\|_C=1}}
\inf_{\substack{Q\in\mathcal P_n\\Q|_C=f}}\|Q\|_\Delta.
$$

Szilárd Gy. Révész [1] asked for this quantity at least asymptotically. In particular he raised the possibilities that it tends to one, or that its asymptotics are the same for all triangles.

**Theorem.** Put $a_*=\max_i a_i$ and $D_\Delta=\sqrt{s/(s-a_*)}$. If $L_n(\Delta)$ denotes the infimum of the operator norms of linear right inverses of restriction, then for $n\ge1$,

$$
D_\Delta\ \le\ M_n(\Delta)\ \le\ L_n(\Delta)\
\le\ D_\Delta+O_\Delta\bigl(1/\log(n+1)\bigr).
$$

Thus neither possibility holds. The smallest limit is $\sqrt 3$, attained only for equilateral triangles, and the limits are unbounded across triangle shapes. An invertible affine change of variables gives the same conclusion for an ellipse tangent to all three sides, using the side lengths after transforming the ellipse to a circle.

The lower bound comes from the tangent derivative at a single point of contact. The upper bound must accommodate all three contacts at once, without increasing the degree. We do this by lifting the circle to a great circle of the sphere, solving the extension problem at each pairwise crossing, and localizing these solutions using one-sided Fourier sums. The localization is designed not to create any modes beyond the degree cutoff.

## 1. Lifting to the sphere

Normalize $C$ to the unit circle. Use barycentric coordinates $\lambda_i$, zero on side $i$. For suitable angles $\beta_i$,

$$
\lambda_i(\cos t,\sin t)=\frac{a_i}{2s}(1+\cos(t-\beta_i)).
$$

Indeed the affine function vanishes at the point of tangency and its value at the incenter is $a_i/(2s)$ by the area formula. Write

$$
z_i(\theta)=\sqrt{a_i/s}\,\cos(\theta-\beta_i/2).
$$

Then $\sum_i z_i(\theta)^2=1$ identically, so $z(\theta)=U\cos\theta+V\sin\theta$ with $U,V$ orthonormal. Write $P$ for their span, $\Gamma=P\cap S^2$ and $N$ for a unit normal. For each coordinate axis $e_i$,

$$
p_i=|N\cdot e_i|=\sqrt{1-a_i/s}>0,\qquad
\max_i p_i^{-1}=D_\Delta.
$$

The map $X\mapsto (X_1^2,X_2^2,X_3^2)$ sends the sphere onto the triangle in barycentric coordinates. On $\Gamma$ it gives the incircle with angle $2\theta$. Restriction from $\mathcal P_n$ to $C$ therefore corresponds to the space

$$
\mathcal T_n=\left\{f(z(\theta))=\sum_{k=-n}^{n} c_k e^{2\mathrm i k\theta}\right\},
$$

with the usual reality condition in the real case. Every such trace occurs, since on the unit circle $e^{\pm it}=x\pm iy$.

A polynomial on the triangle of degree at most $n$ lifts to a spherical polynomial of degree at most $2n$ invariant under coordinate sign changes, with the same norm. Conversely, average a representing polynomial of any such invariant spherical function over the eight sign changes. All surviving monomials have even exponent in each variable and hence descend to a polynomial in the three barycentric coordinates of degree at most $n$. Descent preserves the norm and is linear.

Let $R_i$ change the sign of coordinate $i$. On antipodally even functions we may use the four-element sign group $G$ modulo the global sign, represented by $I,R_1,R_2,R_3$. The four planes $gP$ are distinct, and any three normals are independent: after a sign change the determinant has absolute value $4p_1p_2p_3$. Hence there are six distinct intersection lines, each in exactly two planes. On $P$ the intersections with $R_iP$ are the lines through the unit vectors $A_i\in P\cap e_i^\perp$, chosen with either sign. Denote the corresponding angles by $\theta_i$.

## 2. A sharp bound at a crossing

Write $v_i=z'(\theta_i)$, and choose a unit vector $u_i\in e_i^\perp\cap A_i^\perp$ such that $u_i\cdot v_i=p_i$. Indeed $|v_i\cdot e_i|^2=1-p_i^2$ because $A_i\cdot e_i=0$. Reflection $R_i$ fixes $A_i,u_i$.

For the trace $\sin(2n(\theta-\theta_i))$, an invariant extension $F$ must satisfy

$$
2n=\partial_{v_i}F(A_i)=p_i\,\partial_{u_i}F(A_i).
$$

The derivative along $e_i$ vanishes by reflection. On the great circle tangent to $u_i$, Bernstein's inequality for trigonometric polynomials gives $|\partial_{u_i}F(A_i)|\le 2n\|F\|_\infty$. This proves the lower bound for each $i$ and every $n\ge1$.

There is an exact simultaneous extension from the two circles in $P,R_iP$ with norm at most $1/p_i$. For $b\in\mathcal T_n$, put $b_\pm(r)=b(z(\theta_i\pm r))$ and $r=\arccos(A_i\cdot X)$. Define

$$
J_i b(X)=\frac{b_+(r)+b_-(r)}2
+\frac{u_i\cdot X}{p_i\sin r}\,\frac{b_+(r)-b_-(r)}2.
$$

The cosine part is a polynomial in $\cos r$ of degree at most $2n$, and the sine part divided by $\sin r$ is one of degree at most $2n-1$, by the elementary multiple-angle identities. The displayed expression thus extends at $r=0,\pi$ and is an antipodally even polynomial on the sphere of degree at most $2n$. It is invariant under $R_i$, with trace $b$ on $\Gamma$ and its reflected trace on $R_i\Gamma$. Since $|u_i\cdot X|\le\sin r$ and $(|1+c|+|1-c|)/2=\max(1,|c|)$ for real $c$, we have the localized bound

$$
|J_i b(X)|\le p_i^{-1}\max\{|b_+(r)|,|b_-(r)|\}. \tag{1}
$$

## 3. Localizing the trace while keeping its degree

Work with large $n$. Let $m=\lfloor n^{1/4}\rfloor$, $H_m=\sum_{j=1}^m 1/j$ and $\epsilon=1/H_m$. Define the $\pi$-periodic functions

$$
W(t)=\frac1{H_m}\sum_{j=1}^m \frac{e^{-2\mathrm i jt}}{j},\qquad
w=\Re W,\qquad b=\Im W.
$$

Then $w$ is even, $w(0)=1$, $-O(\epsilon)\le w\le1$, $\|b\|_\infty=O(\epsilon)$ and $\|w'\|_\infty\le 2m/H_m$. Also $|W(t)|=O_\delta(\epsilon)$ when $\operatorname{dist}(t,\pi\mathbb Z)\ge\delta>0$. To see the bounds, let $d=\operatorname{dist}(t,\pi\mathbb Z)$. For $j\le1/d$, the unnormalized sum differs from the corresponding harmonic sum by $O(1)$, since $|e^{-2\mathrm i jt}-1|\le2jd$. The remaining sum is $O(1)$ by summation by parts using the $O(1/d)$ bound on geometric sums. At $d=0$ the conclusions are immediate.

For each $f\in\mathcal T_n$ we claim that there are linearly chosen $f_i\in\mathcal T_n$ such that

$$
f_i(z(\theta))=w(\theta-\theta_i)f(z(\theta))
+O(\epsilon)\|f\|_\infty \quad\text{uniformly in }\theta. \tag{2}
$$

Direct multiplication need not preserve the degree. Choose a real, odd, smooth compactly supported function $\sigma$ on $\mathbb R$ that equals $1$ on $[1/2,1]$. Writing $\mathrm i=\sqrt{-1}$, let $B_n$ multiply the $k$th coefficient of $f$ in the basis $e^{2\mathrm i k\theta}$ by $-\mathrm i\sigma(k/n)$. This operator preserves real-valued functions and its sup norm as an operator is bounded independently of $n$. In fact, its convolution kernel, using all $k\in\mathbb Z$, is bounded by $O(n)$ by summation of absolute values and by $O(1/(n\sin^2\theta))$ after two finite differences, since the sum of absolute second differences of $\sigma(k/n)$ is $O(1/n)$. The minimum of the two bounds has uniformly bounded integral over a period.

With $W_i=W(\theta-\theta_i)$, set

$$
f_i=\tfrac12\big[W_i(f+\mathrm i B_nf)+\overline{W_i}(f-\mathrm i B_nf)\big]
=w(\theta-\theta_i)f-b(\theta-\theta_i)B_nf.
$$

In the first term $f+\mathrm i B_nf$ has no frequencies $k\le -n/2$, and the window shifts only down by at most $m\le n/2$. The second term has the reversed property. Thus $f_i\in\mathcal T_n$, and the small imaginary part proves (2). In the complex case this formula remains complex-linear.

Let $h=f-\sum_i f_i$, and henceforth assume $\|f\|_\infty\le1$. For any of the six intersection lines $\ell$ let

$$
w_\ell(X)=w(\arccos(A\cdot X)), \qquad A\text{ a unit vector on }\ell .
$$

This does not depend on the sign of $A$. It is Lipschitz with constant $O(m)$ in spherical distance. At each point at most one of the six weights can fail to be $O_\Delta(\epsilon)$, since the six antipodal pairs are separated by a fixed positive distance. Let $S(X)=\sum_\ell w_\ell(X)$. Then

$$
-O_\Delta(\epsilon)\le S(X)\le1+O_\Delta(\epsilon),\qquad
\sum_\ell |w_\ell(X)|\le S(X)+O_\Delta(\epsilon).
\tag{3}
$$

On a given circle $g\Gamma$, the lines not lying in $gP$ stay a positive distance from that circle. Hence (2) gives

$$
h(g^{-1}Y)=(1-S(Y)) f(g^{-1}Y)+O_\Delta(\epsilon)
\quad(Y\in g\Gamma). \tag{4}
$$

## 4. Assembly and exact correction

Let $\pi_P$ denote orthogonal projection. For $h\in\mathcal T_n$ put

$$
Kh(X)=|\pi_P X|^{2n}\,h\left(\frac{\pi_P X}{|\pi_P X|}\right),
$$

with value zero when $\pi_P X=0$. This is a polynomial: in the coordinates $x=U\cdot X,\ y=V\cdot X$, the $k$th mode gives $(x+\mathrm i y)^{n+k}(x-\mathrm i y)^{n-k}$.

For the two-element subgroup $G_i=\{I,R_i\}\subset G$, form

$$
E_n f(X)=
\sum_{i=1}^{3}\ \sum_{g\in G/G_i} (J_i f_i)(g^{-1}X)
+\sum_{g\in G}(Kh)(g^{-1}X). \tag{5}
$$

The first sum has one term for each of the six crossing lines, since the pair $\{P,R_iP\}$ has stabilizer $G_i$ and its translates give the two pairs of type $i$. The coset terms are well-defined by the invariance proved above. Both sums are invariant under all sign changes, with degree at most $2n$. By (1), (2) and the evenness of $w$, a crossing term belonging to $\ell$ has modulus at most $D_\Delta |w_\ell(X)|+O_\Delta(\epsilon)$. Thus the whole first sum has modulus at most

$$
D_\Delta S(X)+O_\Delta(\epsilon). \tag{6}
$$

Call a plane $gP$ close to $X$ if $|(gN)\cdot X|\le\tau=n^{-1/3}$. Its projection term in (5) has damping factor $(1-|(gN)\cdot X|^2)^n$, so non-close terms are $O_\Delta(e^{-n^{1/3}})$. For a close plane, the normalized projection $Y\in g\Gamma$ has spherical distance $O(\tau)$ from $X$, and $|S(Y)-S(X)|=O(m\tau)=O(\epsilon)$. Consequently (3) and (4) bound the modulus of that term by $1-S(X)+O_\Delta(\epsilon)$.

If two planes are close, $X$ lies within $O_\Delta(\tau)$ of one of their two common unit vectors. Indeed the two normal coordinates form an invertible linear map on the perpendicular complement of their intersection line. For sufficiently large $n$ no third plane can be close, since each triple of normals is independent. For the common line $\ell$ we have $|1-w_\ell(X)|+\sum_{\ell'\ne\ell}|w_{\ell'}(X)|=O_\Delta(m\tau+\epsilon)=O_\Delta(\epsilon)$ by the Lipschitz bound and separation. Thus $S(X)=1+O_\Delta(\epsilon)$, so both close projection terms are $O_\Delta(\epsilon)$. If at most one plane is close, the full projection sum is bounded by $1-S(X)+O_\Delta(\epsilon)$, which also holds in the two-plane case. Together with (6) this gives

$$
\|E_n f\|_\infty\le 1+(D_\Delta-1)\sup_{S^2}S + O_\Delta(\epsilon)
\le D_\Delta+O_\Delta(\epsilon). \tag{7}
$$

Now restrict (5) to $\Gamma$. The three incident crossing terms and the projection for $P$ sum **exactly** to $\sum_i f_i+h=f$. The other crossing lines have a positive distance from $\Gamma$, so their terms are $O_\Delta(\epsilon)$. Any projection from a different plane is either exponentially small or in the two-close-plane case, hence also $O_\Delta(\epsilon)$. With $R$ denoting trace on $\Gamma$ we have

$$
\|RE_n-I\|_{\mathcal T_n\to\mathcal T_n}=O_\Delta(\epsilon).
$$

For large $n$, $RE_n$ is invertible by the Neumann series, with inverse norm at most $1+O_\Delta(\epsilon)$. Thus $E_n(RE_n)^{-1}$ is an exact linear extension with norm at most $D_\Delta+O_\Delta(\epsilon)$ by (7). It descends to the triangle by Section 1. Since $H_m\asymp\log(n+1)$ for large $n$, this proves the asserted asymptotic. For each of the finitely many remaining positive degrees the map sending each incircle mode $e^{\pm \mathrm i kt}$ to $(x\pm \mathrm i y)^k$ is a bounded linear right inverse; enlarging the triangle-dependent constant covers all these degrees. $\square$

## Reference

[1] Szilárd Gy. Révész, [Norm of Extension from a Circle to a Triangle](https://www.renyi.hu/~revesz/OpenProblBojanovVol.pdf), in *Constructive Theory of Functions, Sozopol 2010: In Memory of Borislav Bojanov*, eds. G. Nikolov and R. Uluchev, Sofia, [printed collection, pp. 417–420](https://www.math.bas.bg/mathmod/Proceedings_CTF/CTF-2010/files_CTF-2010/Open_problems.pdf#page=17). The author dates the problem to Bommerholz, 2005.


## Research and review status

The proof has had a separate mathematical read-through, not formal verification or journal review. A targeted search for the problem name and equivalent degree-preserving polynomial-extension formulations found the original problem and related extension theorems, but no earlier exact asymptotic or matching result in either Kiwi or the Solved Conjectures collection. This is a scoped search, not a guarantee of priority.
