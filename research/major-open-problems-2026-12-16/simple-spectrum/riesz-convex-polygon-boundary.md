# Exponential Riesz bases on all convex polygonal boundaries

**Theorem.** A finite union of line segments in the plane has an exponential Riesz basis for length measure if each direction occurs on at most two supporting lines and the portion on each supporting line is a single interval. In particular this holds for the boundary of every nondegenerate convex polygon. This is a result about boundary measure, not area measure. It is the full convex case of [Kolountzakis–Lai, §6.3, Question 3](https://arxiv.org/pdf/2507.00581#page=25); no arbitrary nonconvex assertion is needed below.

The one-direction case follows from [the transverse-segment note](riesz-segments-transverse.md), §1. Assume at least two directions, and let a class $D$ mean all the segments of one direction. We use $e(t)=\exp(2\pi i t)$. The three ingredients are a basis on parallel pairs, large-gain finite clusters using a transverse unit interval, and a sparse simultaneous choice of all clusters. The extra column for a protected row of a second full interval is accounted for explicitly.

## 1. Coordinates and reference spectra

In each class $D$ call a longest segment its principal segment. Take a vector $v_D$ of its length in its direction. Fix a different class $A=A(D)$ as anchor. Taking intersections with the **line** of the principal segment of $A$, parametrize the lines of $D$ as
\[
             x_{D,j}(t)=o_{D,j}+t v_D,\quad t\in I_{D,j}.
\]
Here $o_{D,j}$ is this intersection; the intervals have lengths $1$ on the principal segment ($j=1$) and $\ell_D\le1$ on the second if present ($j=2$). Take the equivalent norm with measure $dt$ on each interval. Put $r_D=1$ or $2$ for their number and $h_D$ for the number of full, length-one intervals. In a convex polygon there are at most two segments in a direction, by its two supporting lines. Merge consecutive collinear sides.

Choose an integer $N$ large enough that for every shorter interval its complement in a length-one circle contains an interval of length $1/N$. For each $D$ set $S_{D,1}=\mathbb Z$, and $S_{D,2}=\mathbb Z$ for two full intervals. If instead $\ell_D<1$, choose integers $S_{D,2}$ giving a Riesz basis on $I_{D,2}$, disjoint from $N\mathbb Z$. Here is a justification of this refinement. Translate the shorter interval to $[0,\ell_D]$ and fold $[0,1)$ by period $1/N$. If $m(t)$ is its multiplicity at $t\in[0,1/N)$ then $m(t)\le N-1$ a.e. For each nonnull $\{m\ge k\}$ use a spectrum in $N\mathbb Z$ by the rescaled [Kozma–Nitzan integer theorem](https://arxiv.org/pdf/1501.05257#page=1), then add $k$ to these frequencies, $1\le k\le N-1$. At each $t$ the first $m(t)$ columns on the active lifts $t+j/N$ have phases $e(kj/N)$; these give a uniformly invertible Vandermonde matrix. Applying its inverse gives a triangular synthesis with invertible diagonal, just as in §1 of the transverse note (the factors $e(kt)$ on the base interval are unitary). The scalar extensions off their level sets are bounded by integer orthogonality after rescaling. This proves the refinement.

A scalar slope $n\in\mathbb Z$ in $D$ has one **ordinary index** $(D,n,k)$ for each $k$ with $n\in S_{D,k}$. In particular every $n\in N\mathbb Z$ has exactly $h_D$ indices. Eventually some such $n$ will be declared protected and *all* their ordinary indices removed. We always use the same small perturbation $n+\theta_{D,n}$ on all occurrences of slope $n$ in $D$.

To choose the shifts, write
\[
            o_{D,j}=o_{A,1}+\alpha_{D,j}v_A.
\]
The $\alpha_{D,j}$ are distinct. Choose fixed small $\tau_{D,k}\ge0$ making
$V_D=(e(\tau_{D,k}\alpha_{D,j}))_{j,k}$ invertible. One may take $\tau_{D,1}=0$ and a sufficiently small positive second shift. We require all shifts $<\epsilon_0<1/8$, where $\epsilon_0$ is fixed first so that *every* coordinatewise perturbation by less than $\epsilon_0$ of the scalar spectra on their own intervals still has uniformly bounded synthesis and inverse. Indeed the difference of synthesis operators on a bounded interval is $O(\epsilon_0)$ by expanding $e(\theta t)-1$ into powers and using Bessel of integer exponentials, then applying norm perturbation. All these spectra also have bounded synthesis on every other bounded interval of the list.

Here is the intended reference system for each $D$:
\[
      t\longmapsto e((n+\theta_{D,n})t)\,V_D(:,k),
                \qquad n\in S_{D,k}, \tag{1}
\]
where each component is read on its own interval. It remains a Riesz basis with uniform bounds for all these perturbations. For a pair, solve first on the shorter interval by subtracting the two components there, after extending the principal data to that interval by the principal full spectrum. More precisely, let $f_k$ be the scalar sums with frequencies $n+\theta_{D,n}$, $n\in S_{D,k}$. The first output $f_1+V_{12}f_2$ on the principal interval determines its scalar coefficients and thus its extension to the second interval, since the frequency sets are nested. Subtract this extension from $f_1+V_{22}f_2$ on the second interval and divide by $V_{22}-V_{12}\ne0$, then recover $f_1$. Single intervals need no subtraction.

For *any* choice of protected $n\in N\mathbb Z$, replace (1) at each protected $n$ by the $h_D$ ordinary unit-coordinate columns $e((n+\theta_{D,n})t)$ on the full intervals, zero on the shorter interval if present. This is again a reference Riesz basis, uniformly in that choice. For two full intervals this just changes an invertible two-by-two matrix at each such slope. For one full and one shorter interval the replaced columns formerly had the form $(e_\lambda,e_\lambda)$ and now have $(e_\lambda,0)$. The first output still determines $f_1+V_{12}f_2$ as before; at the protected indices its coefficients are exactly those of $f_1$, because $S_{D,2}$ avoids them. Thus the missing extension term there can be subtracted before the same inversion on the second interval. In particular, in **all** cases the reference coordinates at a protected $n$ are exactly the scalar coefficients of the actual data on the full intervals at $n$, independent of any shorter line. Denote the resulting reference synthesis by $U$. Its norm and inverse norm have bounds independent of the choices of protected indices and small shifts.


## 2. Window assignments and the finite anchor equations

For each type $(D,k)$ preassign infinitely many windows in the slope indices of its anchor $A$, centered at $M\in N\mathbb Z$ tending to $+\infty$, with integer radii tending to infinity. Require $e(M\alpha_{D,j})\to1$ for every $j$. This is possible by simultaneous recurrence: for any finite list of real phases, positive multiples of $N$ for which all phases are within $\epsilon$ of one are relatively dense. Indeed the integer orbit is dense in its compact closure and finitely many translates of any neighborhood of the identity by orbit points cover that closure; hence every integer is within bounded distance of a return. Cycle through the finitely many types and make all windows disjoint by taking sufficiently large centers. In every such window put $\theta_{A,m}=\tau_{D,k}$, and put zero at unassigned indices. These assignments cover all slots in each window and are fixed permanently, *before* deciding which indices are protected.

Consider a target $(D,n_0,k)$ with $\rho=n_0+\theta_{D,n_0}$. Write $\tau=\tau_{D,k}$, $\alpha_j=\alpha_{D,j}$. Use a sufficiently late window of this type with center $M$. A finite $F=F_D\subset N\mathbb Z_{>0}$ will be fixed below; we take all windows in use large enough for $F$. Set $q=1/2$. The principal columns have frequencies
\[
              \xi_n\cdot v_D=\rho,\qquad
              \xi_n\cdot v_A=M+\tau+n,\quad n\in F\cup\{q\}.
              \tag{2}
\]
Use the phases $e(\xi_n\cdot(x-o_{A,1}))$, changing columns by unimodular constants. For each $n\in F$ we declare slope $M+n$ of $A$ protected, reserving all $h_A$ corresponding full-interval coordinates. The protected reference coordinates use the original scalar inverse on the full intervals.

Write $I_{A,j}=[b_j,b_j+1]$ for those full intervals. On interval $j$ the reference coefficient at $M+n$ of $e((M+\tau+q)t)$ tends, for $n\in F$, to
\[
       c_{j,n}=\int_{b_j}^{b_j+1}e((q-n)t)\,dt
          =e((q-n)b_j)\frac{e(q)-1}{2\pi i(q-n)}. \tag{3}
\]
Call the actual coefficient $c_{j,n}(M)$. It is independent of future reservations. Indeed approximate $e(qt)$ on this interval by a finite partial integer Fourier expansion containing $F$, and modulate by $e((M+\tau)t)$. For every sufficiently late window the expansion now uses the actual reference frequencies, with the same approximation error. The uniformly bounded scalar inverse controls the coefficient error. Also $\|(c_{j,n}(M))_{n\in F}\|_2$ is uniformly bounded, independently of $F$.

Let $z_n$ be the principal coefficients in (2) and $y=z_q$. For $h_A=1$ the local protected outputs $w_{1,n}$ of this group of columns are prescribed by
\[
       z_n=w_{1,n}-c_{1,n}(M)y .
\]
If $h_A=2$, set $w_0=o_{A,2}-o_{A,1}$, and $\sigma_n=e(\xi_n\cdot w_0)$, including $n=q$. Let $u_0$ be the vector satisfying $u_0\cdot v_A=1$ and $u_0\cdot v_D=0$. Then
\[
     \sigma_q/\sigma_n=e((q-n)u_0\cdot w_0).
\]
Fix a unit complex $\zeta\ne1$, specified below. For each $n\in F$ add **one helper column** with frequency $\xi'_n$ satisfying
\[
     \xi'_n\cdot v_A=M+\tau+n,\qquad
              e(\xi'_n\cdot w_0)=\zeta\sigma_n .
\]
Apply the same origin phase convention as in (2). Since $w_0$ is transverse to $v_A$, the second dot product can be chosen modulo integers with arbitrarily large positive representative, sending all non-$A$ scalar slopes to infinity in modulus. Write $p_n$ for the helper coefficient. Local protected data satisfy exactly
\[
 \begin{pmatrix}1&1\\1&\zeta\end{pmatrix}\binom{z_n}{p_n}
  =\binom{w_{1,n}-c_{1,n}(M)y}
          {\sigma_n^{-1}w_{2,n}-(\sigma_q/\sigma_n)c_{2,n}(M)y}. \tag{4}
\]
For either value of $h_A$ these equations have the form
\[
      z_F=R w-B(M)y,\qquad \|R\|+\|B(M)\|_2\le C,
      \qquad \|p\|_2\le C(\|w\|_2+|y|),
\]
where empty helpers are understood. The constants are independent of $F$. In the double case
\[
 B_n(M)=\frac{(\sigma_q/\sigma_n)c_{2,n}(M)-\zeta c_{1,n}(M)}{1-\zeta}.
\]
For fixed $F$ the limit $B_n=\lim B_n(M)$ equals $c_{1,n}$ in the single case and equals
\[
          c_{1,n}\,\frac{e((q-n)\gamma)-\zeta}{1-\zeta},
   \qquad \gamma=u_0\cdot w_0+b_2-b_1
\]
in the double case. Here $\gamma$ depends only on the two classes. Choose $\zeta$ different from both $1$ and $e(q\gamma)$. In particular the effective coefficient is not forced to vanish even for opposite phase signs.


## 3. Amplification and the square change of coordinates

For any desired tolerance $\eta>0$ and any $L\ge1$, we can choose $F$ and a complex scalar $G$ with $|G|\ge L$ so that on every sufficiently late window, for every $j$,
\[
 \left|G^{-1} e(M\alpha_j)
      \left(e(q\alpha_j)-\sum_{n\in F} B_n(M)e(n\alpha_j)\right)-1\right|
 <\eta . \tag{5}
\]
Indeed take large positive multiples $n$ of $N$ on which $e(n b_1)$, all $e(n\alpha_j)$, and in the double case $e(n\gamma)$, are arbitrarily close to one. These return times are relatively dense, so the sum of $1/n$ over them diverges. On these indices, by (3), $n B_n e(n\alpha_j)$ is arbitrarily close to the **same nonzero** complex number $c_*$ for all $j$ (the limiting phase factor in the double case is nonzero by the choice of $\zeta$). Choose the phase tolerance sufficiently small in terms of $\eta$, take a finite subset $F$ with $\sum_{n\in F}1/n$ sufficiently large, and put $G=-c_*\sum_{n\in F}1/n$. This absorbs the bounded first term as well. Finally use convergence of the finitely many coefficients and the center phases to obtain (5).

Prescribe one artificial target datum $u$ and $h_A|F|$ artificial protected data $w$. Set $y=u/G$ and solve the local equations of §2. This is an isomorphism onto **all** the $1+h_A |F|$ raw column coefficients, with bounded inverse uniformly over sufficiently late choices. Indeed the inverse first reads off $u=Gy$ and then $w$ by the displayed local equations. The forward norm is bounded independently of $F$ and $L$, and for $w=0$ the raw norm is $\le C|u|/L$.

The principal columns of this group, restricted to $D$, have on line $j$ the sum
\[
 e(\rho t)e((M+\tau)\alpha_j)
 \left[\sum_{n\in F}(Rw)_n e(n\alpha_j)
          +y\left(e(q\alpha_j)-\sum_{n\in F}B_n(M)e(n\alpha_j)\right)\right].
 \tag{6}
\]
Thus the $u$ part approximates the target (1), with componentwise amplitude error $<\eta$ by (5). The $w$ part is an arbitrary bounded linear combination in the same scalar slope $\rho$, with a bound allowed to depend on $|F|$. Provided the target slope $n_0$ is ordinary, neither part has *any* protected coordinates in $D$: the only protected coordinates are scalar full-interval coefficients at different slopes. This exact zero, which need not hold for coordinates on a shorter interval, is the reason for the reserved congruence class. Helper columns on $D$ are treated as nonprincipal contributions, not included in (6).

## 4. Assignment and bounds

Enumerate all candidate ordinary indices $(D,n,k)$. At each finite step take the first not already used as a target or removed by protection. Choose a sufficiently late window and impose that its protected slopes $M+F$ have not been protected or used by **any** earlier target of their class. This is possible since only finitely many slopes are forbidden. Mark the current target used and permanently remove all ordinary indices at the newly protected slopes, replacing them by the $h_A$ protected data for each. Each index is eventually processed or removed, and no earlier target is ever affected. If two ordinary indices have the same slope they are processed separately unless both are removed together. The full reference system of §1 with this final assignment has uniform bounds.

Call a column's *principal class* $D$ for (2) and $A$ for the helpers. Impose these additional requirements.
* On each line the scalar slopes of all columns whose principal class is different are uniformly separated, with a lower bound independent of $F,L,\eta$. Within one group of principal columns (2) these slopes have differences $(n-n')u_0\cdot v_{D'}$ for a class $D'\ne D$, uniformly separated since $q$ is a half-integer and $u_0\cdot v_{D'}\ne0$. They all escape to infinity in modulus for fixed current target as $M\to\infty$. Avoid previous slopes by at least one. Afterwards choose helper frequencies individually with sufficiently large transverse parameter to satisfy the same separation on all their nonprincipal classes. Avoid previously used frequency vectors as well. Hence nonprincipal-class synthesis is bounded into actual line data and into reference coordinates by a constant independent of $F$: on each line apply the separated exponential Bessel bound (majorize the interval by a smooth compactly supported function and apply Schur to its rapidly decreasing Fourier kernel).
* Require the matrix into protected coordinates of **other groups** to have Hilbert–Schmidt norm at most $\delta>0$ before the change of coordinates. At step $k'$ make the sum of squared absolute entries between this group and all earlier ones in both directions at most $2^{-k'}\delta^2$. On a principal line new principal columns give zero at earlier protected slopes of that line by the exact scalar inverse and distinct indices; the same holds for the helpers on $A$. In nonprincipal classes the slopes escape and any fixed earlier protected coordinate is a bounded functional on one full interval given by an $L^2$ function, so its value tends to zero by Riemann–Lebesgue. Conversely for the old columns the new protected coordinates tend to zero by the $\ell^2$ tail of their fixed full-interval expansions. All such constraints are finite at each step. They depend only on the already fixed scalar bases, never on unknown future protected choices. The own-group protected data are handled exactly by §2 including its helper equations.

In the resulting reference coordinates, put the protected coordinates first, then ordinary ones, and order the artificial inputs correspondingly as $(w,u)$. The synthesis after the direct sum of the local isomorphisms reads
\[
              (w,u)\longmapsto (w+R_0(w,u),\ u+B_0w+A_0u).
\]
The off-group condition gives $\|R_0\|\le C\delta$. In ordinary coordinates the principal-class errors of the $u$ part of (6) have operator norm at most $C\eta$, since the slopes $n+\theta_{D,n}$ are separated with multiplicity at most two, and the reference inverse has a uniform bound. All helper outputs on their principal class are included in the protected data alone. The nonprincipal-class bound and the small raw norm for $u$ inputs give the remaining contribution $\le C/L$. Hence $\|A_0\|\le C(\eta+1/L)$ with constants independent of these choices. The $w$ part on ordinary coordinates has a finite uniform bound $C_F$ after $F$ is fixed, by (6), Cauchy–Schwarz over $F$, the same scalar Bessel estimate with bounded multiplicity and the nonprincipal bound. All identities and estimates first apply to finite inputs and then extend by continuity.

First choose $\eta$ small and $L$ large so $\|A_0\|\le1/2$. Fix all finite sets and scalar gains as in §3. Finally choose $\delta$ sufficiently small that perturbation of the triangular operator with $R_0=0$ preserves bounded invertibility, using the uniform bound $C_F$ for $B_0$. This selection order is consistent with §4. The raw coefficient transformation and the reference synthesis are isomorphisms, so the actual exponentials form a Riesz basis as claimed.

## Comparison with prior work

[Iosevich–Lai–Liu–Wyman](https://doi.org/10.1007/s00041-022-09922-1) established Fourier frames for polygon boundaries, which need not be bases. [Lai–Sheynis](https://arxiv.org/abs/2309.14625) ruled out a particular structured family of exponential bases for the square boundary, not arbitrary bases. The distinction between frames, bases, and orthonormal bases is essential here. The two-dimensional Lebesgue-measure problem on polygon interiors is different.
