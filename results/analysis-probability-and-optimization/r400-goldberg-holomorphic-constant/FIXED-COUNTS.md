# The Goldberg extremal problem with one zero and two 1-points

Research draft. We treat [Eremenko, *Goldberg's constant and its relatives*, Problems 1 and 2](https://www.math.purdue.edu/~eremenko/dvi/goldconst.pdf). The count restriction is essential to the statement of this note. In the notation of [Bergweiler–Eremenko, *Goldberg's constants*](https://www.math.purdue.edu/~eremenko/dvi/goldbergconst.pdf), abbreviated BE, this is $A_2(1,2)$, **not** their infimum over all pairs of unequal positive counts. Nor is this the fixed configuration of the Belgian chocolate problem.

## 1. The claim and normalization

Let $f$ be holomorphic in the unit disk with exactly one simple zero and exactly two 1-points counted with multiplicity. Let $r(f)$ be the smallest pseudohyperbolic radius of a disk containing those points. For the metric $2|dz|/(1-|z|^2)$ this is the hyperbolic radius converted by $s\mapsto\tanh(s/2)$.

**Theorem.** The optimal lower bound on $r(f)$ is $\mu$, the parameter of the two-puncture covering $h$ of [BE, pp. 5–6](https://www.math.purdue.edu/~eremenko/dvi/goldbergconst.pdf#page=5), approximately $0.0252896$. In every extremizer the two 1-points coincide. After moving a minimizing center to zero the extremizers are exactly
$$
 f(z)=1-h(e^{i\theta}z).
$$
The same sharp lower bound holds for real holomorphic functions, since $h$ is real. Here $h$ is the known function with a double zero and a simple 1-point; BE Theorem 1.5 already gives the sharp result and equality statement **given the coincidence**. We prove the coincidence.

Minimize the largest modulus of the marked points (the zero and 1-points), since disk automorphisms are allowed. The minimum exists. Indeed a minimizing sequence has the points in a fixed smaller disk. In the surrounding annulus it is normal by omission of $0,1,\infty$. A constant limit is impossible by the winding numbers $1,2$ around $0,1$ on a circle in the annulus (a limit $\infty$ would force the winding numbers equal). A nonconstant limit is holomorphic by Hurwitz, and convergence on circles extends to their interiors by the maximum principle. The counts persist by the argument principle. In particular the minimum is positive. The point of the bound
$$
 \mu<1/39
 \tag{1}
$$
is to have a convenient definite annulus; a short verification independent of the displayed decimal is in §6.

Suppose a minimizer has distinct marked points. Rescale to a holomorphic function on $|z|<R$ with marked points $a,b,c$ of maximum modulus one, where $a$ is the zero. Here $R\ge1/\mu>39$. No holomorphic competitor in that same disk with those counts has all the points of modulus strictly less than one. Put
$$
 P(z)=(z-a)(z-b)(z-c),\qquad
 F=(f-1)/f,\qquad M=F'/F=f'/[f(f-1)].
$$
The residues of $M$ at $a,b,c$ are respectively $-1,1,1$.

## 2. A critical point of a minimizer must be near the orthocenter

A point among $a,b,c$ is active if it has modulus one. Consider meromorphic vector fields $v$ tangent to $|z|=R$, with only finitely many poles inside, each at a critical point of $f$ and of order at most the vanishing order of $f'$ there. We need only rational fields regular near the boundary. The infinitesimal displacement
$$
 z_i\longmapsto z_i-t v(z_i)+O(t^2),\qquad z_i\in\{a,b,c\},
 \tag{2}
$$
is feasible for real $t$ near zero.

Here is the Schiffer variation detail. Around each pole take a small disk and a concentric smaller disk. The closed disks are disjoint and avoid the marked points; choose them so $f'$ is nonzero on the intervening closed annuli, which also avoid zero in the source coordinate. Outside the disks use $f\circ\Phi_t$, where $\Phi_t$ is the real-time holomorphic flow of $v$, defined for small times away from the smaller disks and preserving the outer circle. Inside the smaller disks use $f+t f'v$, holomorphic even at the poles of $v$. On the annuli join the formulas by smooth cutoffs. The difference being joined is $O(t^2)$ in $C^1$, and the holomorphic derivative there stays bounded away from zero. Thus the resulting map has Beltrami coefficient of norm $O(t^2)$ supported on the annuli and is holomorphic elsewhere. No new marked points appear: in the disks this follows by compactness, and outside by uniqueness of the flow, with the old points moving by the inverse flow.

Straighten by the normalized Beltrami map preserving the disk. Explicitly reflect the coefficient in the outer circle for a symmetric structure and normalize the sphere solution at $0,R,\infty$; uniqueness gives reflection symmetry. This map is identity plus $O(t^2)$ on compacta by the standard Ahlfors–Bers holomorphic dependence theorem (apply the scalar parameter theorem to the coefficient divided by a fixed multiple of $t^2$, of norm at most one; normalized maps of bounded dilatation are locally uniformly bounded). Composition with its inverse gives the claimed holomorphic competitor and (2). In particular we did not need extension of $f$ to the outer circle.

There can be no such $v$ for which all active $\Re(v(z_i)/z_i)>0$. Separation of a real subspace from the open positive orthant gives weights $w_i\ge0$, summing to one, supported on active points, such that
$$
 \sum w_i\Re(v(z_i)/z_i)=0
$$
for every such field. The fields $v(z)=\lambda-\bar\lambda z^2/R^2$ give $\sum w_i z_i=0$.

For a critical point $x$ use the boundary-tangent field
$$
 v(z)=\frac{\lambda}{z-x}
       -\frac{\bar\lambda z^3}{R^2(R^2-\bar x z)} .
$$
Arbitrary $\lambda\in\mathbb C$ gives
$$
 Q(x)=0,\qquad
 Q(s)=H(s)-R^{-4} H(s/R^2),\qquad
 H(s)=\sum_{w_i>0}\frac{w_i}{z_i(z_i-s)} .
 \tag{3}
$$
If $f'$ has a multiple zero at $x$, differentiating the displayed field in the real direction of $x$ gives an allowed field and hence $Q'(x)=0$ too.

For two positive weights the active points in the sum are antipodal and equally weighted, so $H(s)=1/(z_i^2-s^2)$ and $Q$ has no zero in the disk. If all three weights are positive, the triangle is acute, inscribed in the unit circle with the center inside it. Put $S=a+b+c$. Expansion at infinity, using $\sum w_i/z_i=\sum w_i z_i=0$, gives
$$
 H(s)=-(s-S)/P(s).
$$
Here $|S|<1$: $S$ is the orthocenter, interior to the acute triangle. On $|s|=R$,
$$
 |H(s)|\ge (R-1)/(R+1)^3>R^{-4}\frac{1+1/R}{(1-1/R)^3}\ge R^{-4}|H(s/R^2)|.
$$
Applying Rouché after multiplication by $P$ gives just one zero of $Q$ in the disk, simple. The same comparison on $|s|=2$ holds, with left bound $1/27$ and right bound $R^{-4}(1+2/R^2)/(1-2/R^2)^3$. Thus if any critical point exists it is unique, simple, and satisfies
$$
 |x|<2,\qquad x-S=\epsilon P(x),\qquad
 \epsilon=R^{-4}\frac{x/R^2-S}{P(x/R^2)},\qquad |\epsilon|<10^{-6}.
 \tag{4}
$$

## 3. The logarithmic estimate

We have reduced to
$$
 M(z)=\frac{(z-x)^j e^{L(z)}}{P(z)},\qquad
 j=1\text{ if the critical point exists},\quad j=0\text{ otherwise},
 \tag{5}
$$
with $L$ holomorphic on $|z|<R$. For $j=0$ omit $x$ throughout. We prove the following estimates on $|z|\le1$, assuming $\Re L(z_i)\ge0.69$ at at least one marked point:
$$
 |L'|<0.97\quad (j=1),\qquad
 |L'|<1.30,\qquad |L''|/2<0.07\quad (j=0).
 \tag{6}
$$

On $1<|z|<39$, $F$ maps into $\mathbb C\setminus\{0,1\}$. Use curvature $-1$ and the Hempel–Jenkins estimate for the latter density, see [Kim–Ma–Ma (1.2), (1.3)](https://www.acadsci.fi/mathematica/Vol40/vol40pp875-887.pdf#page=2):
$$
 \lambda_{01}(w)\ge\frac{1}{|w|(K+|\log|w||)},\qquad
 K=\frac{\Gamma(1/4)^4}{4\pi^2}<11/2.
$$
The loose bound follows even by integrating $t^{-3/4}(1-t+t^2/2)$ up to one and using $e^{-1}$ for the gamma integral tail. On the circle of radius $r=23$ the annular density times $r$ is
$$
 B=\frac{\pi/\log39}{\sin(\pi\log r/\log39)}<2
$$
by the strip formula. For example use $3.66<\log39<3.67$, $\log(39/23)>0.527$ and $\sin t\ge t-t^3/6$ at the complementary angle. Schwarz–Pick gives
$$
 r|M|\le B(K+|\log|F||).
$$
The winding numbers of $F$ and $F-1$ are $1,-1$, so $|F|=1$ somewhere on this circle: otherwise one of the winding numbers would vanish or the two would be equal. If $\theta_0$ is such an angle, integrating the bound for the angular derivative of $\log(K+|\log|F||)$ gives
$$
 \log(r|M(re^{i\theta})|)\le\log 11+2\,\operatorname{dist}_{\mathbb T}(\theta,\theta_0),
$$
where the distance is in radians.

Let $W$ be holomorphic in $|z|<r$ with real part the harmonic extension of
$$
 \log(11 r^{2-j})+2\,\operatorname{dist}_{\mathbb T}(\theta,\theta_0)
   +\sum_i\log|1-z_i e^{-i\theta}/r|
   -j\log|1-x e^{-i\theta}/r|.
$$
Then $\Re L\le\Re W$ by (5). We have
$$
 \Re W(0)=\log(11r^{2-j})+\pi<
 \begin{cases}8.68&j=1,\\11.82&j=0,\end{cases}
 \qquad |W'|<0.121,\qquad |W''|/2<0.005
 \quad (|z|\le1).
 \tag{7}
$$
Indeed the triangular term has odd cosine coefficients $-8/(\pi n^2)$ relative to $\theta_0$ and no positive even frequencies. Its holomorphic derivative is bounded by $8/(\pi r(1-r^{-2}))$. Each logarithmic term has holomorphic part $\log(1-\bar z_i z/r^2)$ or its analogue for $x$. Their total derivative bound is $3/(r^2-1)+2/(r^2-2)$ by (4). The second derivative estimate follows from the same series (for the triangular term start at $n=3$).

Put $D=W-L$. Harnack's inequality at the specified marked point gives
$$
 \Re D(0)\le \frac{24}{22}(\Re W(0)+0.121-0.69).
$$
By the Carathéodory coefficient bound, on $|z|\le1$,
$$
 |D'|\le\frac{2r}{(r-1)^2}\Re D(0),\qquad
 |D''|/2\le\frac{2r}{(r-1)^3}\Re D(0).
$$
These and (7) give (6).

## 4. Exclusion of a critical point

In the case $j=1$, write $\sigma_i=-1,1,1$ at $a,b,c$ respectively. By residues and (4),
$$
 e^{L(z_i)}
   =\sigma_i\frac{P'(z_i)}{z_i-x}
   =-\sigma_i\frac{P'(z_i)}{S-z_i}
       \left(1-\epsilon\prod_{k\ne i}(x-z_k)\right).
 \tag{8}
$$
If $A,B,C$ denote the triangle angles, then
$$
 \frac{|P'(a)|}{|b+c|}=\frac{2\sin B\sin C}{\cos A}\ge2
$$
because $\sin B\sin C=\cos A+\cos B\cos C$, and similarly at the other vertices. Thus $\Re L(z_i)\ge\log(2(1-9\cdot10^{-6}))>0.69$ and (6) applies.

For $|z_i|=1$ and acute angles the argument of $-P'(z_i)/(S-z_i)$ equals that of $z_i$ up to a **common** constant. To see it, write $a=e^{it_1},b=e^{it_2},c=e^{it_3}$ in counterclockwise order, relabeling if needed. The three successive gaps are all less than $\pi$. The ratio
$$
 \frac{(a-b)(a-c)}{a(b+c)}
 =\frac{-2\sin((t_1-t_2)/2)\sin((t_1-t_3)/2)}{\cos((t_2-t_3)/2)}
$$
is negative, and likewise cyclically. In (8) the correction factors for $b,c$ differ by at most $3\cdot10^{-6}|b-c|$ and each is within $9\cdot10^{-6}$ of one. Their logarithms near one therefore differ by at most $4\cdot10^{-6}|b-c|$. Since $b,c$ have the same residue sign, the imaginary part of $L(b)-L(c)$ must have absolute value at least
$$
 |\operatorname{Arg}(b/c)|-4\cdot10^{-6}|b-c|
 \ge(1-4\cdot10^{-6})|b-c|.
$$
This contradicts (6).

## 5. Exclusion of the locally univalent case

If $j=0$, residues give $e^{L(z_i)}=\sigma_i P'(z_i)$. At least one $|P'(z_i)|$ is at least two. In fact if two points are antipodal, at least one of them is at distance at least one from the third. In the acute case two successive gaps have size at least $\pi/2$, since their total together with the third gap is $2\pi$ and each is below $\pi$; the two chords thus have product at least two. These are all possibilities by the weight condition in §2. Hence (6) again applies.

Put
$$
 h_0=(b-c)/2,\qquad t=(a-(b+c)/2)/h_0,\qquad u=(L(b)-L(c))/2 .
$$
Then $|u|<1.30$ and the respective exponentials at $a,b,c$ are
$$
 h_0^2(1-t^2),\qquad 2h_0^2(1-t),\qquad 2h_0^2(1+t).
$$
Their ratios give $t=-\tanh u$ and
$$
 L(a)-\tfrac12(L(b)+L(c))=-\log(2\cosh u).
$$
Indeed exponentiating the left side gives $e^u(1+t)/2$, and the imaginary part of the left side has absolute value at most $2\cdot1.30<\pi$ by (6). The logarithm is principal since $\Re\cosh u>0$.

The second divided difference, multiplied by $h_0^2$, thus satisfies
$$
 h_0^2 [a,b,c]L
 =\frac{L(a)-\tfrac12(L(b)+L(c))-tu}{t^2-1}
 =G(-iu),
$$
where
$$
 G(z)=\cos^2 z\,\log(2\cos z)+z\sin z\cos z\qquad (|z|<\pi/2).
$$
We claim $\Re G(z)>0.20$ for $|z|\le1.30$. Indeed write $G(z)=\log 2-\sum_{m\ge1}a_m z^{2m}$ and $\tan z=\sum_{m\ge1} t_m z^{2m-1}$. All $a_m$ are positive. We have $a_1=\log2-1/2$ and
$$
 (2m+2)(2m+1)(2m)a_{m+1}=2t_m-8m a_m
$$
by $G'''+4G'=-2\tan z$. Now $0<8a_1<2t_1=2$, and $0<16 a_2<2t_2=2/3$ by the recurrence. For $m\ge2$ the inequality $0<8m a_m<2t_m$ propagates, since
$$
 8(m+1)a_{m+1}<\frac{8t_m}{(2m+1)(2m)}\le 2t_{m+1}
$$
using $(2m+1)t_{m+1}\ge2t_m$ from $\tan'=1+\tan^2$. Thus $\Re G(z)\ge G(1.30)>0.20$ (use $0.26<\cos(1.30)<0.27$, $\sin(1.30)>0.96$). But the divided difference has modulus at most $\sup |L''|/2<0.07$ by the simplex integral formula along the convex hull, and $|h_0|\le1$. This contradiction completes the exclusion of distinct points.

## 6. A coarse certified bound on the known covering parameter

Here are details verifying (1) without reliance on floating-point computation. By [BE, (7.3), (7.5), (8.3), (8.4), pp. 22–24](https://www.math.purdue.edu/~eremenko/dvi/goldbergconst.pdf#page=22),
$$
 \mu=\tan\big(\pi(1-2\omega_0)/4\big),
$$
where $\omega_0$ is the harmonic measure at zero of one of the two inner circles in the unit disk with two disks of radius $\sqrt2-1$ removed, tangent internally at $\pm1$ and centered on the real diameter. Both inner circles have the same harmonic measure. Map by $z=(1+\zeta)/(\sqrt2(1-\zeta))$. The region becomes
$$
 0<\Re z<1,\qquad \Re(1/(2z))<1
$$
and the evaluation point becomes $1/\sqrt2$. The inner circles correspond to the two boundaries with real part one in the respective coordinates.

Set
$$
 U(z)=\frac1{100000}\left(89384z-1498\frac{z}{z^2-9/4}
                             +76396\frac{z}{z^2-4}\right),\qquad
 W_0(z)=\Re\left(U(z)+U(1/(2z))\right).
$$
This bounded harmonic function vanishes on the imaginary axis except at the ends, and is at most one on both inner boundaries. To check the latter assertion it suffices by symmetry to put $z=1+iy$, $s=y^2$. Then $1-W_0(z)$ has denominator
$$
 25000(s+1)(s+9)(4s+1)(4s+25)(9s+4)(9s+16)(16s+9)(16s+25)
$$
and numerator
$$
 \begin{split}
 B(s)={}&880533504s^8+9201867264s^7+28686482560s^6+36171441080s^5\\
        &+13551109710s^4-6719574449s^3-2055448264s^2+606794595s+2079000.
 \end{split}
$$
Both $B(1/4+t)$ and $(4+t)^8 B(1/(4+t))$ have all coefficients positive by expansion, covering all $s\ge0$. By harmonic comparison (the two exceptional boundary points have harmonic measure zero),
$$
 2\omega_0\ \ge\ W_0(1/\sqrt2)
  =\frac{\sqrt2}{100000}\left(89384+\frac{4\cdot1498-2\cdot76396}{7}\right)
 >0.96749.
$$
Thus $\mu<\tan(0.03251\pi/4)<1/39$, as needed.
