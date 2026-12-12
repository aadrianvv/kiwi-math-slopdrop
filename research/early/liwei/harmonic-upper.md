# The matching variance upper bound

In the notation of [the fourth-order lower bound](harmonic.md) we prove $\operatorname{Var}N=O(n^2\log n)$. Thus the sharp order is $n^2\log n$.

Write $L_z=\sqrt{1+n|z|^2}$ and use the local coordinates there, with $r=|z|$ and $s=|v|=\sqrt n|z-w|/|1+\bar z w|$. Write $I(z)=nL_z/2$ for the intensity and $I_2(z,w)$ for the ordered factorial pair intensity, both relative to spherical probability measure. By two-point Kac–Rice, for $z\ne w$,
$$
  I_2(z,w)=I(z)I(w)\frac{\mathbf E_0[|D_z D_w|]}{1-K(z,w)^2}.
$$
Here $D_z,D_w$ are the determinants of the standardized two-row gradients at each point, and $\mathbf E_0$ conditions on all four field values being zero. Indeed each of the two independent fields has value covariance determinant $1-K^2>0$. As in the one-point argument this formula also follows by the area formula. To spell this out, on any patch of ordered points away from the diagonal use four real Gaussian coefficients with invertible evaluation matrix $M(z,w)$ there, conditioning on the others. Such patches cover all pairs by nonsingularity of the value covariance. Solve the value equations for these coefficients as a function of $(z,w)$. The absolute Jacobian of this function is the product of the original absolute Jacobians divided by $|\det M|$, by implicit differentiation. Integration against the coefficient density gives the stated formula. Use a countable disjoint refinement of the patches.

We will bound
$$
      \operatorname{Var}N=\mathbf EN+\iint (I_2-I(z)I(w))\,d\sigma(z)d\sigma(w).
$$
Conditioning only decreases variances, so $\mathbf E_0[|D_zD_w|]\le C$ by Gaussian moments.

## Distances $s\ge1$

For any fixed $k$ and sufficiently large $n$ we have
$$
      |I_2-I(z)I(w)|\le C_k n^2 L_zL_w (1+s)^{-k}.                \tag{1}
$$
In fact the cross covariances of the standardized values and derivatives are $O((1+s)^2 A(v))$. To see this, differentiate the complex kernel before taking its real part. Its absolute value is $A(v)$. A logarithmic derivative in either standardized coordinate at $z$ is bounded in modulus by $1+s$ by the local covariance formula, using $|\partial_y\phi(0)|/L_z\le1$ and $\partial_x\phi(0)=0$. This applies likewise at $w$ by symmetry. A mixed logarithmic derivative differentiates only $n\log(1+z\bar w)$ and has modulus at most
$$
      (1+|z|^2)(1+|w|^2)/|1+z\bar w|^2=1+s^2/n
$$
by the coordinate speeds at zero. This proves the covariance bound, with the antipodal case obtained by continuity. For $s$ larger than an absolute constant the conditional gradient covariance thus differs from identity by $O((1+s)^2 A(v))$, by the Gaussian conditioning formula. Coupling to standard normals by its positive square root gives the same error in the expectation of the absolute determinant product by Cauchy–Schwarz and Gaussian moments. At independence that expectation is one. On remaining bounded $s\ge1$ the denominator is bounded below. Polynomial decay of arbitrary fixed order follows from the definition of $A$ for sufficiently large $n$.

The integral of the right side in (1), with $k=6$, is $O(n^2\log n)$. Indeed $(1+s)^{-6}$ has row mass $O(1/n)$ by the local area formula. On $|z|\le\sqrt n$ the squared $L^2(d\sigma)$ norm of $L_z$ is $O(n\log n)$, so Cauchy–Schwarz gives the bound for pairs both in this region. The remaining cap has $\int L_z d\sigma(z)=O(1)$. Two points in the cap cost $O(n^2)$ even discarding decay, and for mixed pairs the first region has $L_z\le2n$, so the row mass bound suffices.

## Distances $0<s\le1$

Here $1-K^2\gg s^2+\sin^2\phi(v)$. We claim
$$
       \mathbf E_0[|D_z D_w|]\ll \min(1,L_z^2 s).                    \tag{2}
$$
It suffices to treat $s\le 1/(4 L_z^2)$. Along the segment $[0,v]$, every second partial derivative of $f(w(t))$ has $L^2$ norm at most $C L_z^2$. Indeed the field in law is the real part of a standard circular Gaussian polynomial with kernel $(1+t\bar v/n)^n$ multiplied by $\sqrt2 A(t)e^{i\phi(t)}$. The polynomial and its first two partial derivatives have bounded second moments on the unit disk by the binomial series and $\binom nj n^{-j}\le1/j!$. The derivatives of $A$ are bounded there, while on this segment $|rt/\sqrt n|\le1/4$, so the first and second phase derivatives are $O(L_z)$ and $O(L_z^2)$ respectively. Taylor's estimate in mean square now bounds the $L^2$ norm of the error in
$$
       f(w(v))-f(z)=xU_1+yL_z U_2+\text{error}
$$
by $C L_z^2 s^2$, where $v=x+iy$. The conditional standard deviation of the projection of $U$ on $(x,yL_z)$ normalized to unit length is therefore at most $C L_z^2s$, since the two values are fixed and $|(x,yL_z)|\ge s$. This applies to the other field as well. Expand $D_z$ along that direction and its orthogonal complement, then use Gaussian moments and Cauchy–Schwarz to prove (2).

The near-diagonal integral of $I_2$ is thus at most
$$
    C n\int L_z^2 B(r)\,d\sigma(z),\quad
    B(r)=\int_{|v|\le1}\frac{L_w}{L_z}
       \frac{\min(1,L_z^2s)}{s^2+\sin^2\phi(v)}\,d^2v .
$$
For $r\le 2/\sqrt n$ we have $L_z,L_w=O(1)$ and $B(r)=O(1)$. Otherwise put $a=r/\sqrt n$, so $L_z\asymp na$ and $L_w/L_z\ll1/|1-av|$ by the coordinate formula.

Split into annuli $h/2<s\le h$ with $h=1,1/2,\ldots$. Substitute $1-av=u e^{i\theta}$, $u\ge0$, $-\pi\le\theta\le\pi$. The area element divided by $|1-av|$ becomes $a^{-2}du\,d\theta$. The possible radii lie within $ah$ of 1 and the angles in an interval of length $O(\min(1,ah))$, taking the full circle if $ah\ge1/2$. On any interval of length $b$,
$$
   \int\frac{d\theta}{h^2+\sin^2(n\theta)}
           \ll \frac{b+1/n}{h},
$$
by covering with periods and integrating near the simple zeros of sine. Since $\phi=-n\theta$, the annular contribution to $B$ is at most
$$
     C\min(1,L_z^2 h)\left(\min(h,1/a)+\frac1{na}\right).
$$
The sum of the terms with $1/(na)$ is $O((1+\log L_z)/L_z)$. Summing the others directly yields
$$
 B(r)\ll
 \begin{cases}
  1,&a\le1,\\
  (1+\log a)/a,&a>1,
 \end{cases}
$$
including the preceding small-$r$ case. Thus the part $r\le\sqrt n$ costs $O(n^2\log n)$ as before, and the rest costs $O(n^2\int_1^\infty(1+\log a)a^{-2}da)=O(n^2)$. This proves the upper bound because $\mathbf EN=O(n^{3/2})$ by the one-point intensity.
