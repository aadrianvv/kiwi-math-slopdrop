# A regular polygon disproves the convex-body Turán conjecture

*Research draft, 13 December 2026. For independent review.*

For a bounded open origin-symmetric convex body $U\subset\mathbb R^d$, write $T(U)$ for the supremum of $\int f$ over continuous positive definite functions supported in $U$, with $f(0)=1$. The same supremum results if support in $\overline U$ is allowed, by dilation. The normalized autocorrelation of $1_{U/2}$ gives $T(U)\ge2^{-d}|U|$. The conjecture is that equality always holds [1, 2].

**Theorem.** Let $K$ be a closed regular $128$-gon centered at the origin in the plane, and let $U=\operatorname{int}(2K)$. Then
$$
T(U)>|K|=\tfrac14|U|.
$$
In particular there are origin-symmetric convex bodies that are not Turán domains.

We use $\widehat h(\xi)=\int h(x)e^{-2\pi i x\cdot\xi}\,dx$, and write $z_y(\xi)=e^{-2\pi i y\cdot\xi}$. Let $g=\widehat{1_K}$. The standard candidate before normalization has Fourier transform $|g|^2$. We construct a perturbed nonnegative integrable transform whose inverse Fourier transform is still supported in $2K$, with a larger value of the transform at the origin and a smaller integral of the transform.

The main step is to find a trigonometric polynomial with **negative mean** which is **strictly positive near the high-frequency zeros** of $g$ in a cone. Products involving the vertex expansion of $g$ would normally put frequencies on $\partial(2K)$, leaving no room to localize. We cancel just those terms using a square whose remaining frequencies are strictly interior.

## 1. A cone expansion

Normalize the circumradius of $K$ to one. Write
$$
N=128,\qquad \theta=2\pi/N,\qquad
v_j=(\cos(j\theta),\sin(j\theta)),\qquad e_j=v_{j+1}-v_j
$$
with indices modulo $N$. Put $\omega=(0,1)$, and for $u$ near $\omega$ set
$$
a_j(u)=\frac{\det(e_{j-1},e_j)}{(u\cdot e_{j-1})(u\cdot e_j)},\qquad
a_j=a_j(\omega)=\frac{\sin\theta}{\cos((j-1/2)\theta)\cos((j+1/2)\theta)} .
$$
No denominator vanishes at $\omega$. The polygon Fourier formula is
$$
4\pi^2 R^2 g(\xi)=\sum_{j=0}^{N-1}a_j(\xi/R)z_{v_j}(\xi)
\qquad(\xi/R\text{ near }\omega). \tag{1}
$$
Indeed, the divergence theorem applied to $\xi e^{-2\pi i x\cdot\xi}$ gives $4\pi^2|\xi|^2 g(\xi)$ as the sum over edges of
$$
\frac{\xi\cdot(e_{j,2},-e_{j,1})}{\xi\cdot e_j}
   (z_{v_j}(\xi)-z_{v_{j+1}}(\xi)).
$$
Collecting the two coefficients at each vertex gives (1).

Define $A=\sum_i a_i z_{v_i}$. In the cone window $|\xi-R\omega|\le\delta R$, the difference between $4\pi^2 R^2g(\xi)$ and $A(\xi)$ is bounded by
$$
\sum_i\sup_{|u-\omega|\le\delta}|a_i(u)-a_i|,
$$
which tends to zero with $\delta$, uniformly in $R$.

## 2. Cancelling all boundary frequencies

Take $J=\{-7,-6,\ldots,7\}$, $L=|J|=15$, and
$$
H=\sum_{j\in J}a_j^{-1}z_{v_j}.
$$
In $H\overline A$ the diagonal terms give the constant $L$. A frequency $v_j-v_i$ is on $\partial(2K)$ precisely when $v_j$ and $-v_i$ lie on a common supporting line of $K$: their midpoint must be a boundary point. Thus $i=j+N/2$ or $j+N/2\pm1$. Since $a_{i+N/2}=a_i$, we have
$$
H\overline A=L+B+I,\qquad
B=\sum_{j\in J}\ \sum_{k=j-1}^{j+1}\frac{a_k}{a_j}z_{v_j+v_k},
$$
where every frequency of $I$ is nonzero and strictly interior to $2K$.

All differences between frequencies of $B$ are **also strictly interior**. Indeed all their summands $v_j,v_k$ have indices in $[-8,8]$. The diameter of this arc of vertices is $2\sin(\pi/8)$, so each difference has norm at most $4\sin(\pi/8)<\sqrt3$. The inradius of $2K$ is $2\cos(\pi/128)>\sqrt3$.

Use $\mathcal M$ for the constant Fourier coefficient of a finite exponential sum, after grouping identical frequencies. A frequency of $B$ occurs at most twice: $2v_j$ has length $2$, while $v_j+v_{j+1}$ has length $2\cos(\theta/2)$ and its direction determines the unordered adjacent pair. For $|k|\le8$,
$$
\sin\theta\le a_k\le \tfrac43\sin\theta,
$$
since $|(k\pm1/2)\theta|<\pi/6$. Thus $|a_k/a_j|\le3/2$ for the terms of $B$. By Cauchy–Schwarz when combining equal frequencies,
$$
\mathcal M |B|^2
\le 2\sum_{j\in J}\sum_{k=j-1}^{j+1}|a_k/a_j|^2
\le 2L(1+2(3/2)^2)=11L.
$$

Now set
$$
P=\left|1+\frac BL\right|^2-\frac2L\operatorname{Re}(H\overline A)+\frac18 .
\tag{2}
$$
This is real and even. Substitution gives
$$
P=-\tfrac78+|B|^2/L^2-(2/L)\operatorname{Re}I.
$$
Hence every frequency of $P$ lies strictly inside $2K$, and
$$
\mathcal M P\le-\tfrac78+\tfrac{11}{15}=-\tfrac{17}{120}<0. \tag{3}
$$
On the other hand, (2) implies $P\ge1/8$ on the zeros of $A$. More precisely
$$
P(\xi)<0\quad\Longrightarrow\quad
|A(\xi)|>\frac{L}{16\|H\|_\infty}>0.
$$
Fix $\delta>0$ small enough in §1 that the approximation error is less than half this lower bound. We obtain a constant $c>0$ with
$$
|\xi-R\omega|\le\delta R,\ P(\xi)<0
\quad\Longrightarrow\quad |g(\xi)|\ge c R^{-2}. \tag{4}
$$

## 3. A bandlimited perturbation

Write $\operatorname{sinc}(t)=\sin(\pi t)/(\pi t)$, extended continuously at zero. Use
$$
W(\xi)=\prod_{j=1}^2\operatorname{sinc}(\xi_j)^{16},\qquad
w_0(\xi)=\prod_{j=1}^2\left[
\operatorname{sinc}(\xi_j/10)^2+
\operatorname{sinc}(\xi_j/10-1/2)^2\right].
$$
Both are nonnegative and integrable. Their Fourier supports are contained respectively in $[-8,8]^2$ and $[-1/10,1/10]^2$ by the interval transform and convolution. Moreover
$$
W(\xi)\ll (1+|\xi|)^{-16},\qquad
w_0(\xi)\gg (1+|\xi|)^{-4},
$$
the latter by $\sin^2+\cos^2=1$ in each coordinate.

For large $R$ set
$$
W_R(\xi)=W((\xi-R\omega)/\sqrt R),\qquad
G_R(\xi)=w_0(\xi)+P(\xi)W_R(\xi),\qquad
F_R(\xi)=|g(\xi)|^2+R^{-5}G_R(\xi).
$$
We record the three needed properties.

**Support and integral.** The Fourier support of $W_R$ is contained in $[-8/\sqrt R,8/\sqrt R]^2$. Every frequency of $P$ is a fixed interior point of $2K$; hence for sufficiently large $R$ the Fourier support of $G_R$ is in $\operatorname{int}(2K)$. Moreover that shrinking square misses every nonzero frequency of $P$. Consequently
$$
\int G_R=\int w_0+R(\mathcal M P)\int W<0
$$
by (3). Also $G_R(0)\to w_0(0)>0$.

**Nonnegativity in the cone window.** If $P\ge0$, there is nothing to prove. Otherwise (4) gives
$$
F_R\ge c^2R^{-4}-R^{-5}\|P\|_\infty\|W\|_\infty>0
$$
for large $R$.

**Nonnegativity outside the window.** If $D=|\xi-R\omega|>\delta R$, then $1+|\xi|\ll_\delta D$. Thus
$$
W_R(\xi)\ll R^8D^{-16}
 \ll_\delta R^{-4}(1+|\xi|)^{-4}
 \ll_\delta R^{-4}w_0(\xi).
$$
It follows that $G_R\ge0$ there for all sufficiently large $R$. In particular no control of the zeros of $g$ outside the window is needed.

## 4. Conclusion

Replace $F_R$ by $\widetilde F_R(\xi)=(F_R(\xi)+F_R(-\xi))/2$ to make it even. This preserves nonnegativity, the value at zero and the integral. The inverse Fourier transform $f_R$ of $\widetilde F_R$ is continuous, real and positive definite, and supported in $2K$ since the inverse transform of $|g|^2$ is the autocorrelation of $1_K$. Plancherel and the preceding strict inequalities give
$$
0<f_R(0)=\int F_R<|K|,\qquad
\int f_R=F_R(0)>|K|^2.
$$
Thus $\int f_R/f_R(0)>|K|$. For $\lambda<1$ sufficiently close to one, $f_R(x/\lambda)/f_R(0)$ still has integral greater than $|K|$ and has support in $U$. This proves the theorem. $\square$

The same argument works for every even $N\ge128$, with constants allowed to depend on $N$. When $N\equiv 2\pmod4$, rotate $\omega$ by $\theta/2$ so that no denominator vanishes. The cosine arguments in the coefficient formula become $(j-1)\theta$ and $j\theta$, so the bound for $|j|\le8$ still holds. It also gives counterexamples in every higher dimension by taking products with intervals and their normalized tent functions. The result is a strict lower bound, not an evaluation of the exact Turán constant.

The [companion proof](OPEN-DENSE.md) strengthens this to open-dense failure in each dimension $d\ge2$.

The [complete planar classification](ALL-POLYGONS.md) covers every centrally symmetric convex polygon: equality holds exactly for parallelograms and centrally symmetric hexagons.

## References

1. M. N. Kolountzakis and Sz. Gy. Révész, [On a problem of Turán about positive definite functions](https://arxiv.org/pdf/math/0204086#page=2), §0, especially the discussion of non-Turán domains on p. 2.
2. M. N. Kolountzakis, N. Lev and M. Matolcsi, [The Turán and Delsarte problems and their duals](https://arxiv.org/pdf/2510.10172#page=2), §1, p. 2. The open question concerns positive definite functions with **support** constrained to a convex body; the Delsarte problem has a different sign constraint.

## Prior-work distinction

L. Eriksson’s [December 2026 paper](https://airr.science/papers/ARR-2026-5NDWACFBKS97ES1R/) gives a discrete counterexample in Theorem 4, for a 32-point subset of the integer lattice. Its continuous results give upper bounds for the Turán problem and a lower bound for the different Delsarte problem; it explicitly leaves the continuous half-volume question open. Our witness is positive definite on the plane, with continuous compact support. The exact value is not evaluated here. The continuous octagon itself is resolved negatively in the separate [octagon proof](OCTAGON.md).
