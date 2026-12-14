# A dimension-uniform lower bound for the classical covering product

**Research draft, pending independent review.**

Write $c_n$ for the infimum over convex bodies and full lattices of
$
 \mathcal C(K,\Lambda)=\frac{\operatorname{vol}_n(K)}{\det\Lambda}
 \prod_{i=1}^n\mu_i(K,\Lambda),
$
where the $\mu_i$ are the classical covering minima. This is the quantity of [González Merino–Henze, Problem 1.2 and Conjecture 4.7](https://arxiv.org/pdf/1605.00443). The [companion counterexample](PROOF.md) and the argument below give
$
 e^{-O(n)}n^{-a n}\ \le\ c_n\ \le\
   n^{-n/4}\exp(O(n\log\log(3n))),\qquad
 a=\tfrac12\int_0^{1/2}\frac{-\log(1-x)}x\,dx
 =\tfrac12\operatorname{Li}_2(1/2)=0.29112\ldots .
$
Thus the scale is $n^{-\Theta(n)}$. We do not determine the leading exponent.

## 1. Reduction to determinants with only exponential loss

Let $v_j$ be the volume of the Euclidean unit ball in dimension $j$. By [Vritsiou, *Regular ellipsoids and a Blaschke–Santaló-type inequality for projections of non-symmetric convex bodies*, Theorem 2](https://arxiv.org/pdf/2303.17753#page=2), with fixed regularity parameter $1/3$, we may put an arbitrary convex body $K$ in affine position such that
$
  \max\{N(K,tB_2^n),N(B_2^n,tK)\}
            \le\exp(Dn/t^{1/3})\quad(t>D^3),
$
with $D>1$ absolute and $N$ the covering number by translates. Apply the linear part also to the lattice. Translation of the body and simultaneous invertible linear changes preserve the product, as does rescaling the lattice alone. Thus additionally assume $\det\Lambda=1$.

Taking $t=(2D)^3$ in the second covering bound gives $\operatorname{vol}_n(K)\ge c^n v_n$. For each $i$-space $E$ take $t=(2Dn/i)^3$ in the first bound and project the cover to obtain
$
            \operatorname{vol}_i(\pi_E K)^{1/i}
               \le C(n/i)^3 v_i^{1/i}.
$
Here and below $c,C$ denote positive absolute constants.

Let $L=\Lambda^*$ and let $D_i(L)$ denote the least covolume of a rank-$i$ subgroup of $L$. This least positive value exists by discreteness of the exterior-power lattice; a minimizing subgroup is saturated since otherwise saturation strictly lowers its determinant. Put $\alpha_i(L)=D_i(L)^{1/i}$. For $E$ spanned by a minimizing subgroup, $\pi_E\Lambda$ is a lattice and its dual is $E\cap L$, the minimizing subgroup. Indeed, inner products with a lattice basis of $E\cap L$ are integral on $\pi_E\Lambda$, so this spanning projection is discrete, and the dual identity follows by pairing. Hence $\det(\pi_E\Lambda)=1/D_i(L)$.

Covering the quotient requires volume at least the covolume of its lattice, by integrating over a fundamental domain. Thus
$
 \mu_i(K,\Lambda)\ge
  \frac{c(i/n)^3}{v_i^{1/i}\alpha_i(L)}.
$
Multiplying and using $v_i^{1/i}\asymp i^{-1/2}$ and $n!/n^n\ge e^{-n}$ yields
$
 \mathcal C(K,\Lambda)\ge
       c^n\left(\prod_{i=1}^n\alpha_i(L)\right)^{-1}.             \tag{1}
$
In particular the passage to arbitrary bodies costs only a constant to the power $n$ in this determinant argument.

## 2. Estimating the simultaneous Rankin product

We recall the usual elementary Rankin estimate (compare [Nguyen, *Hermite's Constant and Lattice Algorithms*, (1.13)](https://www.di.ens.fr/~pnguyen/Nguyen_HermiteConstant.pdf#page=17)). For a unimodular lattice $L$ set $D_0=1$. Project away a saturated minimum-covolume rank-$j$ subgroup. Extending its basis to a basis of $L$ shows the projected lattice has covolume $1/D_j$. By Minkowski's first theorem it has a nonzero vector of length at most $C\sqrt n\,D_j^{-1/(n-j)}$. Adjoining a lift shows
$
              D_{j+1}\le C\sqrt n\,D_j^{1-1/(n-j)}.
$
Dividing the logarithmic recursion by $n-j-1$ and summing gives
$
             \log D_i(L)\le(n-i)\log(C\sqrt n)
                         \sum_{r=n-i}^{n-1}\frac1r\quad(i<n).
$
Also $D_{n-i}(L)=D_i(L^*)$: the annihilator of a saturated subgroup in the dual is the dual of the orthogonal projection lattice and hence has the same covolume as the subgroup, and passing to the annihilator is involutive.

Pair ranks $i$ and $n-i$ for $1\le i\le n/2$. The two bounds together give
$
 \log\alpha_i(L)+\log\alpha_{n-i}(L)
       \le \log(C\sqrt n)\frac ni\sum_{r=n-i}^{n-1}\frac1r .
$
Count the central pair with half weight if $n$ is even, and note $\alpha_n=1$. On this range the harmonic sum is $-\log(1-i/n)+O(i/n^2)$, uniformly by comparison with the integral on each unit interval. Since $-\log(1-x)/x$ extends smoothly to $[0,1/2]$, the paired sum gives
$
 \sum_{i=1}^n \log\alpha_i(L)
       \le \log(C\sqrt n)\left(n\int_0^{1/2}\frac{-\log(1-x)}x\,dx+O(1)\right)
       =a n\log n+O(n).
$
Insert this in (1) to obtain the asserted lower bound.

