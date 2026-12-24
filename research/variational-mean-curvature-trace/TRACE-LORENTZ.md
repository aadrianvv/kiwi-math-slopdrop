# The Lorentz scale for variational mean curvature

An extension of [TRACE.md](TRACE.md), using its local constructions and notation. Write $m=d-1$ and let $\Omega\subset\mathbb R^d$ be bounded open with Lipschitz boundary. For $1<p<\infty$ and $0<b\le\infty$, put
$$
             q=p+1,\qquad c=bq/p,\qquad
             d\omega(X,Y)=|X-Y|^{2-m}\,d\mathcal H^m(X)d\mathcal H^m(Y),
$$
using $c=\infty$ if $b=\infty$. The measure is taken off the diagonal on $\partial\Omega\times\partial\Omega$.

**Theorem.** A global variational mean curvature in $L^1\cap L^{p,b}(\mathbb R^d)$ exists if and only if
$$
                  \frac{|\nu(X)-\nu(Y)|}{|X-Y|}
                                   \in L^{q,c}(d\omega).
 \tag{L1}
$$
One may again choose a compactly supported VMC calibrated as in TRACE. In particular the weak-$L^p$ criterion uses weak $L^{p+1}$ on the indicated measure, not a strong fractional norm. At $b=p$ this recovers TRACE exactly. For convex bodies (L1) is also equivalent to $H_K\in L^{p,b}(K)$ in the notation of [TRACE-CONVEX.md](TRACE-CONVEX.md).

The use of Lorentz spaces of weighted difference quotients as smoothness spaces is classical here: compare [Domínguez, Seeger, Street, Van Schaftingen and Yung, §1 and Theorem 1.3](https://arxiv.org/pdf/2112.05539#page=5), with first differences, $\gamma=2$ and smoothness $s=1-2/q$. We use the explicit difference test (L1) directly, with no appeal to an identification with another scale of spaces.

## 1. Preliminaries

For a function $V$ on a measure space write $M_V(\lambda)=\mu\{|V|>\lambda\}$. We use the equivalent dyadic Lorentz test
$$
     V\in L^{a,h} \quad\Longleftrightarrow\quad
      \big(2^{ka}M_V(2^k)\big)_{k\in\mathbb Z}\in\ell^{h/a} .
 \tag{L2}
$$
This follows by integrating the distribution function on consecutive dyadic intervals, or taking suprema for $h=\infty$. Constants in the threshold may be changed freely. Convolution by an exponentially decreasing sequence acts boundedly on all $\ell^u$, $0<u\le\infty$, by the triangle inequality or subadditivity of the $u$-th power.

We use the following elementary interpolation rule. A positive linear averaging or summation operator bounded on $L^{a_0}$ and $L^{a_1}$ between its input and output measures is bounded on $L^{a,h}$ for $1\le a_0<a<a_1<\infty$, $0<h\le\infty$. Indeed split the input at $2^k$, use Chebyshev with $a_0$ above this level and $a_1$ below, and divide the input ranges into dyadic shells. Then $2^{ka} M_{\rm out}(2^{k+1})$ is bounded by a constant times
$$
    \sum_{j\ge k}2^{-(j-k)(a-a_0)}2^{ja} M_{\rm in}(2^j)
      +\sum_{j<k}2^{-(k-j)(a_1-a)}2^{ja} M_{\rm in}(2^j).
$$
One can first truncate nonnegative inputs, then pass by monotone convergence. We also use for $a>1$
$$
          \lambda^{a-1}\int_{|V|>\lambda}|V|
              \ \le\ 2\sum_{j\ge0}2^{-j(a-1)}
                                 (2^j\lambda)^a M_V(2^j\lambda).
 \tag{L3}
$$
The same bounds apply to finite sums up to fixed changes of thresholds by a union bound.

On a chart $y=f(x)$ with $g=\nabla f$, (L1) is equivalent locally to
$$
             Z(x,h)=|g(x+h)-g(x)|/|h|\ \in L^{q,c}
                         (|h|^{2-m}\,dh\,dx)
 \tag{L4}
$$
on pairs in a smaller base chart. This follows by the bi-Lipschitz changes in TRACE §2 and comparability of the measures. Away from the diagonal all tests are automatic on bounded charts. As there, cutoff and extension by zero give a global compactly supported graph function for sufficiency, with (L4) on $|h|\le1$: the cutoff errors in the quotient are bounded with bounded base support, and the $h$ measure on that ball is finite. Smooth mollification preserves a uniform bound for (L4), since the quotient is bounded by convolution in $x$ with a probability kernel, bounded on every $L^a$, $a\ge1$, and we may apply the interpolation rule.

## 2. Sufficiency

Use the fields and the smooth approximations in TRACE §3, with the kernel there chosen to have finite second moment. On $x\in U$ in a bounded base region and $0<r<1$ use the measure $d\mu=dx\, r\,dr$. We claim
$$
                  A=a_r(x)/r,\quad B=b_r(x)/r
                                    \ \in L^{q,c}(d\mu)
 \tag{L5}
$$
uniformly in the approximations. By the weighted variance comparison with $g(x)$,
$$
 A^2\le C+\int \varphi_r(h)\frac{|h|^2}{r^2}\,
                     Z(x,h)^2{\bf1}_{|h|\le1}\,dh .
$$
Larger $|h|$ are absorbed by bounded slope and the kernel moment. The displayed positive operator acting on $Z^2$ maps $L^\infty$ to $L^\infty$ by that moment, and $L^1(|h|^{2-m}\,dh\,dx)$ to $L^1(d\mu)$ since
$$
                \int_0^1\varphi_r(h)|h|^2\,\frac{dr}{r}
                                      \le C|h|^{2-m}.
$$
It is thus bounded on all $L^a$, $1\le a<\infty$, by Jensen with bounded kernel mass. Interpolate at $q/2>1$ with second index $c/2$ and use (L4). This proves (L5) for $A$. The identity $B(x,r)=\int_0^1 A(x,vr)\,dv$ defines an operator bounded on $L^a(d\mu)$ for every $a>2$ by Minkowski and $\int_0^1 v^{-2/a}\,dv<\infty$. Interpolation gives (L5) for $B$ too.

Put $V=A+B$. The physical divergence of TRACE §3 is bounded by $C V$, and physical volume by $C A\,d\mu$. Thus its distribution in the local slab satisfies
$$
         \lambda^p M_H(C\lambda)\le C\lambda^{q-1}
                                             \int_{V>\lambda} V\,d\mu .
$$
By (L2)–(L3) and $c/q=b/p$ this gives a uniform $L^{p,b}$ bound. On the bounded neighborhood pass to a weak limit in any fixed $L^{p_0}$, $1<p_0<p$, as in TRACE §4. The Lorentz bound passes as well: for weak convergence $H_i\rightharpoonup H$, test against the sign of $H$ on $\{|H|>\lambda\}$ to obtain
$$
        (\lambda/2)M_H(\lambda)
             \le \liminf_i\int_{|H_i|>\lambda/2}|H_i| .
$$
Apply (L3) with $a=p$ and Fatou in (L2), or take suprema for the weak case. The trace and gluing argument of TRACE §4 needs only the $L^{p_0}$ bound and adds bounded compactly supported terms, proving sufficiency.

## 3. Necessity: the critical bad balls

Use TRACE §5, specifically its comparison (8), with $H$ locally in $L^{p_0}$ as above. Retain its $U,D,E(x,r),a(x,r),w_{x,r}$; then $D\in L^{p,b}(dy\,dt)$ by the two vertical shifts. With $0<\theta<1/4$ to be fixed and $r_j=r_0\theta^j$, $j\ge0$, define
$$
       A_j(x)=a(x,r_j)/r_j,\qquad
       W(\lambda)=\sum_{j\ge0} r_j^2
                           |\{x\in U:A_j(x)>\lambda\}|.
$$
By (8), $A_{j+1}\le C A_j+C\theta^{-1-m/2}E(x,r_j)^{1/2}/r_j$ with $C$ independent of $\theta$. Take a fixed dyadic $L>2C$ and define
$$
              B_j=\{x\in U:A_{j+1}(x)>L\lambda,\ A_j(x)\le\lambda\}.
$$
Then $E(x,r_j)\ge c_\theta\lambda^2 r_j^2$ on $B_j$. We prove
$$
 \lambda^2\sum_{j\ge0}r_j^2|B_j|
           \le C_\theta\sum_{\ell\in\mathbb Z}
                   \int_{\{D>\delta_\theta\,2^{|\ell|/2}\lambda\}}D\,dy\,dt
 \tag{L6}
$$
for some $\delta_\theta>0$.

Indeed sum $\int_{B_j}E(x,r_j)\,dx$. Split its $t$-integration into
$$
             2^\ell\lambda r_j^2\le t<2^{\ell+1}\lambda r_j^2 .
$$
For $x\in B_j$ the portion where $t<|w_{x,r_j}(y)|$ has measure, averaged over $y\in B_{r_j}(x)$ and integrated in $t$ in this interval, at most
$$
              C\,2^{-|\ell|}\lambda r_j^2 .
$$
This uses the interval length for $\ell\le0$; for $\ell>0$ use (6) of TRACE and $a(x,r_j)\le\lambda r_j$ to bound the fraction in $y$ by $C2^{-2\ell}$. Hence the whole part with $D\le\delta_\theta 2^{|\ell|/2}\lambda$, summed in $\ell,j$, contributes at most $C\delta_\theta\lambda^2\sum_j r_j^2|B_j|$. Choose $\delta_\theta$ small and absorb it into the lower bound on $E$. For the remaining part, remove the restriction on $w$, apply Fubini, and bound the integral of the ball averaging kernel over centers $x\in B_j$ by one. At each fixed $\ell$ the indicated $t$-intervals are disjoint in $j$, giving exactly the right-hand control in (L6).

Set $F(\lambda)=\lambda^q W(\lambda)$. The initial $A_0$ is bounded. Splitting $\{A_{j+1}>L\lambda\}$ according to $A_j>\lambda$ or $x\in B_j$ and using (L6) gives
$$
 F(L\lambda)
 \le C\lambda^q{\bf1}_{\lambda\le C_0}
       +L^q\theta^2 F(\lambda)
       +C_\theta \lambda^{p-1}\sum_{\ell\in\mathbb Z}
                 \int_{\{D>\delta_\theta2^{|\ell|/2}\lambda\}}D .
 \tag{L7}
$$
Choose $\theta$ so that $L^q\theta^2<1/2$. At dyadic $\lambda$ the first and last terms lie in $\ell^{b/p}$ over levels: for the last use (L3) at $a=p$, gaining the factor $2^{-|\ell|(p-1)/2}$ and a shift of the level up to a fixed threshold change. These exponentially summable weights also work for $b/p<1$ by the corresponding power subadditivity. Iterate (L7) toward lower dyadic levels; the remaining term tends to zero since $W\le |U|\sum_j r_j^2$. A geometric convolution thus gives $F(2^k)\in\ell^{b/p}$ in $k$, i.e.
$$
        (x,j)\mapsto A_j(x)\in L^{q,c}
                       \left(dx\sum_{j\ge0}r_j^2\delta_j\right).
 \tag{L8}
$$

For $x,y\in U$ with $r_{j+1}<|x-y|\le r_j$, telescoping as in TRACE §7 gives almost everywhere
$$
              \frac{|g(x)-g(y)|}{|x-y|}
                     \le C_\theta\sum_{\ell\ge0}\theta^\ell
                                           (A_{j+\ell}(x)+A_{j+\ell}(y)).
$$
The operator $\sum_{\ell\ge0}\theta^\ell A_{j+\ell}$ is bounded on every $L^a$ of the measure in (L8) for $a>2$, by Minkowski and the geometric sum of $\theta^{\ell(1-2/a)}$. Interpolate at $q>2$. The pair measure on the $j$-th shell, integrated in either coordinate with the other fixed, is bounded by $C r_j^2$ since its density is $|x-y|^{2-m}$. Thus (L8) implies the local test (L4), proving necessity.

Finally, for convex bodies use (C2) of TRACE-CONVEX and
$$
            \lambda |\{H_K>2\lambda\}|
                 \le \int_K(H_K-\lambda)_+
                 \le \int_{\{|G|>\lambda\}} |G|
$$
for any global $G$. By (L3) this preserves the Lorentz bound. Conversely the zero extension of $H_K$ suffices for the local comparisons by (C3) of TRACE-CONVEX and bounded outward minimality. This proves the canonical assertion.
