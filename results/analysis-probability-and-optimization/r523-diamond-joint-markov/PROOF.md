# Diamond zero restrictions: sharp joint Markov factors and the critical angle

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r523.md). This is not peer review or formal verification.

[Erdélyi, *Markov-type inequalities for constrained polynomials with complex coefficients*, Remark 2.4, p. 5 of the author's copy](https://people.tamu.edu/~terdelyi/papers-online/kiskor_rev.pdf#page=5) discusses the conjectured factor $C_k n^{2-\alpha}$ for at most $k$ zeros in a diamond with endpoint angles $\pi\alpha$. The qualification that $C_k$ depend only on $k$ is important. For each **fixed** nondegenerate diamond the proposed order in $n$ is right. A literal constant uniform in angle is not possible for complex coefficients, even for $k=0$. We obtain the joint order in all three parameters.

For prior scope, the fixed-angle, zero-exception case is due to [Halász (1999)](https://www.sciencedirect.com/science/article/pii/S0021904599933634); see [Erdélyi's survey, pp. 123–124](https://static.renyi.hu/~dezso/panorama/erdelyi.pdf#page=5) for the statement and the critical complex $O(n\log n)$ estimate. For the **unit disk** instead of a diamond, the real and complex orders $n(k+1)$ and $n\max(k+1,\log n)$ are already recorded in Erdélyi's (1.1) and Theorem 2.1, respectively. In particular the logarithmic phenomenon is not new in itself. Below the lower construction exhibits the obstruction for genuine diamonds with angles tending to $\pi$.

## 1. Result

Use coordinates $0\le t\le2$ (translate $[-1,1]$). Set
$$
 0<\alpha<1,\qquad \theta=\pi\alpha/2,\qquad
 \lambda=2-\alpha,\qquad \beta=1/\lambda.
$$
The forbidden open diamond is
$$
 D_\alpha=\{u+iv:0<u<2,\ |v|<\tan\theta\,\min(u,2-u)\}.
$$
Also allow $\alpha=1$ with the convention that $D_1$ is the open vertical strip $0<u<2$. For integers $n\ge1$, $0\le k\le n$, let $M_\mathbb F$ be the supremum of $\|p'\|/\|p\|$ for nonzero polynomials over $\mathbb F$ of degree at most $n$ with at most $k$ roots in $D_\alpha$ counted with multiplicity. The norms are uniform on $[0,2]$. Write
$$
 m=k+1,\qquad T=\min\{\log(en),1/(1-\alpha)\},
$$
with infinite second entry for $\alpha=1$. Then with absolute comparison constants,
$$
 \boxed{\displaystyle
 M_\mathbb R\asymp n^\lambda m^\alpha,\qquad
 M_\mathbb C\asymp n^\lambda(m^\alpha+T).}
 \tag{1}
$$
The lower bounds hold already with $|p'(0)|$ in the numerator. With an empty forbidden open region at $\alpha=0$, the order $n^2$ is classical.

## 2. Mellin estimate at a real anchor

Put $c=\cos\theta=\sin(\pi(\lambda-1)/2)$. For $v>0$ and real $\psi$ define
$$
 K(v,\psi)=\int_1^\infty\log |1+v e^{i\psi}s|\,\frac{ds}{s^{1+\beta}}.
$$
We use the following bounds with absolute constants:
$$
\begin{aligned}
 K(v,\psi)&\ge c_0\log(1+v)&&(\cos\psi\ge-c),\\
 K(v,\psi)&\ge c_0\log(1+v)-C&&(\text{all }\psi),\\
 K(v,\psi)&\ge-C v^\beta\left[1+\min\{\log(1/v),1/(1-\beta)\}\right]
 &&(0<v\le1/4,\ \text{all }\psi).
\end{aligned}
\tag{2}
$$
For the first, take the smallest allowed cosine. When $\beta<1$ we have
$$
 \int_0^\infty \log |1-e^{i\theta}s|\,s^{-1-\beta}\,ds=0 .
 \tag{3}
$$
Indeed for $b$ off the nonpositive real axis the integral with $\log(1+bs)$ instead is $\pi b^\beta/(\beta\sin(\pi\beta))$ by integration by parts, the beta integral and analytic continuation. Take real parts at $b=-e^{i\theta}$, using $\beta(\pi-\theta)=\pi/2$. If $v\le2c$, the omitted integral from $0$ to $v$ in (3) is nonpositive, and on $[0,v/2]$ the logarithm is at most $-cs/2$. Thus $K(v,\psi)\gtrsim cv/(1-\beta)\gtrsim v$. For $2c\le v\le4$ the integrand is nonnegative and integration where $4\le vs\le8$ gives $\gtrsim v^\beta$. This includes $\beta=1$. For $v\ge4$ use $|1+v e^{i\psi}s|\ge v/2$. The last two assertions follow by using $|1-vs|$ for a lower estimate and substituting $u=vs$: the negative part of $\log|1-u|$ is $O(u)$ up to $1/2$ and integrable on $[1/2,2]$.

Normalize $\|p\|=1$. Choose $y\in[0,1]$ with $p(y)\ne0$ and put $L=-\log|p(y)|$. For a root $a$ write
$$
 v_a e^{i\psi_a}=\frac{h}{y-a},\qquad
 h=\frac1{100}(m/n)^\lambda .
$$
Call roots outside the open diamond ordinary, the rest exceptional. If $|y-a|<1/4$ and $a$ is ordinary then $\cos\psi_a\ge-c$. Indeed for $\operatorname{Re}a>y$ we have $\min(\operatorname{Re}a,2-\operatorname{Re}a)\ge\operatorname{Re}a-y$ in this range.

Summing the integrals in (2) gives
$$
 \sum_a K(v_a,\psi_a)
 =\int_1^\infty \log\left|\frac{p(y+hs)}{p(y)}\right|
       \frac{ds}{s^{1+\beta}}
 \le C(L+n h^\beta).
 \tag{4}
$$
On $hs\le1$ use the norm bound; farther out use $|p(y+hs)|\le(C hs)^n$ by the classical exterior Chebyshev bound, also valid for complex coefficients by projection. For roots with $|y-a|\ge1/4$, we have $v_a\le4h\le 1/4$; their total negative contribution is at most $C n h^\beta T$ by (2), since $v^\beta\log(1/v)\lesssim h^\beta\log(e/h)$ for $0<v\le4h$, $\log(e/h)\lesssim\log(en)$ and $1/(1-\beta)=\lambda/(1-\alpha)$. Their total $\sum \log(1+v_a)$ is $O(nh)$. As $nh^\beta\le m$, (2)–(4) yield
$$
 \sum_a\log(1+v_a)\le C(mT+L).
 \tag{5}
$$

## 3. The large field is an imaginary phase

We sharpen the part of (5) needed for growth, as opposed to phase:
$$
 \sum_{v_a\ge 1/8}\log(1+v_a)
 +\sum_{v_a<1/8}\left(v_a^2+v_a|\cos\psi_a|\right)
 \le C(m+L).
 \tag{6}
$$
If $c\ge1/2$, $T$ is bounded and this follows from (5). Otherwise consider the mean of $\log|p(y+hs)/p(y)|$ on $1\le s\le2$, which is at most $L$. For an ordinary root at distance $<1/4$, suppress subscripts and use
$$
 \log|1+s v e^{i\psi}|\ge
 \tfrac12\log(1+v^2)-C c\min(v,1)
 +c_1\mathbf1_{\{v<1/8\}}v(\cos\psi)_+.
$$
Indeed factor out $1+s^2v^2$ in the squared modulus; the remaining factor $1+2sv\cos\psi/(1+s^2v^2)$ is at least $1-c$. For $v<1/8$ the negative part of $v\cos\psi$ is at most $cv$. As $cT\lesssim1$, all the error terms cost $O(m+L)$ by (5). For any exceptional root the interval mean is at least $c_2\log(1+v)-C$, by integration of $\log|1-sv|$ (the single possible logarithmic singularity is uniformly integrable on bounded $v$ ranges). Distant roots cost $O(nh)$. These estimates imply (6).

Fix an interval $J\subset[0,1]$ of length $h$ and take $y$ maximizing $|p|$ on it, so that the above notation applies. Set
$$
 B=\operatorname{Im}\sum_{v_a<1/8}\frac1{y-a},\qquad
 f(z)=e^{-i B(z-y)}p(z).
$$
We have $h|B|\le C(mT+L)$ by (5), and $B=0$ for real coefficients. For $|z-y|\le4h$ the estimate (6) gives
$$
 |f(z)|\le e^{-L}\exp(C(m+L)).
 \tag{7}
$$
Indeed, for $v_a\ge1/8$ use $\log(1+4v_a)$; for other roots expand the log to first order, with absolute $O(v_a^2)$ error. The imaginary part of the total linear coefficient for the latter roots has been removed and the remaining real coefficient is controlled by (6).

We record the elementary local step. If a function analytic on this disk is bounded by $A$ on $J$ and by $A e^{U}$ on the disk, $U\ge1$, then its derivative on $J$ is bounded by $C A U^2/h$. Let $b$ be the midpoint of $J$ and compose with $b+h(w+w^{-1})/4$. On $1\le |w|\le2$ the three-circles bound is $A\exp(U\log|w|/\log2)$. Points within $c'h/U^2$ of $J$ have preimages with $1\le |w|\le 1+C\sqrt{c'}/U$: if $w_1,w_2$ are the unit preimages of a nearest point, the product $|(w-w_1)(w-w_2)|$ for the outer preimage is at most $4c'|w|/U^2$. Take $c'$ small and apply Cauchy's estimate.

Applying this to (7), then restoring the phase, bounds $|p'|$ on $J$ by
$$
 \frac{C e^{-L}}{h}\left((m+L)^2+\mathbf1_{\mathbb F=\mathbb C}(mT+L)\right).
$$
Cover $[0,1]$ and reflect for the other half. Since $m^2/h=100n^\lambda m^\alpha$ and $m/h\le100 n^\lambda$, this proves both upper bounds in (1).

## 4. Uniformly decaying polynomials on the two rays

We build real polynomials $P_N$ of degree $\le C_*N$, for all sufficiently large integers $N$, with no exceptional roots, $P_N(0)=1$, and
$$
 0\le P_N(t)\le(1+c_* N^\lambda t)^{-2}
 \qquad(0\le t\le2),
 \tag{8}
$$
where $C_*,c_*>0$ are absolute. We give the details to keep the constants uniform at both extreme angles.

First take $0<\alpha<1$. Write
$$
 \phi(u)=\log |1-e^{i\theta}u^{-\lambda}|,\qquad
 A(x)=\frac1x\int_0^x\phi(u)\,du.
$$
Equation (3) gives $\int_0^\infty\phi=0$. We claim
$$
 A(x)\ge c_3\log(1+x^{-\lambda})\quad(x>0).
 \tag{9}
$$
For small $x$ this follows from $\phi(u)\ge-\lambda\log u-\log2$ for $u\le1/2$. For large $x$ use
$\phi(u)=-c u^{-\lambda}+O(u^{-2\lambda})$, giving
$A(x)=c x^{-\lambda}/(\lambda-1)+O(x^{-2\lambda})$
and $c\ge\lambda-1$. On an intermediate compact $x$ interval, continuity and positivity suffice: the integrand has just one change of sign from positive to negative. The finite-interval integrals extend continuously to both endpoint angles, by domination with a constant plus multiples of $|\log u|+|\log|1-u||$ on bounded intervals. At $\alpha=0$ the same zero-total identity follows by a limit (the tails near $\lambda=2$ are dominated); at $\alpha=1$ the integrand is strictly positive. This proves (9).

Let $M$ be a large fixed integer and $R=M+1/2$. For $s>0$ we use
$$
 \sum_{j>M}\phi(j/s)
 \le\int_R^\infty\phi(v/s)\,dv+C\log(1+(s/R)^\lambda)
 =-R A(R/s)+C\log(1+(s/R)^\lambda).
 \tag{10}
$$
Here is a uniform upper error bound for this midpoint rule. When $R/s\ge 8$ the integral of the absolute derivative is $O((s/R)^\lambda)$ by direct differentiation. Otherwise an absolute $O(1)$ upper error suffices. Away from $v=s$,
$$
 \left|\frac{d^2}{dv^2}\phi(v/s)\right|\le C(v^{-2}+|v-s|^{-2}),
$$
by differentiating the logarithm and using
$|(s/v)^\lambda/(1-e^{i\theta}(s/v)^\lambda)|\le C(1+v/|v-s|)$.
On unit cells about $j$ with $|j-s|\ge2$ the midpoint errors therefore sum absolutely to $O(1)$. On the remaining bounded number of cells, $v\asymp s$ as $M$ is large, and
$$
 \phi(v/s)=\log(|v-s|+\theta s)-\log s+O(1).
$$
The midpoint value minus the integral is bounded above uniformly: for $\theta s\le1$ use the integrable negative part of $\log|v-s|$, and for $\theta s\ge1$ the oscillation is bounded. This proves (10).

Set $s=Nt^\beta$, $0<t\le2$. Truncating the sum at $8N$ increases it by at most $C N t$. In fact beyond $j\ge 8N$ one has $(s/j)^\lambda=t(N/j)^\lambda\le1/4$, and the negative part is at most $C c\, t(N/j)^\lambda$, using the squared modulus. This sums to $O(Nt)$ since $c/(\lambda-1)$ is bounded. The cutoff $8N$ ensures that no logarithmic singularity is cut through, even for very small $\theta$.

Consequently, taking $M$ sufficiently large in (9)–(10) and then $D$ a sufficiently large fixed integer, the polynomial
$$
 P_N(t)=(1-t/2)^{DN}
 \prod_{j=M+1}^{8N}
 (1-e^{i\theta}t(N/j)^\lambda)(1-e^{-i\theta}t(N/j)^\lambda)
 \tag{11}
$$
satisfies (8): the sum through $8N$ is at most
$-2\log(1+t(N/R)^\lambda)+C N t$, and the extra power absorbs the last linear error. The roots on the rays from zero, and the endpoint $2$, are ordinary. Continuity of the finite product gives (8) also at $\alpha=1$.

## 5. Lower estimates

For $k=0$ take $N$ proportional to $n$ small enough to fit the degree budget, and use $-P_N'(0)\ge2c_*N^\lambda$ from (8). For $k\ge1$ take
$$
 p(t)=P_N(t)^k\, T_k(1-2N^\lambda t/B_0),
$$
where $T_k$ is the ordinary Chebyshev polynomial and $B_0$ is a large absolute constant. This has at most $k$ exceptional roots. Its norm equals one: when $N^\lambda t\le B_0$ use (8) and the bound on $T_k$ for arguments in $[-1,1]$; beyond this range use
$|T_k(1-2u/B_0)|\le (4u/B_0)^k$ and choose $B_0$ so $4u/B_0\le(1+c_*u)^2$. The derivatives at zero have the same sign and the Chebyshev factor alone contributes $2k^2N^\lambda/B_0$. Taking $N\asymp n/k$ within the degree budget proves the real bound when $n/k$ is sufficiently large. Otherwise $T_k(1-t)$ already gives the right order because $k\asymp n$. Bounded $n$ can always be handled by $1-t/2$.

Finally, for complex coefficients take $N$ again proportional to $n$ and in (11) repeat the factor with $e^{i\theta}$ twice instead of using its conjugate. This preserves the norm, and the absolute imaginary part of the derivative at zero is
$$
 2\sin\theta\,N^\lambda\sum_{M<j\le 8N}j^{-\lambda}.
$$
For $\alpha\ge1/2$ this is $\gtrsim n^\lambda T$ for $n$ sufficiently large, by integrating $x^{-\lambda}$ (at $\lambda=1$ use the logarithm). For the other angles $T$ is bounded. This proves (1), including the necessity of a loss as $\alpha$ tends to one.
