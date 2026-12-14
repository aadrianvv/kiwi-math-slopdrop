1:# Sharp boundary regularity for the zero-temperature Fekete asymptotic in a dyadic scale
5:## 1. Result and normalization
33:## 2. The divided difference and the angular deficit
67:## 3. A sharp low-frequency bound from the circle
95:## 4. High total degrees: a separated-node estimate
146:## 5. The limiting variational problem
194:## 6. Sharpness and a bounded but oscillating example
# Sharp boundary regularity for the zero-temperature Fekete asymptotic in a dyadic scale

Research draft, not externally reviewed. A companion to [the counterexample](COUNTEREXAMPLE.md) to [Johansson–Viklund, Conjecture 1.12](https://link.springer.com/article/10.1007/s00222-026-01417-5), abbreviated JV below. Only $\beta=\infty$ is considered.

## 1. Result and normalization

Let $\eta$ be a Jordan curve of capacity one. Normalize its exterior conformal map from $|w|>1$ by
$$
 g(w)=w+b_0+\sum_{m\ge2}c_m w^{1-m}.
$$
Throughout, regularity refers to the **exterior conformal parametrization** $t\mapsto g(e^{it})$, not an arbitrary parametrization of the curve. Suppose $g'$ is nonvanishing on $\mathbb T$ and for $3/2<s\le2$ the dyadic quantities
$$
 B_s(M)=M^s\left(\sum_{M\le m<2M}|c_m|^2\right)^{1/2},
 \qquad M=2,4,8,\ldots
 \tag{1}
$$
are bounded. This is $B^s_{2,\infty}$ regularity, with the harmless frequency shift in (1); in particular $g'$ is continuous up to the circle. Write
$$
 \mathcal E_n=\log\frac{Z_{n,\infty}(\eta)}{n^n},
 \qquad Z_{n,\infty}(\eta)=\max_{z_1,\ldots,z_n\in\eta}\prod_{i<j}|z_i-z_j|^2 .
$$

**Theorem.**

* Under (1), $0\le\mathcal E_n=O(n^{2-s})$. For each $3/2<s<2$ the power is attained along a subsequence of a single curve, even with $C^{1,s-1}$ exterior trace.
* At $s=2$, if $B_2(M)\to0$ (the little Besov condition), then
  $$\lim_{n\to\infty}8\mathcal E_n=I^F(\eta). \tag{2}$$
  This applies in particular to $H^2(\mathbb T)$ in the **Sobolev** sense, i.e. two angular derivatives in $L^2$.
* With only bounded $B_2(M)$, the sequence $\mathcal E_n$ is bounded but need not converge. An explicit example is given in Section 6.

Here $I^F$ is the Fekete–Pommerenke energy as normalized in JV (1.12). Pommerenke's analytic-curve asymptotic is recalled in JV Theorem 1.5. These are sharp **uniform guarantees on the indicated classes**, not a necessity assertion for individual curves. In particular the larger Weil–Petersson class does not suffice. All constants can depend on $g$ and $s$.

## 2. The divided difference and the angular deficit

Put
$$
 U(u,v)=1-\sum_{m\ge2} c_m\sum_{k=1}^{m-1}u^k v^{m-k}.
$$
This is $(g(w)-g(z))/(w-z)$ at $u=1/w$, $v=1/z$. We have $\sum m|c_m|<\infty$ by summing $O(M^{3/2-s})$ over dyadic blocks. The continuous function $U$ on the closed bidisk never vanishes, by injectivity up to the boundary, the derivative assumption on the diagonal, and $U=1$ on the axes. Write, following JV (2.3),
$$
 L(u,v)=\log U(u,v)=-\sum_{k,l\ge1}a_{kl}u^k v^l,\qquad
 d_m=\sum_{k=1}^{m-1}a_{k,m-k}.
$$
The logarithm is zero at the origin. Its expansion is absolutely convergent on the closed bidisk, as also proved in Section 4. In particular $\log g'(w)=-\sum d_m w^{-m}$.

We use
$$
 B=(\sqrt{kl}\,a_{kl}),\qquad \mathbf d=(\sqrt m\,d_m).
$$
These are Hilbert–Schmidt and square summable, respectively. Indeed $\sum m^3 |c_m|^2<\infty$ by (1). Thus $U$ on the two-torus has first derivatives in $L^2$, hence so does $L$, by the derivative formula and the lower bound on $|U|$ (or apply this first at radius $r<1$ and take limits). This gives $\sum kl|a_{kl}|^2<\infty$. In one variable the same sum over the $c_m$ gives finite area integral of $|g''|^2$ on the exterior disk; $|g'|$ is bounded below, so $\log g'$ has finite Dirichlet integral, giving $\mathbf d\in\ell^2$. In particular $\eta$ is Weil–Petersson by the criterion recalled in JV, proof of Lemma 2.5. We use the strict Grunsky bound from JV Section 2.2:
$$
 |x^T B x|\le \kappa\|x\|_2^2,\qquad \kappa<1. \tag{3}
$$

Write $w_j=e^{it_j}$, $x_j=w_j^{-1}$, $S_k=\sum_j x_j^k$, and set
$$
 A=n\log n-\sum_{i\ne j}\log|w_i-w_j| .
$$
This circular deficit is nonnegative by Hadamard's determinant inequality. The normalized logarithmic discriminant of the trial points $g(w_j)$ is
$$
 -A+\operatorname{Re}\sum_{i\ne j}L(x_i,x_j). \tag{4}
$$
Rotating a regular grid by a common random phase gives mean zero in (4), since $A=0$ there and $L$ has only positive total degrees. Thus $\mathcal E_n\ge0$.

At maximizing configurations the $w_j$ are separated by at least $\delta/n$ for some fixed $\delta>0$. Indeed $|g(w)-g(z)|\asymp|w-z|$ on the closed exterior by the bounds on $U$. Each fundamental Lagrange polynomial at the maximizing points has modulus at most one on $\eta$ by maximality, hence inside as well. Outside, its modulus at $g(w)$ is at most $|w|^{n-1}$ by the maximum principle after division by $w^{n-1}$. Thus it is bounded by a constant on the disk of radius $1/n$ about any node, since exterior points in this disk have $|w|\le1+C/n$. Cauchy's estimate on the concentric half disk gives a derivative bound $O(n)$; its values at the node and at any other node differ by one for the polynomial belonging to the first node. This proves separation.

## 3. A sharp low-frequency bound from the circle

For distinct $w_j$ on the circle, we claim
$$
 A\ \ge\ \sum_{k=1}^{\lfloor n/2\rfloor} \lambda_{n,k}\frac{|S_k|^2}{k},
 \qquad \lambda_{n,k}\ge c>0,\quad
 \lim_{n\to\infty}\lambda_{n,k}=1\quad(k\ \text{fixed}) .\tag{5}
$$
Only sufficiently large $n$ are needed. Here is a direct linear-programming minorant proof. Define on $|z|=1$
$$
 Q_n(z)=\sum_{|j|<n}(n-|j|)z^j=|1+z+\cdots+z^{n-1}|^2,
 \qquad P_r(z)=\sum_{j\in\mathbb Z}r^{|j|}z^j\quad(0<r<1).
$$
Evaluate $Q_n(r)$ by the Laurent polynomial. The Poisson kernel $P_r$ has minorant
$$
 R_r(z)=P_r(z)\left(1-\frac{Q_n(z)}{Q_n(r)}\right),
$$
with equality at the nonidentity $n$th roots of unity. The coefficient of $z^{\pm k}$, $k\ge0$, in $R_r$ is
$$
 b_k(r)=r^k-\frac{\sum_{|j|<n}(n-|j|)r^{|k-j|}}{Q_n(r)}
       =\frac{\sum_{k<j<n}(n-j)(r^{k-j}-r^{j-k})}{Q_n(r)}\ge0.
$$
In particular the degree is at most $n-2$. Sum over ordered distinct pairs for the given nodes and subtract the corresponding regular-grid sum. Replacing $P_r$ by $R_r$ gives a lower bound for the difference, and the diagonal terms can then be added on both sides of the comparison of the two $R_r$ sums. The latter difference is $2\sum_{k\ge1}b_k(r)|S_k|^2$. Using
$$
 -\log|1-z|=\frac12\int_0^1(P_r(z)-1)\,\frac{dr}{r}\qquad (z\in\mathbb T\setminus\{1\})
$$
proves (5) with $\lambda_{n,k}=k\int_0^1 b_k(r)\,dr/r$. For fixed $k$, $b_k(r)\to r^k$ by exponential growth of $Q_n(r)$, and $0\le b_k(r)\le r^k$. For $k\le n/2$, $Q_n(r)\ge c_0 n^2 r^{-3n/4}$ by summing terms with $3n/4\le -j\le 7n/8$. Thus the term subtracted from $r^k$ is at most $C r^{n/4}r^k$. On $r\le e^{-C_1/n}$ with $C_1$ fixed large, $b_k(r)\ge r^k/2$, giving the uniform lower bound in (5).

## 4. High total degrees: a separated-node estimate

Let $L_{>n/2}$ retain the monomials with total degree $>n/2$. For nodes separated by $\delta/n$ we prove, uniformly in the nodes,
$$
 T_n:=\sum_{i\ne j} L_{>n/2}(x_i,x_j)=O(n^{2-s}), \tag{6}
$$
with $o(n^{2-s})$ in place of $O$ if $B_s(M)\to0$. It is important to group the divided difference by **total degree** and not estimate its monomials separately.

First, for arbitrary integer shifts $p,q\ge0$ let
$$
 H_m(p,q)=\sum_{i\ne j}x_i^p x_j^q\sum_{k=1}^{m-1}x_i^k x_j^{m-k}
         =\sum_i h_i x_i^m ,
$$
where by the geometric sum
$$
 h_i=x_i^p\sum_{j\ne i}\frac{x_j^{q+1}}{x_i-x_j}
        +x_i^q\sum_{j\ne i}\frac{x_j^{p+1}}{x_i-x_j}.
$$
We have $\sum_i |h_i|^2\le C_\delta n^3$. Indeed the off-diagonal matrix $1/(x_i-x_j)$ has $\ell^2$ operator norm $O_\delta(n)$. After multiplication of rows by units it suffices to treat a constant and the cotangent of half the angular difference. To see the latter bound, take disjoint arcs of common angular length $a=c_\delta/n$ about the nodes, with $a$ at most a quarter of their minimum angular separation. Compress the circular Hilbert transform to the orthonormal normalized indicators of these arcs. Its norm is at most one by the Fourier multiplier formula; diagonal entries vanish by antisymmetry. Multiplying this matrix by $2\pi/a$ gives the double averages of the cotangent kernel off the diagonal for ordinary angular length. These differ from the entries at the centers by at most $Ca/\operatorname{dist}(t_i,t_j)^2$ by differentiation. The row and column sums of these errors are $O_\delta(n)$ by separation, proving the assertion.

For every dyadic $M$ one also has
$$
 \sum_{M\le m<2M}\left|\sum_i h_i x_i^m\right|^2
       \le C_\delta(M+n)\sum_i|h_i|^2 .
$$
Indeed the dual bound samples a trigonometric polynomial with frequencies of size $\le 2M$ on the nodes. On disjoint intervals of length $a'=c_\delta/(M+n)$ centered there, each squared sample is bounded by $2(a')^{-1}\int |P|^2+2a'\int |P'|^2$ on its interval. Sum and apply Parseval. Therefore, uniformly in the shifts and for **any subset** $J\subset[M,2M)$,
$$
 \left|\sum_{m\in J} c_m H_m(p,q)\right|
 \le C_\delta B_s(M)\,\frac{n^{3/2}\sqrt{M+n}}{M^s}. \tag{7}
$$

To pass from $U$ to $L$, let $\|\cdot\|_W$ be the sum of absolute coefficients in the bidisk. By the Wiener lemma, $U^{-1}$ has finite $W$ norm (apply on the torus; the inverse has only nonnegative powers by holomorphy). Truncate $U$ in total degree as $U_0$ and set $R=U-U_0$. For a sufficiently large fixed truncation $U_0$ is zero-free on the closed bidisk and $\|U_0^{-1}\|_W\|R\|_W<1/4$, by continuity of inversion. As $U_0$ is a polynomial, for some $\rho>1$ both $\log U_0$ and $U_0^{-1}$ have finite norms with each coefficient weighted by $\rho^{k+l}$; choose $\rho$ close enough to one that $C_0=\|U_0^{-1}\|_{W,\rho}$ satisfies $C_0\|R\|_W<1/2$. Then
$$
 L=\log U_0+\sum_{j\ge1}\frac{(-1)^{j-1}}{j}U_0^{-j} R^j \tag{8}
$$
in $W$, justifying also the earlier expansion. The first term contributes $O(n^2\rho^{-n/2})$ to (6).

In each product with $j+1$ factors, a tuple of monomials with total degree $>n/2$ has a first factor of degree $>D=n/(2(j+1))$, in the order $U_0^{-j},R,\ldots,R$. If this first large factor is $U_0^{-j}$, the absolute bound before division by $j$ is
$$
 n^2 \rho^{-D} C_0^j\|R\|_W^j .
$$
After division by $n^{2-s}$ this tends to zero for each fixed $j$ and is dominated by $C(j+1)^s(C_0\|R\|_W)^j$.

If the first large factor is a copy of $R$, fix all other monomials. Their powers shift the variables by $p,q$; the restrictions on the distinguished factor concern only its total degree $m$, including the cutoff $m>D$. Hence (7) applies. Sum it over dyadic $M>D/2$. The result is at most
$$
 C\,n^{2-s}(j+1)^s\,\sup_{M>D/2}B_s(M). \tag{9}
$$
Indeed below $n$ the dyadic summand after removing $n^{2-s}B_s(M)$ is $O((n/M)^s)$, and above $n$ it is $O((n/M)^{s-1/2})$. The sum of the absolute weights of the remaining monomials is at most $C_0^j\|R\|_W^{j-1}$, and there are $j$ choices, canceled by $1/j$. This proves (6) by summation and its little-oh version by dominated convergence.

We record another consequence: for $s=2$, if along a subsequence all nonzero $c_m$ have either $m\le u_n=o(n)$ or $m\ge v_n$ with $v_n/n\to\infty$, then $T_n=o(1)$ along it. Indeed for each fixed $j$, only $M\ge v_n/2$ contribute to (9) eventually, so the geometric tail in (7) tends to zero. The same domination applies.

## 5. The limiting variational problem

Put $r_n=\lfloor n/2\rfloor$ and let $y_k=S_k/\sqrt k$ for $1\le k\le r_n$, zero beyond. Let $B_n$ retain $B_{kl}$ for $k+l\le r_n$ and be zero elsewhere. By removing the diagonal from the sum of low degrees, (4) is exactly
$$
 -A-\operatorname{Re}(y^T B_n y)+\operatorname{Re}(\mathbf d^T y)
        +\operatorname{Re} T_n . \tag{10}
$$
Here $B_n\to B$ in Hilbert–Schmidt norm. By (5), $\|y\|^2\le C A$. For any fixed $\epsilon>0$ and all large $n$,
$$
 |y^T B_n y|\le(\kappa+\epsilon)A .
$$
In fact approximate $B_n$ by a fixed upper-left square of $B$ with arbitrarily small operator norm error, then apply (3) to the finite coordinates and use $\lambda_{n,k}\to1$ there. With $\epsilon<1-\kappa$, (6) and (10) at the maximizing configurations give
$$
 0\le\mathcal E_n\le -(1-\kappa-\epsilon)A+C\sqrt A+C n^{2-s}.
$$
This proves the first bound and gives $A=O(1)$ there if $s=2$.

Now let $s=2$ and suppose $T_n=o(1)$ uniformly on separated configurations (for each fixed separation constant), either on the full sequence or along the gap subsequence of Section 4. Extract a subsequence achieving the upper limit of $\mathcal E_n$ with maximizing vectors converging weakly to $y\in\ell^2$. By (5) on each fixed finite set, $\liminf A\ge\|y\|^2$. By compactness of $B$ and (10),
$$
 \limsup\mathcal E_n\le \sup_{y\in\ell^2}
 \left[-\|y\|^2-\operatorname{Re}(y^T B y)+\operatorname{Re}(\mathbf d^T y)\right].
 \tag{11}
$$

Conversely take any finitely supported $y$ and choose a real trigonometric polynomial $f$ with $-i\sqrt k\,\widehat f(k)=y_k$ for $k>0$, using $\widehat f(k)=\int f(t)e^{-ikt}\,dt/(2\pi)$. Use trial angles
$$
 t_j=\theta_j+f(\theta_j)/n,\qquad \theta_j=2\pi j/n .
$$
They are separated at scale $1/n$, and for fixed $k>0$ their $S_k/\sqrt k$ tend to $y_k$ by Taylor expansion and Riemann summation. For these trials
$$
 A\longrightarrow
 \frac18\iint
 \frac{(f(t)-f(u))^2}{\sin^2((t-u)/2)}
 \frac{dt\,du}{(2\pi)^2}
 =\sum_{k\ge1} k|\widehat f(k)|^2=\|y\|^2. \tag{12}
$$
Indeed expand $\log|2\sin(t/2)|$ about each unperturbed difference. The first variation vanishes by grid symmetry; the second derivative is $-1/(4\sin^2(t/2))$. The remainder per ordered pair is $O_f(n^{-3})$ since the increment is at most $C_f/n$ times the circular distance of the unperturbed angles. The diagonal is removable for the Riemann sum. The integral evaluation follows by Parseval and $\int |(1-e^{ikt})/(1-e^{it})|^2\,dt/(2\pi)=|k|$. By (5) the trial vectors are bounded and thus converge weakly. Compactness and (10) give the matching lower bound in (11) by density.

For clarity about signs, in real coordinates $Y=(\operatorname{Re} y,-\operatorname{Im}y)$ and $D=(\operatorname{Re}\mathbf d,\operatorname{Im}\mathbf d)$ the expression to maximize is
$$
 -\langle (I+\mathcal K)Y,Y\rangle+\langle D,Y\rangle,\qquad
 \mathcal K=\begin{pmatrix}
 \operatorname{Re}B&\operatorname{Im}B\\
 \operatorname{Im}B&-\operatorname{Re}B
 \end{pmatrix}.
$$
Its maximum is $\tfrac14\langle D,(I+\mathcal K)^{-1}D\rangle=I^F(\eta)/8$ by JV Lemma 2.5, equation (2.21). This proves (2), including along any indicated gap subsequence.

## 6. Sharpness and a bounded but oscillating example

Fix $3/2<s\le2$, take an integer $N_1$ sufficiently large, set $N_{j+1}=N_j^2$ and
$$
 g(w)=w+\sum_{j\ge1}N_j^{-s} w^{1-N_j}.
$$
Then $\sum_j (N_j-1)N_j^{-s}<1/(4e)$ for $N_1$ large. The geometric sum for the divided difference proves injectivity on the closed exterior and nonvanishing of $g'$. These are capacity-one examples satisfying (1). For $s<2$ they have $C^{1,s-1}$ exterior trace: the derivative modulus at scale $h$ is bounded by a constant times $\sum_j N_j^{1-s}\min(1,N_j h)=O(h^{s-1})$, splitting at $1/h$. Conversely this Hölder class implies (1) by applying Parseval to increments of the angular derivative at scale $1/M$.

At $n=N_j$, the images of the $n$th roots of unity equal $(1+b)$ times those for
$$
 h(w)=w+\sum_{l<j}\frac{N_l^{-s}}{1+b}w^{1-N_l},\qquad
 b=\sum_{l\ge j} N_l^{-s}.
$$
Indeed all tail frequencies $N_l$ are multiples of $n$. For $h$ the divided difference in reciprocal variables differs from one by at most $1/4$ on $|u|,|v|\le e^{1/\sqrt n}$ since $N_{j-1}=\sqrt n$. Thus its logarithm is uniformly bounded there and zero at the origin. Summing over all ordered grid pairs selects only powers divisible by $n$ in both variables; on the diagonal it selects such powers of the single variable. By Cauchy's estimate both sums are $O(n^2 e^{-\sqrt n})$. Consequently
$$
 \mathcal E_{N_j}\ge n(n-1)\log(1+b)-o(1)=(1-o(1))n^{2-s}.
$$
This gives the promised optimal power.

At $s=2$ use additionally $n=\lfloor N_j^{3/2}\rfloor$. These are gap indices of Section 4, so $\mathcal E_n\to I^F(\eta)/8$ along them. This constant is less than $1/2$ for $N_1$ sufficiently large: the estimates of Section 2 give
$$
 \|B\|_{\rm HS}^2+\|\mathbf d\|^2 \le C\sum_j N_j^{3} N_j^{-4}=o_{N_1\to\infty}(1)
$$
with absolute $C$ since $|U|,|g'|\ge3/4$. Use the formula at the end of Section 5. Along $N_j$ the lower limit is at least one. Thus boundedness at the big Besov endpoint does not force convergence. $\square$
