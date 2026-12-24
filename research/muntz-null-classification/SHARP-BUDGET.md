# The sharp reciprocal budget for Müntz approximation

Research draft, 14 December 2026. Proposed proof, pending independent review. Quantitative companion to the [compact-null-set classification](PROOF.md). The constant $1/2$ below concerns approximation of the constant by **positive** powers, with no free constant term.

For nonempty compact $A\subset(0,\infty)$ write
$$
m=\int_A\frac{dx}{x}.
$$
Fix $0<\varepsilon<1$ and $L\ge0$. Let $C_A(\varepsilon,L)$ be the infimum of
$$
S(\Lambda)=\sum_{\lambda\in\Lambda}1/\lambda
$$
over finite sets of distinct real exponents $\lambda>L$ for which a sum $P(x)=\sum_{\lambda\in\Lambda} a_\lambda x^\lambda$ satisfies $\|1-P\|_A\le\varepsilon$. Use $C_A^{\mathbb N}$ if only positive integers are permitted.

**Theorem.** For either cost,
$$
\begin{aligned}
 C_A(\varepsilon,L)&\le m/2,\\
 \lim_{\varepsilon\downarrow0} C_A(\varepsilon,L)&=m/2\quad (L\text{ fixed, even }0),\\
 \lim_{L\to\infty} C_A(\varepsilon,L)&=m/2\quad (0<\varepsilon<1\text{ fixed}).
\end{aligned} \tag{1}
$$
The assertions in (1) concern infima, not necessarily attained finite budgets. The upper construction with any budget strictly greater than $m/2$ in fact approximates any prescribed continuous function on $A$ to any positive tolerance with an arbitrarily high cutoff.

For one interval and consecutive integer blocks, the scale here agrees with the classical incomplete-polynomial threshold of Lorentz, von Golitschek, Saff and Varga: for degrees from $\theta n$ to $n$ the reciprocal sum tends to $\log(1/\theta)$ and the cutoff for uniform limits on $[0,1]$ is $\theta^2$. See [Saff–Varga, The sharpness of Lorentz's theorem on incomplete polynomials](https://www.math.vanderbilt.edu/saffeb/texts/41.pdf) and the historical formulation [here, pp. 1–2](https://real.mtak.hu/102405/1/SW.jmaa.pdf). The theorem above permits arbitrary compact supports and requires a lower bound against arbitrary finite real spectra that can change with the accuracy. The proof below develops both bounds directly.

## 1. An exact gap-compression inequality

Let $V=\operatorname{span}\{e^{\alpha_1 t},\ldots,e^{\alpha_n t}\}$ with distinct nonzero **real** exponents of either sign. For every compact $E\subset\mathbb R$ of positive measure $m$,
$$
\operatorname{dist}_{C(E)}(1,V)\ \ge\
\operatorname{dist}_{C[0,m]}(1,V). \tag{2}
$$
The result is sharp by translation. It suffices to work over the reals, by taking real parts.

First take nodes $t_0<\cdots<t_n$. In $U=\mathbb R1+V$ let $w_i$ be the weights expressing the constant coefficient by evaluation on these nodes. Both $V$ and $U$ are Chebyshev spaces: a nonzero combination of $d$ distinct real exponentials has at most $d-1$ zeros counted with multiplicity, by dividing by one exponential and applying Rolle inductively. Hence all $w_i$ are nonzero and alternate in sign: a vector annihilating $V$ is given by alternating maximal minors of its evaluation matrix, and the ordered minors have one common sign by continuity and nonvanishing. Normalize the weights to sum to one. Write $\sigma_i=\operatorname{sgn}(w_i)$. The best residual $R\in 1+V$ at the nodes has values
$$
R(t_i)=e\sigma_i,\qquad e=1/\sum_i|w_i|.
$$
Indeed the constant coefficient supplies the lower bound $e$ and interpolation attains it.

Increase a single gap by moving all nodes $i<q$ left at speed one, leaving the others fixed, for $1\le q\le n$. The systems are nonsingular, so all data vary smoothly. Differentiating the values and using that the constant coefficient of $\dot R$ vanishes gives
$$
0=\dot e\sum_i |w_i|+\sum_{i<q}w_i R'(t_i). \tag{3}
$$
In $V$ take the interval-cardinal functions $K_r$, $1\le r\le n$, with
$$
\int_{t_{j-1}}^{t_j}K_r(t)\,dt={\bf1}_{j=r}.
$$
These exist because zero integral on all $n$ intervals would force $n$ interior zeros for a nonzero function of $V$. Each $K_r$ has one simple zero inside every interval other than its own, and no further zeros. It is positive on its own interval. Since $R'\in V$,
$$
R'=\sum_{r=1}^n 2e\sigma_r K_r.
$$
For fixed $r$, the summands $w_i\sigma_r K_r(t_i)$ are negative for $i<r$ and positive for $i\ge r$, by the sign changes just described. They sum to zero because $K_r\in V$, so every nonempty proper prefix has negative sum. Thus (3) gives $\dot e>0$.

Take $n+1$ alternating nodes of a best residual on $[0,m]$, by the classical Chebyshev alternation theorem. Their discrete error is the same as the interval error. For $0\le u\le m$ choose a point $x(u)\in E$ at which $|E\cap(-\infty,x(u)]|=u$, taking $\min E,\max E$ at the endpoints. Such points exist by continuity and compactness, using an endpoint if the distribution is flat along a gap. Then $x(v)-x(u)\ge v-u$ for $v>u$. Move the alternating nodes to the corresponding points of $E$: this amounts to translation and enlargement of gaps, so the discrete error can only increase. This proves (2), including sets with intervals missing or isolated points.

For $P$ as in the theorem use $t=-\log x$, so $E=-\log A$ has measure $m$ and $\alpha_j=-\lambda_j$. Thus any error feasible on $A$ is also feasible for the same spectrum on $0\le t\le m$.

## 2. Half-line estimates and projections

Write $V_\Lambda=\operatorname{span}\{e^{-\lambda t}:\lambda\in\Lambda\}$ on $t\ge0$, extended by zero to $t<0$. Use the Fourier convention $\widehat p(y)=\int_{\mathbb R}p(t)e^{-iyt}dt$ and identify $L^2_+=L^2(0,\infty)$ with its zero extension. Define
$$
B_\Lambda(s)=\prod_{\lambda\in\Lambda}\frac{\lambda-s}{\lambda+s}.
$$
On the imaginary axis this has modulus one. The notation $B_\Lambda g$ for a time function means the Fourier multiplier $B_\Lambda(iy)$.

First, for $p\in V_\Lambda$ and $0<r<\min\Lambda$,
$$
\|e^{rt}p\|_2
\le\left(\prod_{\lambda\in\Lambda}
 \frac{\lambda+r}{\lambda-r}\right)\|p\|_2 . \tag{4}
$$
Indeed $F(s)=\int_0^\infty p(t)e^{-st}dt$ is a proper rational function with poles among $-\lambda$. Then $F/B_\Lambda$ is proper with poles only among $+\lambda$, hence is the bilateral Laplace transform of a function supported on $t\le0$, by partial fractions. Its vertical-line $L^2$ norm at $\Re s=-r$ is at most that at $\Re s=0$ by Plancherel, since multiplication by $e^{rt}$ is contractive there in the time variable. Bounding $B_\Lambda$ on the shifted line gives (4).

Second,
$$
 L^2_+\ominus V_\Lambda = B_\Lambda L^2_+,
\qquad
\operatorname{dist}_2(f,V_\Lambda)=
\|{\bf1}_{t\ge0}\, B_\Lambda^{-1}f\|_2\quad(f\in L^2_+). \tag{5}
$$
In fact each factor acts by convolution with $2\lambda e^{-\lambda t}{\bf1}_{t\ge0}-\delta_0$, preserves positive support, and introduces a zero of the Laplace transform at $\lambda$. Its inverse uses the reflected kernel; on $t<0$, applied to a positive-supported function $h$, the inverse equals $2\lambda e^{\lambda t}\int_0^\infty e^{-\lambda u}h(u)du$. Thus the inverse preserves positive support if the zero is present. Other zeros persist after division, proving (5) by induction and unitarity. The same division reasoning works with a zero repeated according to its multiplicity.

For a sequence $\Lambda_j$ with costs converging to $S<\infty$ and $\min\Lambda_j\to\infty$,
$$
 B_{\Lambda_j}(iy)\longrightarrow e^{-2i S y} . \tag{6}
$$
This follows by expanding $-2i\arctan(y/\lambda)$; the sum of the cubes of the reciprocals tends to zero. The multipliers and inverses converge strongly in $L^2(\mathbb R)$ by dominated convergence. By (5), every $f\in L^2_+$ supported in $[0,2S]$ therefore has distance tending to zero from $V_{\Lambda_j}$.

## 3. The upper bound

In fact any continuous function $f$ on $[0,\infty)$ supported in $[0,c]$ for $c<2S$ can be approximated **uniformly** by the spaces in (6). Given an $L^2$ approximant $p_j$, take a one-sided average
$$
p_{j,h}(t)=h^{-1}\int_0^h p_j(t+u)\,du,\qquad t\ge0 .
$$
This is in the same span. Its uniform difference from $f$ is bounded by the modulus of continuity of $f$ at $h$ plus $h^{-1/2}\|p_j-f\|_2$. Choose $h$ small and then $j$ large.

Given a reciprocal budget $\xi>m/2$, cover $A$ by disjoint intervals $[a_i,b_i]$, ordered from left to right, with $0<a_i\le b_i$ and total log length $<2\xi$. This follows by outer regularity and compactness in log coordinates, closing and merging intervals. Set $b_0=0$. Choose numbers $S_i>0$ so
$$
\log(b_i/a_i)<2S_i<\log(b_i/b_{i-1}),
\qquad \sum_i S_i<\xi,
$$
with the right bound infinite for $i=1$. Extend the desired target continuously to the full hull. Correct the residual successively in increasing $i$. In the coordinate $t=\log(b_i/x)$ extend the current residual on $0\le t\le\log(b_i/a_i)$ continuously by cutting off to zero before $2S_i$. This gives a function of the kind just treated, identically zero for $x\le b_{i-1}$. Use a block of integer exponents $N\le n\le\lfloor e^{S_i}N\rfloor$, whose cost tends to $S_i$ as $N\to\infty$. Since $e^{-nt}=(x/b_i)^n$, we may approximate the residual on $[a_i,b_i]$ and zero on the earlier intervals to arbitrary accuracy with this one block. At each of finitely many stages choose $N$ above the cutoff and all previously used exponents, after the residual is fixed; take individual errors smaller than the total tolerance divided by the number of intervals and individual costs close enough to keep the total below $\xi$. This proves the upper bound.

## 4. Compactness below the proposed cost

Suppose $m>0$ and a sequence of costs converges to $S<m/2$. We show that on $[0,m]$ it is impossible either to have errors tending to zero, or to have errors bounded by a fixed $\varepsilon<1$ with $\min\Lambda_j\to\infty$. By (2) this suffices. Suppose $p_j\in V_{\Lambda_j}$ are such approximants. They are uniformly bounded in $L^2_+$. To see this let $S<S'<m/2$ bound the costs eventually. Then $\lambda\ge1/S'$ and for sufficiently small fixed $r>0$,
$$
\log\prod_{\lambda\in\Lambda_j}\frac{\lambda+r}{\lambda-r}
\le 2rS'+O(r^3(S')^3)<rm .
$$
By (4) the norm on $[m,\infty)$ is at most a fixed fraction less than one of the full norm; on $[0,m]$ the norms are bounded by the approximation assumption.

Pass to a subsequence with $p_j\rightharpoonup p$ in $L^2_+$. Sort reciprocals in nonincreasing order, padding by zeros, and take coordinatewise limits $a_1\ge a_2\ge\cdots\ge0$ by another subsequence. Then $\sum a_i\le S$ and
$$
 B_{\Lambda_j}(iy)\longrightarrow
 e^{-i D y} B_\infty(iy),\qquad
 D=2(S-\sum_i a_i),\quad
 B_\infty(s)=\prod_{a_i>0}\frac{1-a_i s}{1+a_i s}. \tag{7}
$$
Indeed, after subtracting the linear phase, the tail beginning past index $k$ is bounded by $C_y(S')^3/(k+1)^2$, using the ordered reciprocals. As before this is strong convergence of multipliers. It follows from (5), testing against each fixed $g\in L^2_+$, that
$$
p\ \perp\ (B_\infty g)(\,\cdot-D\,). \tag{8}
$$
If the minimum exponent tends to infinity then $B_\infty=1$, $D=2S<m$. Hence $p=0$ on $(D,m)$, which contradicts $\Re p_j\ge1-\varepsilon>0$ there by weak convergence. This settles the high-cutoff assertion.

If the errors tend to zero, $p=1$ on $[0,m]$. It remains to exclude this even when some $a_i>0$.

## 5. A short test for the limiting roots

For every $\ell>0$ we claim that $B_\infty L^2_+$ contains a smooth function supported strictly in $(0,\ell)$ of integral one. For finitely many factors this is immediate by applying the product of $1-a_i\,d/dt$ to a smooth bump of integral one inside the interval and using (5), allowing repetitions.

In general choose $k$ so that $12\sum_{i>k}a_i<\ell/4$. Take a smooth bump of integral one supported inside $(\ell/4,3\ell/4)$, and apply the finite differential product for the first $k$ terms. To its bilateral Laplace transform attach, one by one for $i>k$ with $a_i>0$, the factors
$$
(1-a_i^2 s^2)
\left(\frac{\sinh(a_i s)}{a_i s}\right)^{12}.
$$
These are twelve convolutions with the uniform probability measure on $[-a_i,a_i]$, followed by $1-a_i^2\,d^2/dt^2$. All finite-stage functions are supported in a common compact subinterval of $(0,\ell)$ and have integral one. On the imaginary axis the modulus of each new factor is at most one, since
$$
(1+v^2)|\sin(v)/v|^{12}\le1.
$$
For $|v|\le2$ use $\sin v/v\le1-v^2/6+v^4/120\le e^{-2v^2/15}$ and nonnegativity; for $|v|\ge2$ use $1/|v|$. The product converges pointwise by $\sum a_i^2<\infty$, so Fourier domination by a rapidly decreasing function gives a smooth limit $h$ with the same support and integral, and convergence also in $L^2$.

At each finite stage all the corresponding transform zeros are present with multiplicities; dividing by the corresponding finite product of Blaschke factors leaves a function supported on the positive half-line by §2. These inverse multipliers converge strongly on $L^2$ to $B_\infty^{-1}$ and all have norm one. Thus $B_\infty^{-1}h\in L^2_+$ as claimed.

Take $\ell=m-D>0$. The translated test $h(\cdot-D)$ is supported in $(D,m)$ and has integral one, contradicting (8) since $p=1$ there. This proves the remaining lower bound in (1).
