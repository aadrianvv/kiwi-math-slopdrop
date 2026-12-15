# Sharp Bernstein growth for the mixed derivative and Korn's inequality in $L^1$

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r194.md)

## Result

On $\mathbb T^d=\mathbb R^d/\mathbb Z^d$ with probability Haar measure, use trigonometric polynomials with frequencies $\|k\|_\infty\le N$. Using total or Euclidean degree instead does not change the estimates below. Define
$$
 K_N=\sup_f
 \frac{\|\partial_x\partial_y f\|_1}
 {\|\partial_x^2 f\|_1+\|\partial_y^2 f\|_1}
 \quad (d=2),\qquad
 L_{N,d}=\sup_U
 \frac{\|D U\|_1}{\|\operatorname{sym}D U\|_1}
 \quad (U:\mathbb T^d\to\mathbb R^d).
$$
Take nonzero denominators, and use Euclidean matrix norms. For each fixed $d\ge2$,
$$
 \boxed{\quad K_N\asymp L_{N,d}\asymp
          \frac{\log N}{\log\log N}\quad (N\longrightarrow\infty).\quad}
\tag{1}
$$
Real and complex polynomials give the same orders, by taking real and imaginary parts separately.

## Prior work and what is new

Ornstein's non-inequality (*Arch. Rational Mech. Anal.* 11 (1962), 40–49) gives qualitative divergence. The quantitative mixed-derivative problem is asked by [Kazaniecki and Wojciechowski, *Rev. Mat. Iberoam.* 40 (2024), 901–912, Corollary 1.1 and discussion, p. 902](https://ems.press/content/serial-article-files/47547#page=2) ([preprint, 2022](https://arxiv.org/abs/2206.13666)). They give lower bound $c\sqrt{\log N}$ and upper bound $C\log N$ and conjecture optimal exponent one, discussing the super-exponential frequency obstruction in [Remark 4.2, p. 911](https://ems.press/content/serial-article-files/47547#page=11). Thus exponent one is correct as a **supremum** of lower-bound exponents, but a lower bound $c\log N$ itself is false. We address their basic two-dimensional problem, not the general anisotropic classification. The Korn conclusion concerns a frequency cutoff, not the different $p\downarrow1$ parameter in [Cassese, §6](https://arxiv.org/pdf/2512.02784#page=29).

The upper bound groups about $\log\log N$ scales at a time. On a square where the symmetric gradient has nearly constant matrix direction, the skew derivative approximately satisfies a two-dimensional first-order system. Whether that system is hyperbolic, parabolic-degenerate or elliptic, a uniform local oscillation estimate saves the entire cost of summing individual scales in the group. The cost of the deviations of matrix directions is paid for by a telescoping increase in variation. The lower bound uses a Riesz product as in the quantitative literature, but estimates the errors by differentiating a product of the preceding factors and a twice-integrated carrier.

## 1. A local oscillation estimate uniform through the wave degeneracy

Put $Q_b=(-b,b)^2$. For smooth real functions on $Q_8$ satisfying
$$
 W_x=A_y+E,\qquad W_y=a A_x+F,\qquad -1\le a\le1
\tag{2}
$$
with $a$ constant, we claim
$$
 \inf_c\int_{Q_1}|W-c|
 \le C\big(\|A\|_{L^1(Q_8)}+\|E\|_{C^1(Q_8)}+\|F\|_{C^1(Q_8)}\big).
\tag{3}
$$
Write $D$ for the right side without its constant.

**Wave case $a=t^2$, $0<t\le1$.** Put $P=W+tA$, $M=W-tA$ and $p(x)=P(x,0)$, $q(x)=M(x,0)$. Integration on characteristics gives on $Q_3$
$$
 \begin{aligned}
 P(x,y)&=p(x+ty)+\int_0^y(F-tE)(x+t(y-s),s)\,ds,\\
 M(x,y)&=q(x-ty)+\int_0^y(F+tE)(x-t(y-s),s)\,ds .
 \end{aligned}
$$
**The difference of the two error integrals is $O(tD)$**, not just $O(D)$: the arguments of $F$ are within $6t$ of one another and the other terms already have a factor $t$. As $P-M=2tA$,
$$
 \int_{-2}^2\int_{-1}^1 |p(x)-q(x+t s)|\,ds\,dx\le C tD .
\tag{4}
$$
Indeed evaluate the difference at $(x+ts/2,-s/2)$ and change variables, with Jacobian of absolute value $1/2$.

Choose $\eta\in C_c^\infty(-1,1)$ of integral one and put $q_t(x)=\int\eta(s)q(x+ts)\,ds$. Then (4) gives
$$
 \|p-q_t\|_{L^1(-2,2)}\le CtD,\qquad
 \|q_t'\|_{L^1(-2,2)}\le CD,
$$
the latter by integrating against $-t^{-1}\eta'(s)$ and subtracting $p(x)$. The one-dimensional Poincaré inequality thus gives $\int_{-2}^2|p-c|\le CD$ for some $c$. Recover $W=P-tA$ on $Q_1$ from the first characteristic formula to prove (3). For $a=0$ apply the same argument at $t>0$ with $F$ replaced by $F-t^2A_x$; all characteristics used above stay inside $Q_7$, so only the error norms on $Q_7$ are needed. Now $t^2\|A_x\|_{C^1(Q_7)}\to0$ for the fixed smooth input.

**Elliptic case $a=-t^2$, $0<t\le1$.** We have
$$
 A_{yy}+t^2 A_{xx}=F_x-E_y .
$$
The interior estimate
$$
 \int_{Q_1} (|A_y|+t|A_x|)\le CD
$$
is uniform in $t$. In fact, for each center $(x,y)$ apply the unit-disk gradient estimate at zero to $v(\xi,\zeta)=A(x+t\xi,y+\zeta)$. It says
$|\nabla v(0)|\le C(\int_{B_1}|v|+\|\Delta v\|_\infty)$:
subtract the Newtonian potential of $1_{B_1}\Delta v$ (the logarithm and its first derivatives are locally integrable) and use the harmonic interior estimate. Integrate the center over $Q_1$ and use Fubini, integrating translations of $A$ without any loss of $1/t$. Thus (2) bounds $\int_{Q_1}|\nabla W|$ by $CD$, and Poincaré proves (3).

For a smooth real vector field $V=(V_1,V_2)$ let
$$
 S=\operatorname{sym} D V,\qquad W=\tfrac12(\partial_y V_1-\partial_x V_2).
$$
Then
$$
 W_x=\partial_y S_{11}-\partial_x S_{12},\qquad
 W_y=\partial_y S_{12}-\partial_x S_{22}.
\tag{5}
$$
For any constant symmetric unit matrix $B$, let $\Pi_B$ denote orthogonal projection onto the **perpendicular** complement of its span. We obtain
$$
 \inf_c \int_{Q_1}|W-c|
 \le C\left(\int_{Q_{32}} |S|+\|\Pi_B S\|_{C^2(Q_{32})}\right).
\tag{6}
$$
Indeed rotate both domain and target to diagonalize $B$ with $|B_{11}|\ge|B_{22}|$, preserving $W$ up to sign. Write $S=\mu B+R$, $R=\Pi_B S$. Apply (3) with $A=B_{11}\mu$, $a=-B_{22}/B_{11}$ and errors from the first derivatives of $R$ in (5). Use the fixed dilation from $Q_1,Q_8$ to $Q_2,Q_{16}$ in rotated coordinates, so the former contains the original $Q_1$ and the latter is contained in the original $Q_{32}$.

## 2. Telescoping the direction cost

Use (5) now for a periodic vector field $U$ on $\mathbb T^2$. Normalize $\|S\|_1=1$. Take a nonnegative smooth probability mollifier supported in $Q_1$, writing $P_b$ for convolution at radius $b$ with its periodized rescaling. Define
$$
 V(t)=\int_{\mathbb T^2}\left|\frac{1}{4t^2}\int_{z+Q_t} S\right|\,dz,\qquad 0<t\le 1/4 .
$$
Thus $0\le V(t)\le1$. Let $\delta=2^{-k}$ with $k\ge1$ and $h=t/64$. The block estimate is
$$
 \|P_{\delta h} W-P_h W\|_1
 \le C\left[1+\delta^{-4}\sqrt{V(t\delta^6)-V(t)}\right].
\tag{7}
$$

To prove this fix $z$ and the parent square $Q=z+Q_t$, unwrapped if necessary. Partition $Q$ into equal squares $Q'$ of radius $t\delta^6$. Set
$$
 M_Q=\int_Q |S|,\qquad
 A_{Q'}=\int_{Q'} S,\qquad A_Q=\sum_{Q'} A_{Q'},\qquad
 D_Q=\sum_{Q'}|A_{Q'}|-|A_Q|\ge0 .
$$
Choose $B=A_Q/|A_Q|$ when $A_Q\ne0$, arbitrary unit symmetric $B$ otherwise. We have
$$
 \sum_{Q'}|\Pi_B A_{Q'}|\le\sqrt{2 M_Q D_Q}.
\tag{8}
$$
Indeed $|\Pi_B A|^2\le2|A|(|A|-B:A)$, where the colon denotes the Euclidean matrix pairing. Apply Cauchy–Schwarz and sum.

Apply (6) on rescaled coordinates $z+hX$ to the mollified field $h^{-1}(P_{\delta h}U)(z+hX)$, whose symmetric and skew parts are the corresponding mollified matrices evaluated there. In $Q_{32}$ these use only input in $Q$. For derivatives of order $j\le2$ in $X$, the convolution kernel as a function of its physical input has supremum bounded by $C t^{-2}\delta^{-2-j}$ and first derivatives in that input bounded by $Ct^{-3}\delta^{-3-j}$. Replace the kernel on each $Q'$ by its value at the center. The error is at most $C t^{-2}\delta M_Q$, and the constant part is bounded by (8). Thus
$$
 \|\Pi_B(P_{\delta h} S)(z+h\,\cdot)\|_{C^2(Q_{32})}
 \le C t^{-2}(\delta M_Q+\delta^{-4}\sqrt{M_Q D_Q}).
$$
The rescaled $L^1$ norm of the symmetric part costs only $Ct^{-2}M_Q$. Consequently for a constant $c_z$,
$$
 \int_{z+Q_h}|P_{\delta h}W-c_z|
 \le C(M_Q+\delta^{-4}\sqrt{M_Q D_Q}).
$$
On $z+Q_{h/2}$ this also bounds, up to a factor two, the $L^1$ norm of $(I-P_{h/2})P_{\delta h}W$, by local convolution and cancellation of the constant.

Average over $z$. The left integral acquires the factor $h^2$, and the right averages are controlled by
$$
 \int M_Q\,dz=4t^2,\qquad
 \int D_Q\,dz=4t^2\big[V(t\delta^6)-V(t)\big].
$$
The second identity follows since every child center is a fixed translate of $z$, with the child areas summing to the parent area. Use Cauchy–Schwarz for the square root. This gives the bound in (7) for $(I-P_{h/2})P_{\delta h} W$.

To finish (7), we have $\|\nabla P_b W\|_1\le C/b$ by (5). Hence
$\|(P_{\delta h}-I)P_{h/2}W\|_1\le C\delta$.
Also $\|P_{h/2}W-P_h W\|_1\le C$: insert $P_{h/2}P_h W$ between them, apply the first moment bound of each mollifier and the gradient bound for the other. These estimates prove (7) without requiring a convolution semigroup.

## 3. Upper bounds

Take $t_j=\delta^j/4$, $h_j=t_j/64$ and let $J$ be the first index with $h_J\le c/N$ for a sufficiently small fixed $c>0$. By Bernstein's inequality,
$\|W-P_{h_J}W\|_1\le C N h_J\|W\|_1\le\frac12\|W\|_1$.
At the other end $\|P_{h_0}W\|_1\le C$ by mean zero, (5) and Poincaré. Now (7) and Cauchy–Schwarz yield
$$
 \|W\|_1\le C(J+1+\delta^{-4}\sqrt{6J}),
$$
since $\sum_{j=0}^{J-1}(V(t_{j+6})-V(t_j))\le6$. Choose $k=\lfloor\frac1{16}\log_2\log N\rfloor$ for sufficiently large $N$. Then $J\asymp\log N/\log\log N$ and $\delta^{-4}\le(\log N)^{1/4}$, proving the upper bound for $L_{N,2}$. The case $S=0$ also follows from (5) and mean zero of $W$.

In any dimension apply the planar estimate to each pair of components on coordinate two-tori, the other variables fixed, then integrate and sum. Finally take $U=(f_x,-f_y)$ in dimension two. Then $S=\operatorname{diag}(f_{xx},-f_{yy})$ and $W=f_{xy}$, proving the asserted upper bound for $K_N$.

## 4. Lower bound: a differentiated Riesz product

Let $m\ge2$ be the number of stages, $L=m^4$, $b=2m^{14}$, $\sigma_j=(-1)^j$, and $w_j=b^j(x+\sigma_j y)\bmod1$ for $1\le j\le m$. On the circle put $r_0=1$ on $[0,1/2)$ and $-1$ on $[1/2,1)$. Write $r$ for its Fejér mean of order $L$, so
$$
 \int r=0,\qquad |r|\le1,\qquad
 \|r-r_0\|_1\le C\log(2L)/L,\qquad \|r'\|_\infty\le C L^2.
$$
The error follows by integrating the $L^1$ translation modulus $O(|a|)$ against the Fejér kernel bounded by $C\min(L,1/(La^2))$ for $|a|\le1/2$. The derivative estimate follows by summing Fourier coefficients.

Define
$$
 P_j=\prod_{i=1}^{j}(1+r(w_i)),\qquad
 P_j^0=\prod_{i=1}^{j}(1+r_0(w_i)),\qquad P_0=P_0^0=1.
$$
The digits $d_j=\lfloor b w_j\rfloor$ are independent uniform on $\{0,\ldots,b-1\}$. In fact $(x+y,x-y)\bmod1$ is uniform on the two-torus by surjectivity of the integer homomorphism, and we read distinct base-$b$ digits of each independent coordinate. Since $b$ is even, $r_0(w_j)$ are independent fair signs determined by the digits. On the event of the first negative sign at $j$, of probability $2^{-j}$,
$$
 \left|\sum_{i=1}^m \sigma_i(P_i^0-P_{i-1}^0)\right|\ge 2^{j-1},
$$
because the preceding alternating sum has the same sign as the last nonzero term, or vanishes. The $L^1$ norm is therefore at least $m/2$.

For a digit $d$, take $e_d$ the supremum of $|r-r_0|$ on its half-open digit interval. Its digit average $\epsilon$ is at most $C(\log(2L)/L+L^2/b)$, using that $r_0$ is constant there. Each factor $1+r(w_i)$ lies between zero and $1+r_0(w_i)+e_{d_i}$. Telescoping products and using digit independence thus gives
$$
 \|P_j\|_1\le(1+\epsilon)^j,\qquad
 \|P_j-P_j^0\|_1\le j\epsilon(1+\epsilon)^{j-1}.
$$
In particular $\sup_j\|P_j\|_1\le C$ and $m^2\epsilon=o(1)$, so
$$
 \left\|\sum_{j=1}^m \sigma_j r(w_j)P_{j-1}\right\|_1
 =\left\|\sum_{j=1}^m\sigma_j(P_j-P_{j-1})\right\|_1
 \ge m/2-o(1).
\tag{9}
$$

Let $R$ be the mean-zero periodic solution of $R''=r$, a trigonometric polynomial of degree at most $L$ with $\|R\|_\infty+\|R'\|_\infty\le C$ by integration. Set
$$
 f=\sum_{j=1}^m b^{-2j} R(w_j) P_{j-1}.
$$
The Hessian terms with both derivatives on $R$ give $P_m-1$ for **each** pure derivative, and the sum in (9) for the mixed derivative. The rest has $L^1$ norm at most
$$
 C\sum_{j=1}^m\left(b^{-j}\|\nabla P_{j-1}\|_1
                       +b^{-2j}\|D^2P_{j-1}\|_1\right)
 \le C m(L/b+L^2/b^2)=o(1),
$$
by Bernstein's inequality since $P_{j-1}$ has degree at most $2L b^{j-1}$ and bounded $L^1$ norm. This yields a quotient at least $c m$ at degree at most $2L b^m$. As $\log(2L b^m)\le C m\log m$, we may take $m=\lfloor c'\log N/\log\log N\rfloor$ for small $c'>0$ and all large $N$. This proves the matching lower bound for $K_N$. The vector field $(f_x,-f_y)$, extended by zeros in higher dimensions, gives it for $L_{N,d}$ as well. $\square$

## Reproducibility

The proof is analytic. It does not use computer calculations or a finite search.
