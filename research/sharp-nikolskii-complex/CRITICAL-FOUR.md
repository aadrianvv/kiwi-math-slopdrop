# The sharp Nikolskii orders for sparse Fourier sums above $L^2$

Research draft. For the open range in T. Erdélyi, [*Inequalities for exponential sums*, Remark 2.8](https://arxiv.org/pdf/1602.02315#page=7), the answer has a transition at $4$, with a logarithmic gain exactly there. The proof is independent of the [sharp $L^2$ endpoint argument](PROOF.md).

## 1. Result

Let $\mathcal T_n$ consist of sums $f(t)=\sum_{j=1}^n c_j e^{i\lambda_jt}$ with arbitrary complex coefficients and distinct real frequencies, without a separation condition. Use Lebesgue norms on $[0,1]$. For every fixed $2<q<p\le\infty$,
$$
 \boxed{\displaystyle
 \sup_{0\ne f\in\mathcal T_n}\frac{\|f\|_p}{\|f\|_q}
 \asymp_{p,q} R_q(n)^{\,1-q/p},\qquad
 R_q(n)=
 \begin{cases}
 n^{2/q}, &2<q<4,\\
 \sqrt n\,(\log(2n))^{1/4}, &q=4,\\
 \sqrt n, &q>4 .
 \end{cases}}
 \tag{1}
$$
Here $q/\infty=0$. For $p=\infty$ the same order holds with $|f(0)|$ in place of $\|f\|_\infty$. These are orders, not claims about optimal multiplicative constants.

Erdélyi's Theorems 2.4–2.5 treat $q\le2$; his Theorem 2.10 gives an upper bound of order $n^{1/2+1/q}$ for $q>2$ with $p=\infty$. The classical polynomial lower bound and a square-root lower bound already suggest the two powers. Neither by itself sees the logarithm. The weighted and integrated $L^2$ leverage problems for sparse Fourier sums are different questions.

For the upper bound it suffices to prove
$$
 |f(0)|\lesssim_q R_q(n)\|f\|_q .
 \tag{2}
$$
Indeed one can start from any point in $[0,1]$ and rescale a segment of length at least $1/2$, in either direction, then use $\|f\|_p^p\le \|f\|_\infty^{p-q}\|f\|_q^q$ for finite $p$.

We construct a causal filter reproducing the value at zero. The frequencies are grouped at several scales. Two additional poles per group suppress a derivative cost; keeping the sum of Poisson kernels uniformly small permits a **single** time cutoff across all scales.

## 2. The grouping

Use a large absolute constant $A\ge 2$, chosen below. First work in the rescaled variable, with points $x_j=\lambda_j/A$. At each stage take the largest integer $m\ge1$ such that some interval $I=[u,u+L]$ of length $L=m^{3/2}$ contains at least $m$ remaining points. Use center $c=u+L/2$. The enlarged interval $J=[u-2L,u+3L]$ contains fewer than $4m$ remaining points, by maximality since $(4m)^{3/2}>5L$.

For the remaining points in $J$ form
$$
 P_J(x)=\sum_{x_j\in J}\frac{m}{(x-x_j)^2+m^2}.
$$
This has integral at most $4\pi m$. Choose cuts $a\in[u-2L,u-L]$ and $b\in[u+2L,u+3L]$ with
$$
 P_J(a),\ P_J(b)\le 4\pi m^{-1/2}.
$$
The group $B$ consists of all remaining points in $[a,b]$; record $m_B=m$, $c_B=c$ and remove the group. Repeat to exhaustion. Thus the $m_B$ are nonincreasing in construction order, $m_B\le |B|<4m_B$, and $|x_j-c_B|\le (5/2)m_B^{3/2}$ for $j\in B$. Centers of an earlier and a later group are at distance at least $m_B^{3/2}$ for the earlier parameter: the later core contains a point outside the earlier removed interval, whose boundary is at least $(3/2)m_B^{3/2}$ from the earlier center.

We claim the uniform bound
$$
 \sup_{x\in\mathbb R}
 \sum_B \left(
 P_B(x)+\frac{2m_B^2}{(x-c_B)^2+m_B^4}
 \right)\lesssim1,\qquad
 P_B(x)=\sum_{j\in B}\frac{m_B}{(x-x_j)^2+m_B^2}.
 \tag{3}
$$

Here are the details. In any dyadic class $M\le m_B<2M$ the centers are spaced by at least $M^{3/2}$. Thus the terms with numerator $2m_B^2$ sum to $O(M^{-2}+M^{-3/2})$, by comparison of a decreasing kernel with its integral on each side of $x$. For the $P_B$, centers at distance greater than $20M^{3/2}$ contribute $O(1/M)$ in total: the terms are $O(M^2/|x-c_B|^2)$. Only $O(1)$ near centers per class remain.

Call a group deep at $x$ if $x$ belongs to its removed interval and is more than $m_B^{9/8}$ from both cuts. For a group not deep at $x$, we have $P_B(x)\lesssim m_B^{-1/4}$. Outside the interval this follows by monotonicity from the nearest cut. Within distance $m^{9/8}$ of a cut each summand is at most $2(1+m^{1/4})$ times its value there, proving the assertion. These bounds sum over the near centers of all dyadic classes. If there are deep groups, take the earliest one, of parameter $m_0$. Its contribution is at most $4$. All later points are at distance at least $m_0^{9/8}$ from $x$, so a later near group contributes $O(M^2/m_0^{9/4})$. Summing over dyadic $M\le m_0$ proves (3).

## 3. The rational filter

Pass back to the original frequency variable. For each real frequency in $B$ use a pole with center $\lambda_j$ and width $A m_B$, and add two auxiliary poles with common center $A c_B$ and width $A m_B^2$. Write $(a_j,b_j)$ for the resulting list of centers and widths, now of size $d\le3n$, allowing coincidences. Thus $b_j\ge A$ and
$$
 \Gamma(x)=\sum_{j=1}^d\frac{b_j}{(x-a_j)^2+b_j^2},\qquad
 \sup_x\Gamma(x)\le C/A
 \tag{4}
$$
by (3). Put
$$
 H(z)=\prod_{j=1}^d \frac{z-a_j}{z-a_j+i b_j}.
$$
We use $\widehat g(x)=\int_{\mathbb R}g(t)e^{ixt}\,dt$, with inverse denoted by $F\mapsto F^\vee$. The rational function $1-H$ is the transform of $g_0$ supported on $[0,\infty)$, a finite sum there of terms $t^\ell e^{-(b_j+i a_j)t}$, $0\le\ell<$ pole multiplicity. This follows from partial fractions, with the same assertion for every subproduct in place of $H$. We prove
$$
 \|g_0\|_{q'}\lesssim_q R_q(n),\qquad q'=\frac{q}{q-1}.
 \tag{5}
$$

For dyadic $M$, let $H_M$ be the product of the factors in groups with $M\le m_B<2M$, including their auxiliary poles, and $N_M$ the number of original frequencies in those groups. We use
$$
 \|1-H_M\|_2^2\lesssim A N_M M,\qquad
 \|H_M'\|_2^2\lesssim \frac{N_M}{A M^3},
 \tag{6}
$$
where these norms are on the real line. For the first estimate, $|H_M|\le1$ on that line and $|1-H_M|^2\le 2\operatorname{Re}(1-H_M)$. The integral of the real part is $\pi\sum b_j$ over its poles: close the contour in the upper half-plane, using $1-H_M(z)=i\sum b_j/z+O(|z|^{-2})$ at infinity. Each group costs $O(A m_B^2)$ in that sum.

For the second estimate, fix one group of parameter $m$ and center $c$. Its product is $U D$, where $U$ is over its original frequencies and
$$
 D(x)=\left(\frac{x-Ac}{x-Ac+iL_*}\right)^2,\qquad L_*=A m^2 .
$$
For each factor $u$ of $U$, $|u'|=(1-|u|^2)/(Am)$ on the line, so $|U'|\le2/(Am)$ by
$$
 \sum_j (1-t_j)\prod_{i\ne j}t_i\le1\quad(0\le t_j\le1),
 \tag{7}
$$
the probability of just one failure in independent trials. Write $r=|x-Ac|$. When $r\le 6 A m^{3/2}$, $|D|\le 36/m$. When $r>6 A m^{3/2}$, $|U'|\lesssim A m^2/r^2$ by direct summation. Using $|D|=r^2/(r^2+L_*^2)$ and $|D'|\le 2 L_* /(r^2+L_*^2)$, both ranges give
$$
 |(U D)'|\lesssim \frac{L_*}{r^2+L_*^2}
 =\frac{1-|D|}{L_*}\le\frac{1-|U D|}{L_*}.
 \tag{8}
$$
For the near range we used $r^2/L_*^2\le36/m\le36$. The first bound in (8) has bounded integral per group, hence $\|H_M'\|_1\lesssim N_M/M$. The final bound and (7) give $\|H_M'\|_\infty\lesssim1/(AM^2)$, proving (6).

Take a dyadic time $T>0$. By Plancherel and $|e^{it/T}-1|\gtrsim1$ on $[T,2T]$,
$$
 \begin{aligned}
 \|g_0\|_{L^2[T,2T]}
 &\lesssim \|H(\cdot+1/T)-H\|_2\\
 &\le\sum_M \min\{2\|1-H_M\|_2,\ T^{-1}\|H_M'\|_2\}\\
 &\lesssim_A\sum_M\sqrt{N_M M}\min\{1,(TM^2)^{-1}\}.
 \end{aligned}
$$
Here the products telescope with all other factors bounded by one. Put $\beta=1/2-1/q\in(0,1/2)$. Hölder on this time interval gives
$$
 \|g_0\|_{L^{q'}[T,2T]}
 \lesssim_A \sum_M \sqrt{N_M} M^{2/q-1/2}
 \min\{(TM^2)^\beta,(TM^2)^{\beta-1}\}.
$$
The last minimum is summable on dyadic scales. Taking the $\ell^{q'}$ norm over $T$ and applying the elementary sequence convolution inequality (the input sequence at index $-2\log_2 M$, zero elsewhere) gives
$$
 \|g_0\|_{q'}\lesssim_{A,q}
 \left(\sum_M [\sqrt{N_M} M^{2/q-1/2}]^{q'}\right)^{1/q'}.
 \tag{9}
$$
For $q\ne4$ use $N_M\le n$ and a geometric sum over $1\le M\le n$. For $q=4$ the expression is $(\sum_M N_M^{2/3})^{3/4}\lesssim\sqrt n(\log(2n))^{1/4}$ since $\sum N_M=n$. This proves (5) for the fixed absolute $A$.

## 4. A single exact cutoff

We show that $1-H$ can be changed to the transform of a filter supported on $[0,1]$, still equal to one at the frequencies, at a cost of $O(\sqrt n)$ in $L^2$ of the change. This step uses the full grouping estimate (4).

Consider the space of functions $u$ on the positive half-line spanned by $t^\ell e^{-(b_j+i a_j)t}$, with $0\le\ell<$ multiplicity for each distinct pole. Extend by zero on the negative half-line. Put
$$
 U(z)=\widehat u(z)=\frac{P(z)}{\prod_j(z-a_j+i b_j)},\qquad
 B(z)=\prod_j\frac{z-a_j-i b_j}{z-a_j+i b_j},
$$
where $\deg P<d$. Then $V(z)=B(z)\overline{U(\bar z)}$ is rational of the same form as $U$, so $V=\widehat v$ for $v$ in the same space. We have $\|v\|_2=\|u\|_2$ and $U(z)=B(z)\overline{V(\bar z)}$. Since all $b_j\ge A\ge2$,
$$
 |B(x-i)|^2
 =\prod_j\left(1+\frac{4b_j}{(x-a_j)^2+(b_j-1)^2}\right)
 \le \exp(16\Gamma(x))\le e,
$$
choosing $A$ large enough once and for all by (4). Thus Plancherel on this line gives
$$
 \int_0^\infty e^{2t}|u(t)|^2\,dt
 \le e\int_0^\infty e^{-2t}|v(t)|^2\,dt\le e\|u\|_2^2 .
$$
In particular $\int_1^\infty |u|^2\le e^{-1}\|u\|_2^2$.

Also $|B'(x)|=2\Gamma(x)$, so $\|B'\|_2^2\lesssim d$ by (4) and $\int\Gamma=\pi d$. Write $b=(B-1)^\vee$, supported on $[0,\infty)$. The identity $U=B\overline V$ on the line gives, for $t>0$,
$$
 u(t)=\int_0^\infty b(t+s)\overline{v(s)}\,ds ,
$$
since $\overline V$ alone has inverse transform supported on the negative half-line. These identities hold pointwise for $t>0$ by continuity. Hence
$$
 |u(1)|\le\|t b(t)\|_2\|v\|_2
 =(2\pi)^{-1/2}\|B'\|_2\|u\|_2
 \lesssim\sqrt n\,\|u\|_{L^2[0,1]} .
 \tag{10}
$$

By finite-dimensional Hilbert space duality there is $e_0\in L^2[0,1]$ of norm $\lesssim\sqrt n$ such that $u(1)=\int_0^1 e_0(s)u(s)\,ds$ for every such $u$. Set $e(t)=e_0(1-t)$ on $[0,1]$, zero elsewhere. Define
$$
 g=e+g_0-g_0*e,\qquad
 \widehat g=1-H+H\widehat e.
$$
For $t>1$ the function $s\mapsto g_0(t-1+s)$ on $s\ge0$ belongs to the space used in (10). Consequently $(g_0*e)(t)=g_0(t)$. All terms are causal, so $g$ is supported on $[0,1]$. Also $\widehat g(\lambda_j)=1$ for every original frequency, and $\|g-g_0\|_2\le\|e\|_2$ by $|H|\le1$. Using only the unit interval for this last error, since $q'<2$,
$$
 \|g\|_{L^{q'}[0,1]}\le\|g_0\|_{q'}+\|e\|_2\lesssim_q R_q(n).
$$
Now $f(0)=\int_0^1 g(t) f(t)\,dt$, proving (2).

## 5. Matching lower bounds

We construct functions bounded by one, equal to one at zero, with
$$
 \int_0^1 |f|^q\lesssim_q 1/W,\qquad
 |f(t)|\gtrsim1\quad(0\le t\le c/W),
 \qquad W\asymp_q R_q(n)^q .
 \tag{11}
$$
This gives (1) simultaneously for all $p>q$, as $\|f\|_p\gtrsim_p W^{-1/p}$. It suffices to work for large $n$ and to allow uniform limits of $\mathcal T_n$. In particular a term $e^{i\lambda t}P(t)$ of polynomial degree at most $M-1$ costs at most $M$ frequencies: substitute $(e^{i\varepsilon t}-1)/(i\varepsilon)$ for $t$ in $P$ and take the limit. Coincident frequencies can be combined.

For $M\ge1$ put
$$
 F_M(t)=\left(\frac{\sin(M\arcsin\sqrt t)}{M\sqrt t}\right)^2,\qquad F_M(0)=1 .
$$
This is a polynomial of degree $M-1$ by the squared Chebyshev polynomial of the second kind at $\sqrt{1-t}$. It satisfies $0\le F_M\le\min(1,(M^2t)^{-1})$, and $F_M\gtrsim 1$ on $[0,c/M^2]$ for a sufficiently small absolute $c>0$. For $2<q<4$, take $f=F_n$ and $W=n^2$.

For $q>4$, let $W=n^{q/2}$ and take $f=n^{-1}\sum_{j=1}^n e^{i X_jt}$ with independent $X_j$ uniform on $[-W,W]$. Its mean is $\sin(Wt)/(Wt)$. The centered $q$-th absolute moment is $\lesssim_q n^{-q/2}$: for even exponents $2r\ge q$, expansion of the centered $2r$-th moment has at most $O_r(n^r)$ nonzero terms before division by $n^{2r}$, since no index can occur just once. Apply monotonicity of probability norms. The mean contributes $O_q(1/W)$ to the integrated moment, so some realization works. The lower bound near zero follows deterministically from the real parts.

At $q=4$ use all dyadic $M$ from $1$ to $\sqrt n$, their number $J\asymp\log(2n)$. Let
$$
 W=n^2J,\qquad k_M=\left\lfloor\frac{n}{JM}\right\rfloor\asymp\frac n{JM},\qquad
 f(t)=\frac1J\sum_M F_M(t)\frac1{k_M}\sum_{\ell=1}^{k_M}e^{iX_{M,\ell}t},
$$
with independent frequencies uniform on $[-W,W]$. This costs at most $\sum_M M k_M\le n$ terms. Again the real parts and the lower bound on $F_M$ give the lower estimate in (11). The mean is bounded in modulus by $\min(1,(Wt)^{-1})$. Expanding the centered fourth moment and retaining only index patterns without singletons gives
$$
 \mathbb E|f(t)-\mathbb E f(t)|^4
 \lesssim\left(\sum_M\frac{|F_M(t)|^2}{J^2 k_M}\right)^2
 \lesssim\frac{1}{J^2 n^2}\left(\sum_M M |F_M(t)|^2\right)^2.
$$
Splitting the dyadic sum at $M=t^{-1/2}$ bounds the last sum in parentheses by $C\min(\sqrt n,t^{-1/2})$. Its square has integral $O(J)$. Including the mean, $\mathbb E\int_0^1|f|^4\lesssim1/(J n^2)$, so (11) holds for a realization. This proves the critical logarithmic factor and completes the proof.
