# Almost-Lipschitz continuity and relaxation for jets of mixed smoothness

> **Verification campaign (2026-12):** VERIFIED (internal proof review, not peer review or formal verification) — [report](../../../review/reports/r305.md)

The [companion dichotomy](LIPSCHITZ.md) characterizes the full derivative lists for which the logarithmic loss can always be avoided.

## 1. Statements

Let $A$ be a nonempty finite set of distinct multiindices with $\lambda\cdot\alpha=1$ for every $\alpha\in A$, for some fixed positive weights $\lambda_j$. Write

$$
Jf=(\partial^\alpha f)_{\alpha\in A},\qquad f:\mathbb R^d\to\mathbb R^n,\qquad
E=(\mathbb R^n)^A.
$$

Put $Q=(0,1)^d$. We call $G:E\to\mathbb R$ jet-quasiconvex if

$$
G(z)\le \int_Q G(z+J\varphi(x))\,dx
\quad (z\in E,\ \varphi\in C_c^\infty(Q;\mathbb R^n)).
\tag{1}
$$

**Theorem 1.** Every locally bounded Borel $G$ satisfying (1) is locally Hölder for every exponent $0<\gamma<1$. More precisely, if $|G|\le K$ on a ball of radius $2R$, then on its concentric ball of radius $R/2$, for $0<|z-w|\le R/4$,

$$
 |G(z)-G(w)|\le C K \frac{|z-w|}{R}
 \left(\log\frac{eR}{|z-w|}\right)^q,
 \qquad q=2+4\max_{\alpha\in A}|\alpha|_2^2.
\tag{2}
$$

Here $|\alpha|_2^2=\sum\alpha_j^2$, and $C$ depends only on the list of indices and $n$. The exponent is not optimized. For $A=\{(4,0),(2,1),(0,2)\}$ one may take $q=1$. No semicontinuity or prior pointwise representative convention is assumed.

**Theorem 2.** In [A. Prosinski, *Existence of minimisers of variational problems posed in spaces of mixed smoothness*, Theorem 6.2, pp. 31–33](https://arxiv.org/pdf/2102.03930#page=31), the two alternative extra conditions (6.4) and (6.5) can both be dropped, with no restriction on the parities of the orders.

Explicitly, take $a_i$ positive integers, $\lambda_i=1/a_i$, $A$ the full list $\lambda\cdot\alpha=1$, $1<p<\infty$, and $\Omega$ a bounded open Lipschitz domain satisfying the weak $a$-horn condition there. Let $F:E\to[0,\infty)$ be continuous with $F(z)\le C(1+|z|^p)$ and $L^p$ coercive as in that paper (bounded energy controls the $L^p$ norm of the top jet on a fixed Dirichlet class). Set

$$
 QF(z)=\inf_{\varphi\in C_c^\infty(Q;\mathbb R^n)}
 \int_Q F(z+J\varphi)\,dx .
$$

Then for every $u\in W^{a,p}(\Omega;\mathbb R^n)$,

$$
 \inf_{u_j\rightharpoonup u\ \text{in }W^{a,p}}
 \liminf_j\int_\Omega F(Ju_j)\,dx
   = \int_\Omega QF(Ju)\,dx .
\tag{3}
$$

Here $W^{a,p}$ uses the derivatives with $\lambda\cdot\alpha\le1$. In particular no pointwise coercivity or Lipschitz estimate on $F$ is required. The continuity issue is discussed explicitly on [pp. 33–34 of Prosinski](https://arxiv.org/pdf/2102.03930#page=33). For common parity, directional convexity was already available from [Kazaniecki, Stolyarov and Wojciechowski (2017)](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf). The more recent [Kristensen, Prosinski and Strong, p. 2](https://arxiv.org/pdf/2610.15844#page=2) also discuss limitations of the directional convexity argument. Our estimates concern the integrand and relaxation, not the regularity of minimizers. This result is independent of the [affirmative endpoint factorization theorem](../r242-ornstein-mixed-parity/PROOF.md): no homogeneity of the integrand in its jet argument is assumed here.

## 2. Symbol positivity

By translation and dilation of the **jet** variable we take the ball in Theorem 1 to be $B_2(0)$. Ordinary convolution there preserves (1) by Fubini, using local boundedness. For now suppose $G$ is smooth. Differentiating (1) twice at zero amplitude gives

$$
 \int_Q D^2G(z)[J\varphi,J\varphi]\,dx\ge0 .
$$

For any output basis vector $e_c$ and real $\xi\ne0$, put

$$
 v_\beta=\mathrm i^{|\beta|_1}\xi^\beta e_c,\qquad \beta\in A .
$$

Then

$$
 D^2G(z)[\operatorname{Re}v,\operatorname{Re}v]
 +D^2G(z)[\operatorname{Im}v,\operatorname{Im}v]\ge0 .
\tag{4}
$$

Indeed use the real and imaginary parts of $N^{-1}\chi(x)e_c\exp(\mathrm i\sum_j N^{\lambda_j}\xi_jx_j)$ with a fixed nonzero real $\chi\in C_c^\infty(Q)$, add the inequalities and let $N\to\infty$. Derivatives falling on the cutoff cost a factor $O(N^{-\min\lambda_j})$, and the two squares cancel the oscillations exactly. The Hessian condition (4) is linear, so also persists under convolution. We do not assume that either direction separately gives a nonnegative second derivative.

## 3. Simultaneous bounds at logarithmically different smoothing scales

Index jet coordinates by $i=(\alpha,c)$, writing $e_i$ for their unit vectors. Put

$$
 q_i=2+4\left(\max_{\beta\in A}|\beta|_2^2-|\alpha|_2^2\right),
 \quad d(x)=1-|x|,\quad L_x(h)=\log(ed(x)/|h|).
$$

For a smooth $G$ as above set

$$
 S=\sup_{i,\ x\in B_1,\ 0<|h|\le d(x)/2}
 \frac{d(x)\,|G(x+he_i)-G(x)|}{|h|\,L_x(h)^{q_i}} .
$$

This is finite by smoothness on a neighborhood of the closed unit ball. We will bound it solely in terms of $K$. All constants through (7) are independent of $S,G$ and of the small scales.

Fix $x,i=(\alpha,c)$, put $d=d(x)$, $r=|h|/d$, $L=\log(e/r)$ and first take $r$ sufficiently small depending only on the fixed parameters. Smooth $G$ by a product of smooth nonnegative unit-mass bumps at widths

$$
 h_j=|h|L^{q_i-q_j-2}
$$

in the various jet coordinates, and denote the result by $H$. Here and below a bump of width $s$ is supported on $[-s,s]$. The sum of the widths is at most $d/8$, and $\log(ed/h_j)\asymp L$ uniformly, since only fixed powers of $L$ occur. At $y=x+te_i$, $|t|\le |h|$, we have

$$
 |H(y)-G(y)|\le C S r L^{q_i-2},
 \qquad |\partial_{jk}H(y)|\le
 \frac{C S}{d\,|h|} L^{q_j+q_k+2-q_i}.
\tag{5}
$$

For the first bound telescope coordinate increments in the convolution, noting that all relevant distances to the boundary are comparable to $d$, and $s\log(ed/s)^{q_j}$ is increasing for the small scales used. For the second, the differentiated product kernel has $L^1$ norm at most $C/(h_j h_k)$ and integrates to zero in coordinate $j$, including when $j=k$. Subtract the value with that displacement zero and apply the defining bound for $S$ in coordinate $j$.

Apply (4) to $H$ with $\xi_\ell=L^{8\alpha_\ell}$. Multiply the complex vector by the phase and scalar making coordinate $i$ equal to one; the sum of the two quadratic forms transforms by the squared modulus of this scalar. For every other nonzero coordinate $j=(\beta,c)$ the new coefficient $b_j$ satisfies

$$
 |b_j|L^{q_j-q_i}
 =L^{8\alpha\cdot(\beta-\alpha)+4(|\alpha|_2^2-|\beta|_2^2)}
 =L^{-4|\beta-\alpha|_2^2}\le L^{-4}.
$$

Thus every term other than $\partial_{ii}H$ has at least one factor $L^{-4}$ after combining its coefficients with (5). In particular

$$
 \partial_{ii}H(y)\ge -\frac{C S}{d\,|h|} L^{q_i-2}.
$$

Integrating against the triangle kernel $(|h|-|t|)_+$ and using (5) at the three points gives

$$
 G(x+he_i)+G(x-he_i)-2G(x)
 \ge - C S r L^{q_i-2}.
\tag{6}
$$

For positive or negative $h$ with $r$ small, apply (6) at $x+he_i$ to compare the forward increment with half the increment at step $2h$. Iterate with the same base point $x$ and steps $2^j h$ until reaching a fixed small fraction of $d$. Throughout the iteration the centers have distance comparable to $d$ from the boundary and the logarithms are at most $C L$. There are at most $C L$ steps. The terminal increment is at most $2K$, so

$$
 G(x+he_i)-G(x)\le C K r+C S r L^{q_i-1}.
\tag{7}
$$

For the opposite sign of the difference start the same estimate at $x+he_i$ with step $-h$, decreasing the admissible fixed fraction if needed. Divide by $r L^{q_i}$. For all sufficiently small $r$ the result is at most $C K+S/2$, by the gain of one logarithm. On the remaining fixed range of $r$ the bound is $C'K$ directly. Hence $S\le C''K$. Coordinate telescoping on the interior gives (2) for smooth $G$; if necessary restrict first to smaller distances and use $2K$ for the rest.

For the indicated three-index list, write $X,Y,Z$ for the three coordinates in a fixed output component. Axis frequencies in (4) give convexity in $X,Z$, hence an interior Lipschitz bound in those variables of size $C K$. Frequency $(1,1)$ gives

$$
 G_{YY}+G_{XX}-2G_{XZ}+G_{ZZ}\ge0 .
$$

At step $h$, mollify just in $X,Z$ at width $|h|$. This changes values by $O(K|h|)$ on interior balls, and the last three derivatives of the smoothed function are $O(K/|h|)$ by the Lipschitz bound and kernel cancellation. Thus the second difference in $Y$ is bounded below by $-C K |h|$. The same dyadic increment argument now gives (2) with one logarithm. All estimates here may be made on $B_1$ with steps up to a fixed small constant since the original bound holds on $B_2$.

## 4. Pointwise representatives

For a locally bounded Borel $G$ satisfying (1), first mollify in the jet variable at an ordinary scale tending to zero. The smooth estimates are uniform on compact subsets, so $G$ agrees almost everywhere with a continuous function $G_*$ satisfying the estimates (by local compactness and convergence in $L^1_{\rm loc}$; one may work on slightly smaller balls and pass to the limit).

To see that $G\le G_*$ **everywhere**, choose a nonnegative smooth bump $\chi$ compactly supported in $Q$, positive on a ball $B$ and zero off it. Use $\varphi=\epsilon\chi P$ in (1), with $P$ a random vector polynomial of degree at most $\max|\alpha|_1$ with coefficients uniformly distributed in a cube. At each point of $B$ the map from coefficients to $J(\chi P)$ is onto: the full ordinary jet of multiplication by $\chi$ is triangular with invertible diagonal there, and polynomials realize all such jets. Thus for fixed $z$ and $\epsilon>0$, almost every coefficient choice gives $G(z+J\varphi)=G_*(z+J\varphi)$ for a.e. point of $B$, by Fubini. Off $B$ the jet vanishes a.e. Cancel that part of (1) and let $\epsilon\downarrow0$, using the uniformly bounded coefficients, to get $G(z)\le G_*(z)$.

Conversely, choose $w\to z$ from the full-measure equality set. There is a compactly supported test with $J\varphi=z-w$ throughout a fixed smaller ball of volume $\theta>0$ and $|J\varphi|\le C|z-w|$ globally: multiply the polynomial with terms $(z-w)_\alpha x^\alpha/\alpha!$ by a fixed cutoff. No two distinct indices in $A$ are comparable coordinatewise, by positivity of the weights. Apply (1) at $w$, using $G\le G_*$ outside this smaller ball. It follows that

$$
 G_*(w)\le \theta G(z)+(1-\theta)(G_*(z)+o(1)).
$$

This gives the reverse inequality and finishes Theorem 1.

## 5. Relaxation

We give details both to track the assumptions of Theorem 2 and to ensure uniform boundedness of the recovery sequence. We use three results of [Prosinski](https://arxiv.org/pdf/2102.03930): Lemma 3.10 (quasiconvexity of the cell envelope of continuous data), Theorem 4.3 (coercivity criterion), and Theorem 5.9 (weak lower semicontinuity for nonnegative continuous jet-quasiconvex integrands of upper $p$-growth). These are prior to the additional hypotheses of his Theorem 6.2.

The cell infimum $QF$ is upper semicontinuous by continuity for each fixed test, is locally bounded since $0\le QF\le F$, and satisfies (1) by Lemma 3.10. Thus it is continuous by Theorem 1. For this continuous envelope of upper $p$-growth, the test inequality extends from smooth compactly supported tests to $W^{a,p}_0$ by strong approximation: the top jets converge in $L^p$, so the $p$-th powers are uniformly integrable. Theorem 5.9 gives the lower bound in (3).

For the upper bound, by Theorem 4.3 there are $c>0$ and $z_0$ such that $F(z)-c|z|^p$ satisfies (1) at $z_0$. This gives the following **uniform** estimate for all $z,\varphi$:

$$
 \int_Q |z+J\varphi|^p\le C\left(1+|z|^p+\int_Q F(z+J\varphi)\right).
\tag{8}
$$

Indeed start at $z_0$ and use a cutoff polynomial as in Section 4 to reach the constant $z$ on a fixed interior box $b+D_s Q$, $D_s=\operatorname{diag}(s^{\lambda_i})$. Add there $s\varphi(D_s^{-1}(x-b))$, extending by zero outside. Its jet is exactly the rescaled $J\varphi$. On the complement the absolute value of the integrand is bounded by $C(1+|z|^p)$. Apply (1) at $z_0$ and divide by the fixed box volume to get (8).

Fix $u$ and write $v=Ju$. For any $\delta>0$ choose finitely many smooth tests $\varphi_i$ on $Q$, smoothly extended by periodicity, including the zero test, and a measurable choice $i(x)$ such that

$$
 \int_\Omega\int_Q F(v(x)+J\varphi_{i(x)}(y))\,dy\,dx
 \le \int_\Omega QF(v)+\delta .
$$

Indeed one may take successive finite minima over a countable dense family of compactly supported tests in the uniform jet norm and use dominated convergence. By (8) the corresponding integral of $|v+J\varphi_{i(x)}|^p$ is bounded independently of $\delta\le1$. Replace the indicators of the finitely many pieces by smooth compactly supported functions $\chi_i$ in $\Omega$, valued in $[0,1]$, converging a.e. to them. For the fixed finite list, dominated convergence allows choosing this approximation to change each of those two double integrals by at most $\delta$, with the chosen jet now $\sum_i\chi_i(x)J\varphi_i(y)$.

Take positive integer frequencies $n_j=\lfloor N^{\lambda_j}\rfloor$, write $n x=(n_j x_j)_j$, and put

$$
 u_N=u+N^{-1}\sum_i\chi_i(x)\varphi_i(n x).
$$

All lower weighted derivatives of the perturbation tend uniformly to zero. Its top jet is $\sum_i\chi_i(x)J\varphi_i(n x)+o(1)$ uniformly, with the finite family fixed, by the product rule. Each of the energy and $p$-moment integrals converges to the corresponding double integral. To justify this, the error $o(1)$ is harmless by pointwise uniform continuity on the bounded jet range for each fixed $x$, followed by domination by $C_\delta(1+|v(x)|^p)$. The limiting two-variable integrand lies in $L^1(\Omega;C(\mathbb T^d))$, where diagonal averaging at $y=n x$ converges to product averaging by approximation with finite trigonometric sums with $L^1$ coefficients and the Riemann–Lebesgue lemma.

Finally take $\delta\downarrow0$ and choose $N$ large at each step. The energies approach the desired upper bound, the jets stay bounded in $L^p$ by (8), and the lower derivatives converge strongly. Thus the sequence converges weakly to $u$ in $W^{a,p}$ by reflexivity and uniqueness of the distributional limit. This proves (3).
