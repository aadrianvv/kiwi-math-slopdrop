# A sharp square-root counterexample to the conjectured near-$L^1$ blow-up for differential inequalities

Research draft. Proposed argument, not externally reviewed.

## Result and provenance

On $\mathbb R^2$ put $D=\partial_x^2-\partial_y^2$, $\Delta=\partial_x^2+\partial_y^2$ and
$$
 A=\Delta^2 f,\qquad B=D\Delta f,\qquad W=D^2 f.
$$
Define $c_p$ for $p>1$ by the optimal inequality
$$
 \|W\|_p^p \le c_p\left(\|A\|_p^p+\|B\|_p^p\right)
 \qquad(f\in C_c^\infty(\mathbb R^2)).
\tag{1}
$$

**Theorem.** As $p\downarrow1$,
$$
 \boxed{c_p\asymp (p-1)^{-1/2}.}
$$
The optimal constant with unpowered norms $\|W\|_p/(\|A\|_p+\|B\|_p)$ has the same order. Indeed $c_p^{1/p}$ is comparable to that norm constant, and $(p-1)^{(p-1)/(2p)}\to1$.

This contradicts [Kazaniecki, Stolyarov and Wojciechowski, *Anisotropic Ornstein noninequalities*, Analysis & PDE **10** (2017), (14) on p. 364 and Conjecture 19 on p. 365](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf#page=16) ([2015 preprint, Conjecture 4, p. 13](https://arxiv.org/pdf/1505.05416#page=13)). The constant in (14) is on $p$th powers as in (1). All three operators have the same ordinary order, four. The first operator of their conjecture, here $D^2$, is not a linear combination of $\Delta^2,D\Delta$: relative to the symbol of $\Delta^2$ the three multipliers are $c^2,1,c$ with
$$
 c(\xi)=\frac{\xi_1^2-\xi_2^2}{\xi_1^2+\xi_2^2}
$$
taking all values in $[-1,1]$. Linear independence would predict $c_p\gtrsim(p-1)^{-1}$ under their conjecture. This does not contradict [Cassese, Theorem 6.2](https://arxiv.org/pdf/2512.02784#page=29) on first-order operators with a rank condition on the kernel, nor is the parameter a frequency cutoff. The [frequency-cutoff theorem](../ornstein-sharp-bernstein/PROOF.md) and the [separate-convexity counterexample to Conjecture 20](../separately-convex-homogeneity/PROOF.md) are distinct results; this proof uses neither.

The upper bound uses a nonlinear correction to the output of the harmonic extension. Its gradient is controlled by how much the *direction* of $(A,B)$ changes under Poisson averaging, not by all the radial variation. For sharpness a two-stage martingale alternately changes that direction and doubles or kills its radial size.

## 1. Harmonic setup

We first work on the probability torus $\mathbb T^2$, with smooth periodic real $f$. Write $A_0,B_0,W_0$ for the three outputs and $U_0=(A_0,B_0)$. Let $P_t$ be the Poisson semigroup with multiplier $e^{-2\pi t|\xi|}$. In the upper half-cylinder put $U=(A,B)=P_t U_0$ and $W=P_t W_0$. Write $\nabla,\mathcal L$ for the full three-dimensional gradient and Laplacian including $t$. All these extension components are harmonic. Put
$$
 \epsilon=p-1,\qquad
 M=P_t M_0,\qquad M_0=|U_0|+\epsilon|W_0|+\kappa
$$
for an auxiliary $\kappa>0$. We work with $0<\epsilon<1/2$. Euclidean vector norms are used throughout.

Choose $\Phi$ smooth off zero, Lipschitz and one-homogeneous, odd, with $\Phi(X,Y)=Y^2/X$ for $|Y|\le2|X|$, $X\ne0$. For instance multiply that formula by a smooth cutoff of $Y/X$ vanishing for $|Y/X|\ge3$, setting $\Phi=0$ on $X=0$. Define
$$
 Z=W-\Phi(U),\qquad R=(Z^2+\epsilon M^2)^{1/2}.
$$
We will bound $\int R(x,0)^p\,dx$.

We record the integration facts to be used. For a continuous periodic function $G$ on the half-cylinder with spatial mean tending to finite values at $0,\infty$, one has
$$
 \int t\,d(\mathcal L G)=
 \lim_{t\downarrow0}\int G(x,t)\,dx-\lim_{t\to\infty}\int G(x,t)\,dx
\tag{2}
$$
whenever the Laplacian is a signed measure integrable with weight $t$. The integral on the left spans $x\in\mathbb T^2,\,0<t<\infty$. To prove it, test with $t(\chi(t/T)-\chi(t/s))$, where $\chi$ is smooth nonincreasing, one on $[0,1]$ and zero beyond 2. Let $s\downarrow0,T\to\infty$. The second derivatives of the test function have bounded $L^1$ norms, with integral $1$ near $s$ and $-1$ near $T$. When the Laplacian is nonnegative, the same argument proves finiteness and (2) by monotone convergence. For the functions here the boundary values exist uniformly, by continuity of the data and Poisson convergence to the means at infinity.

For the harmonic functions $M,U$ this gives
$$
 \epsilon\int t M^{p-2}(|\nabla M|^2+|\nabla U|^2)\,dx\,dt
 \le C\|M_0\|_p^p .
\tag{3}
$$
Indeed $\mathcal L M^p=p\epsilon M^{p-2}|\nabla M|^2$. Apply (2) also to $(|U|^2+\kappa^2)^{p/2}$, whose Laplacian is at least
$p\epsilon (|U|^2+\kappa^2)^{(p-2)/2}|\nabla U|^2$ by the Hessian formula. Use $M\ge |U|+\kappa$.

Another useful bound is
$$
 \int t M^{p-1}\,d(\mathcal L |U|)\le C\|M_0\|_p^p .
\tag{4}
$$
The measure $\mathcal L|U|$ is nonnegative by convexity and harmonicity, with finite weighted mass by (2). Apply (2) to $|U|M^{p-1}$. In the product rule the terms other than $M^{p-1}\mathcal L|U|$ are
$$
 2\epsilon M^{p-2}\nabla M\cdot\nabla |U|
 +\epsilon(p-2)|U|M^{p-3}|\nabla M|^2 ,
$$
whose weighted absolute integrals are bounded by (3). The boundary contribution at zero is at most $\|M_0\|_p^p$, and the limit at infinity is zero since both components of $U_0$ have zero mean. This proves (4), with signed-measure integrability in (2) justified also by boundedness of $M$ for the fixed input.

## 2. The angular estimate

For $t>0$ define
$$
 J(x,t)=P_{t/2}|U(\cdot,t/2)|(x)-|U(x,t)|\ge0.
$$
We claim
$$
 t^2|\nabla Z(x,t)|^2\le C (|U(x,t)|+J(x,t))J(x,t)
\tag{5}
$$
almost everywhere.

At a point with $U=U(x,t)\ne0$, let $e=U/|U|$ and $\ell=(-e_2,e_1)$. Write $(a,b)=\nabla_{\mathbb R^2}\Phi(e)$. The symbols satisfy
$$
 c^2-a-bc=g_e(\xi)\,(\ell_1+\ell_2 c),
\tag{6}
$$
where $g_e$ is homogeneous of degree zero with uniform smooth bounds on the frequency circle. Indeed for $|e_2|\le2|e_1|$, setting $z=e_2/e_1$ gives $a=-z^2,b=2z$, so the left side is $(c-z)^2$ and one can take $g_e=(c-z)/e_1$. Otherwise the divisor is uniformly separated from zero on $|c|\le1$.

Freeze these coefficients at the point. The $j$th component of $t\nabla Z$ there equals a convolution on $\ell\cdot U(\cdot,t/2)$ with multiplier
$$
 g_e(\xi)\,t\, d_j(\xi) e^{-\pi t|\xi|},\qquad
 d_j\in\{2\pi i\xi_1,2\pi i\xi_2,-2\pi|\xi|\}.
$$
Each kernel is bounded in absolute value by $C$ times the Poisson kernel at $t/2$. To check this, at scale one in $\mathbb R^2$ use smooth dyadic annuli $|\xi|\asymp s\le1$. Rescaling gives inverse kernels bounded by $C s^3(1+s|x|)^{-5}$ via integration by parts. The high-frequency part decays rapidly. Summing gives $C(1+|x|)^{-3}$, comparable to the planar Poisson kernel at $1/2$. Dilate and periodize; at frequency zero the multiplier is zero.

It follows that $t|\nabla Z|\le C P_{t/2}|\ell\cdot U(\cdot,t/2)|$. For this probability averaging, the random vector $V=U(\cdot,t/2)$ has mean $U(x,t)$, so Cauchy–Schwarz and
$|\ell\cdot V|^2\le2|V|(|V|-e\cdot V)$
give (5). Points with $U=0$ are negligible by interior real analyticity unless $U$ is identically zero, in which case $W$ vanishes as well.

Since $M\ge |U|+J$, (5) yields
$$
 \begin{aligned}
 \int t M^{p-2}|\nabla Z|^2\,dx\,dt
 &\le C\int (|U|+J)^{p-1}J\,dx\,\frac{dt}t \\
 &\le C\int_0^\infty
      (\|U(\cdot,t/2)\|_p^p-\|U(\cdot,t)\|_p^p)\,\frac{dt}t
 \le C\|U_0\|_p^p .
 \end{aligned}
\tag{7}
$$
In the second line use $a^{p-1}(a-b)\le a^p-b^p$ for $a\ge b\ge0$ and Jensen on the Poisson average. The final integral telescopes to $(\log 2)\|U_0\|_p^p$ by the two boundary limits. In contrast with (3), this estimate costs no $\epsilon^{-1}$.

## 3. Completing the upper bound

We have the measure inequality
$$
 |\mathcal L Z|=|\mathcal L\Phi(U)|\le C\,\mathcal L |U| .
\tag{8}
$$
Indeed $C|\cdot|\pm\Phi$ are convex for large fixed $C$: off the origin the radial direction is in the Hessian kernel by homogeneity, and the tangential second derivatives are bounded by $C/|U|$; across zero along a line convexity follows from oddness of $\Phi$. A convex function of the harmonic vector is subharmonic, by the mean-value property and Jensen's inequality. This proves (8) even at zeros of $U$.

For $R^p$ the chain rule gives the upper bound
$$
 \mathcal L R^p
 \ \le\ p R^{p-2}(|\nabla Z|^2+\epsilon|\nabla M|^2)\,dx\,dt
       +p R^{p-1}|\mathcal L Z|.
\tag{9}
$$
This uses the Hessian of the $p$th power of the Euclidean norm on $(Z,\sqrt\epsilon M)$, whose eigenvalues lie between zero and $pR^{p-2}$, and the harmonicity of $M$. The full signed measure is bounded in absolute value by the same right side. The distributional chain rule here follows by local mollification: $Z$ is locally Lipschitz, the derivatives converge in local $L^2$, the coefficients converge uniformly on compact sets because $M\ge\kappa$, and the mollified Laplacians have locally bounded total variation by (8).

Since $R\ge\sqrt\epsilon M$ and $R\le C M/\epsilon$, we have
$$
 R^{p-2}\le\epsilon^{-1/2}M^{p-2},\qquad
 R^{p-1}\le C M^{p-1},
$$
using boundedness of $\epsilon^{-\epsilon}$. By (3), (4), (7) and (8) the right side of (9) is integrable with weight $t$ and costs at most $C\epsilon^{-1/2}\|M_0\|_p^p$. At infinity $R^p$ tends to $\epsilon^{p/2}(\int M_0)^p$. Apply (2) and then let $\kappa\downarrow0$:
$$
 \|W_0-\Phi(U_0)\|_p^p
 \le C\epsilon^{-1/2}(\|U_0\|_p^p+\epsilon^p\|W_0\|_p^p).
$$
Since $|\Phi(U_0)|\le C|U_0|$, the $W_0$ term on the right can be absorbed for sufficiently small $\epsilon$. This proves the torus upper bound. By common homogeneity of the three operators, rescale any compactly supported smooth function into the interior of a period cell and periodize to obtain (1) on $\mathbb R^2$. Complex inputs follow by taking real and imaginary parts separately.

## 4. A matching martingale

We now construct a finite martingale $(X,Y,V)$ starting at zero whose increments point in directions
$$
 (1,c,c^2),\qquad -1\le c\le1 .
\tag{10}
$$
The direction and scalar size of each increment are predictable and its sign is an independent fair sign. For an integer $n\ge1$ put $\delta=\gamma/\sqrt n$ with a small absolute $\gamma>0$.

Start with a fair sign times $(1,0,0)$. It suffices to describe the subsequent process on the positive branch, negating the whole construction on the other branch. Call the state active while $X>0$ and $|Y/X|<1/4$. Each of $n$ rounds uses two fresh signs, keeping inactive states fixed:

1. On an active state put $z=Y/X$. Take the increment $\sigma\delta X(1,1,1)$, with $\sigma$ a fair sign. The new state $(X',Y',V')$ has $X'=X(1+\sigma\delta)$ and $z'=Y'/X'=(z+\sigma\delta)/(1+\sigma\delta)$.
2. Take the increment $\sigma'X'(1,z',z'^2)$, with a second fair sign $\sigma'$. Thus $X,Y$ either double from the primed state, or both vanish. In either case freeze thereafter if inactive. This second step is performed even if $|z'|\ge1/4$.

For small $\gamma$, $|z'|\le1/2$, so all directions are allowed. On the positive branch $X$ is nonnegative of mean one at each stage, $|Y|\le X/2$, and $X\le 3^n$. The final $p$th moments satisfy
$$
 \mathbb E(|X|^p+|Y|^p)\le 2\cdot 3^{n(p-1)} .
\tag{11}
$$

At the start of each round the expected active mass $\mathbb E[X\,1_{\rm active}]$ is at least $1/2$ on the positive branch. To see this, track $X z^2$, defined to be zero when $X=0$. Under weighting by $X'/X=1+\sigma\delta$, the conditional mean of $z'$ in the first step is $z$, and $|z'-z|\le C\delta$. Hence the conditional expectation of the tracked quantity increases by at most $C\delta^2 X$; the second step preserves it in expectation. Starting at zero, its expectation is at most $C n\delta^2=C\gamma^2$. On inactive states with $X>0$, $z^2\ge1/16$, proving the assertion for small $\gamma$.

When the second step kills $X$, the final $V$ is
$$
 V'-X'z'^2
 = V-Xz^2+X\frac{\sigma\delta(1-z)^2}{1+\sigma\delta}.
$$
For the two values of $\sigma$ these expressions differ by at least $c\delta X$, uniformly for active states. Their average absolute value is at least half the distance. Since killing has probability $1/2$ and the killing events across rounds are disjoint, the expected final $|V|$ is at least $c n\delta\gtrsim\sqrt n$. The same holds on the negated branch. Choose $n=\lfloor1/(p-1)\rfloor$. By (11) and Jensen this gives
$$
 \frac{\mathbb E|V|^p}{\mathbb E(|X|^p+|Y|^p)}
 \gtrsim n^{p/2}\gtrsim (p-1)^{-1/2}.
\tag{12}
$$

## 5. Realizing the martingale with the differential operators

Here are details of the transference so that no quantitative laminate approximation is required. Fix the finite tree. Label every internal node with its own independent fair sign, using that sign only if the process reaches the node. This leaves the terminal law unchanged. Order the nodes so every ancestor precedes its descendants. On independent circle variables $\theta_1,\ldots,\theta_m$ the terminal triple is now
$$
 \sum_{j=1}^m h_j(\theta_1,\ldots,\theta_{j-1})\, r_j(\theta_j)\,(1,c_j,c_j^2).
$$
Here $r_j$ is a fair sign on the two half-circles, and $h_j$ is the signed increment size times the indicator that all ancestors took the specified signs. Approximate the finitely many $c_j$ by values of $c(v_j)$ for $v_j\in\mathbb Z^2\setminus\{0\}$, by density of rational directions. Approximate the $h_j$ and $r_j$ by real trigonometric polynomials, with $r_j$ of mean zero. These replacements approximate the terminal triple in $L^p$ as closely as desired by finite summation and independence of the variables in each product. Below use these polynomial factors and the approximated directions.

Substitute $\theta_j=L^j v_j\cdot x$ modulo one with an integer $L\to\infty$. The joint distributions approach product Haar: each nontrivial fixed Fourier character has integral zero for large $L$, by the largest-index term in its vector frequency. Trigonometric approximation of continuous functions gives convergence of the moments of the polynomial triple. Let $A_L$ be the resulting first component. Its terms have nonzero frequencies with dominant part $lL^j v_j$, $l\ne0$, and lower terms $O(L^{j-1})$. Thus $A_L$ is mean zero for large $L$. Put $f_L=\Delta^{-2}A_L$ on this finite nonzero spectrum. The actual second and third outputs differ uniformly from the substituted ones by $o(1)$: the multipliers $c,c^2$ are continuous and even on directions, and there are only finitely many fixed Fourier coefficients before substitution. This proves the lower estimate on the torus.

Finally multiply a fixed periodic example by $\eta(x/R)$, $\eta\in C_c^\infty(\mathbb R^2)$ nonzero. After dividing norms by $R^{2/p}$ the terms with any derivatives falling on the cutoff vanish as $R\to\infty$, and the leading terms tend to the periodic norms times $\|\eta\|_p$ by periodic averaging. Thus the same lower estimate holds for compactly supported smooth inputs on $\mathbb R^2$. Together with the upper estimate this proves the theorem. $\square$
