# A logarithm at the square-root scale in Ornstein inequalities near $L^1$

Research draft. Proposed proof, pending independent review.

## 1. Statement

Let $m$ be a positive multiple of four. Write

$$
 A=\partial_x^m f,\qquad B=\partial_y^m f,\qquad
 W=\partial_x^{m/2}\partial_y^{m/2}f .
$$

**Theorem.** For $p\downarrow1$, on $\mathbb R^2$ with smooth compactly supported tests, or on the probability torus with smooth periodic tests,

$$
 \boxed{\quad\sup_f\frac{\|W\|_p}{\|A\|_p+\|B\|_p}
 \asymp_m \sqrt{\frac{\log(1/(p-1))}{p-1}}\ .\quad}
\tag{1}
$$

The supremum excludes zero denominators. The best constant for the quotient of $p$th powers with denominator $\|A\|_p^p+\|B\|_p^p$ has the same order, since raising the right side to power $p-1$ gives a quantity tending to one. For torus polynomials of degree at most $N\ge3$, (1) gives the upper bound $C_m\sqrt{\log N\,\log\log(3N)}$ for the analogous $L^1$ ratio, by taking $p-1=1/\log N$ for large $N$ and interpolating $\|A\|_\infty\le(2N+1)^2\|A\|_1$ and similarly for $B$. We do **not** claim a matching degree lower bound.

This is a companion to the [square-root counterexample](PROOF.md). It concerns the growth problem of [Kazaniecki, Stolyarov and Wojciechowski, *Anisotropic Ornstein noninequalities*, (14) and Conjecture 19, pp. 364–365](https://msp.org/apde/2017/10-2/apde-v10-n2-p04-p.pdf#page=16) ([preprint, Conjecture 4](https://arxiv.org/pdf/1505.05416#page=13)). The point here is not just sublinear growth: a logarithm appears in addition to the inverse square root. The symbol directions, normalized by the first coefficient, are $(1,c,\sqrt c)$ for $0\le c<\infty$, together with the vertical limiting direction. The square root is singular at the endpoint. The lower bound exploits repeated visits to small positive slopes. For the upper bound, summing norm bounds cone by cone would lose another square root of the logarithm. We sum squared angular costs, and transport the radial costs for all slopes to **one** heat extension.

We can work throughout with real functions; real and imaginary parts suffice for the upper estimate on complex tests. All implicit constants may depend on $m$.

## 2. Lower bound: a reflected slope chain

Let $\epsilon=p-1$, choose $M\to\infty$ an integer comparable to $1/(\epsilon\log(1/\epsilon))$, and let $n=\lfloor\kappa M\log M\rfloor$ with small fixed $\kappa>0$. We construct a finite martingale $(X,Y,V)$ starting at zero. Its conditionally mean-zero increments are each along a predictable direction of the form

$$
 (1,c,\sqrt c),\quad c\ge0,\qquad\text{or}\quad (0,1,0).
\tag{2}
$$

First take a fair sign times $(1,0,0)$. Describe the process on the positive branch; negate it on the negative one. While active, $X>0$ and $Y/X=j/M$ with $0\le j<M$ an integer. Inactive states are frozen. Use $n$ rounds:

* At $j>0$, change $Y$ alone by $\pm X\lfloor\sqrt j\rfloor/M$ with a fair sign. The new index $j'$ is nonnegative. At $j=0$ change $Y$ alone by $X/M$ with probability $M/(M+1)$ and by $-X$ otherwise. Freeze immediately after the latter outcome; in the former case $j'=1$.
* Unless frozen, take the increment $\pm X(1,j'/M,\sqrt{j'/M})$ with a fresh fair sign. Freeze after a minus (death), or after a plus if $j'\ge M$.

At each round the expected active $X$-mass before it is the survival probability of the index chain with the radial steps suppressed (doubling cancels the probability $1/2$). It is bounded below by $1/2$ if $\kappa$ is small. Indeed first consider the chain always sent from zero to one and absorbed on reaching $[M,\infty)$. The expected number $L_n$ of visits to zero before steps up to $n$ equals the expected final index by drift. With $0\log 0=0$, the conditional expected increment of $j\log j$ is bounded above by an absolute constant: use the second derivative $1/j$ and jump size at most $\sqrt j$ for $j\ge4$, and check the bounded smaller states. As $j\log j\ge \frac12 j\log M-\sqrt M\log M$ for nonnegative integers,

$$
 L_n\lesssim n/\log M+\sqrt M.
\tag{3}
$$

Absorption costs probability at most $L_n/M$ by the final mean, and restoring the rare negative jumps at zero costs at most $L_n/(M+1)$ by coupling. This proves the claim. Also the total expected active mass at zero summed over rounds is at most $L_n=o(n)$.

In a round starting at $j>0$, death leaves $V-X\sqrt{j'/M}$ in the last coordinate. The two possible subtracted values differ by at least $cX/\sqrt M$, since $\sqrt{j+\lfloor\sqrt j\rfloor}-\sqrt{j-\lfloor\sqrt j\rfloor}\gtrsim1$. Thus the conditional expected absolute value contributed on death is at least $c'X/\sqrt M$. These events are disjoint, giving $\mathbb E|V_{\rm final}|\gtrsim n/\sqrt M$. On the other hand $|Y|\le2|X|$, $|X|\le2^n$ and $\mathbb E|X|=1$, so $\mathbb E(|X|^p+|Y|^p)\lesssim 2^{n\epsilon}\lesssim1$. This gives the desired order.

To transfer to periodic tests, assign a separate independent circle variable to each internal node, ancestors first. Each terminal vector is a finite sum $h_j(\theta_{<j})r_j(\theta_j)v_j$, where $h_j$ is a bounded function implementing the branch and size, $r_j$ a bounded mean-zero scalar, and $v_j$ an allowed direction. The vertical direction is the symbol at $(0,1)$, and each other direction is a limit of scalar multiples of symbols at nonzero integer vectors $k_j$, by density of rational slopes. Approximate the factors in $L^p$ by real trigonometric polynomials, with $r_j$ still of mean zero; the products converge in $L^p$ by independence. Replace $\theta_j$ by $R^j k_j\cdot(x,y)$ modulo one, for integers $R\to\infty$. The joint laws tend weakly to product Haar by the largest-index term in each nonconstant Fourier character, so the moments of the polynomial model converge. For each node term and each nonzero harmonic $l$ of $r_j$, divide its scalar polynomial term by $(2\pi l R^j)^m$ and include the scalar multiplier of the symbol at $k_j$ in defining $f$. All its frequencies are $lR^j k_j+O(R^{j-1})$. Thus applying the three derivatives recovers the model sum up to uniform $o(1)$; the sign is positive since $4\mid m$. This is a finite approximation for each $p$ and needs no degree control. Large smooth cutoffs $\eta((x,y)/R)$ transfer any periodic example to $\mathbb R^2$ by the product rule and periodic averaging.

## 3. Upper bound: setup and harmonic estimates

Work on the torus. Normalize $\|U_0\|_p=1$, $U_0=(A,B)$, and take a smooth real dual test $g$ with $\|g\|_{p'}\le1$. Assume $0<\epsilon=p-1<1/10$ and let $\delta$ be dyadic with $\epsilon/2<\delta\le\epsilon$. Denote the dyadic numbers in $[\delta,1]$ by $\mathcal D$. Choose a smooth dyadic partition $\sum_{r\in2^\mathbb Z}\chi(v/r)=1$ on $v>0$ with $\chi$ supported in $(1/2,2)$. Put $m_0(v)=\sqrt v\,\chi(v)$ for $v>0$ and extend by zero. Write $T_r$ for the multiplier

$$
 m_0((\eta/\xi)^m/r)
$$

in frequency variables $(\xi,\eta)$, zero on the axes. Then the part of $W$ with $r\le1$ is $\sum_{r\le1}\sqrt r\,T_r A$; the remainder is analogous with $x,y$ exchanged and cutoff $\chi(1/v)$, using $r<1$. The tails $r<\delta$ cost $O(\epsilon^{-1/2})$ in $L^p$: each $\|T_r\|_{p\to p}\lesssim 1/\epsilon$ by the smooth homogeneous multiplier weak $(1,1)$ and $L^2$ bounds in the plane and interpolation, uniformly by linear changes of variables. Transfer to mean-zero polynomials on the torus by de Leeuw restriction (or multiply by a large-scale Schwartz cutoff of compact Fourier support, use continuity and smoothness near the finitely many nonzero frequencies, and pass to the limit by periodic averaging). We therefore fix $r\in\mathcal D$ until summing the estimates.

Use the Poisson extension $P_t=P_t^r$ with frequency symbol $e^{-t|(\xi,r^{-1/m}\eta)|}$, in the convention that torus frequencies include $2\pi$. Write $\nabla=(\partial_t,\partial_x,r^{-1/m}\partial_y)$, $\mathcal L=\nabla\cdot\nabla$, and use

$$
 U=P_tU_0=(X,Y),\quad G=P_t g,\quad M=P_t(1+|U_0|+|g|^{1/\epsilon}).
$$

In particular $|G|+|t\nabla G|\lesssim M^\epsilon$ by Jensen and the Poisson kernel derivative bound, and $\|M_0\|_p\le3$. For another parameter $c\in\mathcal D$ put

$$
 U^c=(X,Y/c),\quad N=|U^c|,\quad
 L=P_{t/2}|U^c(\cdot,t/2)|,\quad D=L-N\ge0 .
\tag{4}
$$

These last three quantities depend on $c,r$. Write $\int_* H=\int_0^\infty\int_{\mathbb T^2}H\,dx\,dy\,dt/t$, and use $dV=dx\,dy\,dt$. We record

$$
\begin{aligned}
 &\int_* M^{p-2}(|t\nabla M|^2+|t\nabla U|^2)
  +\int_* M^{2-p}|t\nabla G|^2\lesssim1/\epsilon,\\
 &\int t M^\epsilon\,d(\mathcal L N)+\int_* M^\epsilon D\lesssim 1/c .
\end{aligned}
\tag{5}
$$

For verification, integration of $t\mathcal L H$ gives the mean of $H$ at height zero minus its mean at infinity. Equivalently test with $t(\chi_0(t/R)-\chi_0(t/s))$ for a fixed smooth nonincreasing cutoff equal to one near zero, sending $s\downarrow0,R\to\infty$; the two boundary kernels have bounded $L^1$ norms and integrals $1,-1$. All boundary functions here converge uniformly to the relevant limits. Apply this to $M^p$ and $|U|^p$ (regularize the latter by adding a constant component tending to zero), whose Laplacians dominate $p\epsilon M^{p-2}$ times their respective squared gradients. We also obtain

$$
 \int_* |X|^{p-2}|t\nabla X|^2\lesssim 1/\epsilon
\tag{6}
$$

and similarly for $Y$, interpreting the integrand as zero on the zero set. For the $G$ term apply the identity to $M^{2-p}G^2$: using $|G|\le M^\epsilon$ and Young's inequality, its Laplacian is at least $M^{2-p}|\nabla G|^2-C M^{p-2}|\nabla M|^2$. The measure $\mathcal L N$ is nonnegative by convexity. Apply the identity to $M^\epsilon N$; the two cross and weight terms in the Laplacian have magnitudes bounded by

$$
 C\epsilon c^{-1}M^{p-2}(|\nabla U|^2+|\nabla M|^2),
$$

using $N\le M/c$. This gives the measure bound by the first line of (5). For nonnegative terms these arguments use the cutoff limit by monotone convergence, or Fatou for a lower bound.

For the last bound in (5), the Green formula in the half-cylinder above height $t/2$ gives $D$ as the convolution of $\mathcal L N$ at heights $s\ge t/2$ with the spatial kernels

$$
 \frac12\int_{|t-s|}^{s}P_v\,dv .
$$

Indeed this is the Dirichlet Green kernel, as seen frequency by frequency from the one-dimensional exponential Green function, including the zero mode. One can first use $N_\kappa=(|U^c|^2+\kappa^2)^{1/2}$, a smooth function with bounded limit at infinity, for which the preceding bounds hold uniformly for $0<\kappa\le1$, and then take limits. For $s\ge t/2$, $0<v\le s$, we have

$$
 P_v(M_t^\epsilon)(x)\lesssim (s/t)^{3\epsilon}M_s(x)^\epsilon .
$$

In Euclidean coordinates scaled to the ordinary Poisson kernel, compare the kernel at height $t$ translated by $z$ with that at height $s$; their ratio is at most $C((s+|z|)/t)^3$. Integrate its $\epsilon$ power against the Poisson density at $v$ and periodize. The interval of $v$ has length at most $t$. Thus integrating $dt/t$ over $t\le2s$ costs at most $C s$. This proves (5).

Two further standard kernel consequences will be useful. For a smooth degree-zero multiplier $b$ in the scaled frequencies, each component of the kernel of $t\nabla P_t b(D)$ acting on data already extended to $t/2$ (thus using the remaining exponential $e^{-t|(\xi,r^{-1/m}\eta)|/2}$) is bounded by $C_b P_{t/2}$. Indeed after normalization the low dyadic annuli of radius $l\le1$ contribute $O(l^3(1+l|z|)^{-5})$ by integration by parts; high annuli decay rapidly. The sum is $O((1+|z|)^{-3})$. Here $C_b$ is controlled by finitely many derivatives on a fixed annulus. Also for any unit vector $\ell\perp U^c$ frozen at the parent point,

$$
 P_{t/2}|\ell\cdot U^c(\cdot,t/2)|\le \sqrt{2LD}.
\tag{7}
$$

Indeed $|\ell\cdot v|^2\le2|v|(|v|-e\cdot v)$ for a unit $e\perp\ell$ pointing along the parent, and Cauchy–Schwarz applies. At a zero parent the bound holds trivially. All kernel majorizations pass to the torus by periodization.


## 4. Angular error and a localized dual energy

Classify the slope $|Y/X|$ by $c\in\mathcal D$, within a factor two, clamping the small and large ends to $\delta,1$ (put an infinite slope at $X=0$, with arbitrary choice at $U=0$). Let $S_c$ be the resulting measurable sets in the upper cylinder. Choose nonnegative smooth homogeneous degree-one cutoffs $K_c(U)$, smooth off $0$, satisfying:

* $K_c=N$ on $S_c$, $0\le K_c\le N$, and on their support $N\lesssim |U|$.
* For $\delta<c<1$ the support off zero is contained in $c/4\le |Y/X|\le4c$. For $c=\delta$ keep only the upper restriction, and for $c=1$ only the lower.
* As functions of $U^c$, their smooth norms on the unit circle are uniformly bounded, and $|\partial_{U^c}K_c|^2\lesssim K_c/N$.

Use $N$ times the square of a smooth angular cutoff in the scaled coordinates. Let $\Omega_c$ denote the corresponding larger slope ranges from the second condition. The measures $|\mathcal L K_c|\lesssim \mathcal L N$ since $C N\pm K_c$ are convex: their Hessians off zero are nonnegative for a sufficiently large fixed $C$ by homogeneity and the angular bound; lines through zero follow from nonnegativity. Composition with a harmonic vector is subharmonic. The same argument applies to

$$
 \Phi_r(U)=X m_0(Y/(r X)),
$$

extended by zero at $X=0$, using $c=r$.

Consider $Z=P_t T_r A-\Phi_r(U)$. At a point in $S_c$ set $H=\max(c/r,r/c)$. We have

$$
 \sqrt r\,|t\nabla Z|
 \lesssim H^{-1/2}\sqrt{c}\left(\sqrt{N D}+D\right).
\tag{8}
$$

To see this, freeze $\lambda=m_0(Y/(rX))$ at the parent, zero at $X=0$. The linear part $t\nabla P_t(T_r-\lambda I)A$ is a multiplier on $\ell\cdot U^c(\cdot,t/2)$ as in the kernel estimate before (7), with angular smooth norms $O(\min(1,c/r))$. Indeed in scaled frequencies $(u,v)=(\xi,r^{-1/m}\eta)$ put $z=(v/u)^m$ and $d=Y/(cX)$. Divide $m_0(z)-\lambda$ by $(rz/c-d)/\sqrt{1+d^2}$. For $c/r$ bounded above, $d$ is bounded except possibly at the top endpoint $c=1$; the divided difference of $m_0$ at $z$ and $cd/r$ gives the factor $c/r$, smooth at the frequency axes by using $1/z$ near infinity. If $c/r$ is large then $|d|\gtrsim1$ and $\lambda=0$; on the support of $m_0$ the divisor is bounded away from zero. The same division is immediate for unbounded $d$ or $X=0$, taking the limiting perpendicular direction. At $U=0$ use the trivial kernel bound on $X$ if $c\ge r$ and on $Y/c$ with gain $c/r$ otherwise. For the nonlinear term the derivative of $\Phi_r-\lambda X$ annihilates the parent direction by homogeneity, and has scaled norm $O(\min(1,c/r))$ since it vanishes unless $c\asymp r$. Thus (7) proves (8), as a.e. derivative estimates suffice. The multiplier identities also hold on the axes by continuity of the symbol relations.

Define

$$
 I_{r,c}=\int_* K_c M^{-\epsilon}|t\nabla G|^2,\qquad
 R_{r,c}=\int_{*,\,\Omega_c,\ D\le N,\ N>0}
 N^{p-2}|t\nabla U^c|^2 .
$$

We claim that

$$
 I_{r,c}\lesssim 1/c+ R_{r,c}.
\tag{9}
$$

Use the integrated Laplacian identity on $K_c M^{-\epsilon}G^2$. Boundary means are bounded by $C\int M_0^p$. The term $2K_c M^{-\epsilon}|\nabla G|^2$ supplies $2I_{r,c}$. Terms differentiating $K_c$ twice cost $C/c$ by its measure bound and (5). Terms differentiating $M^{-\epsilon}$ at least once cost $C/c$ by (5), using $|G|\le M^\epsilon$, $K_c\lesssim M$, $|\nabla K_c|\lesssim |\nabla U|/c$ and the factor $\epsilon$ from the weight. It remains to estimate $C\int_* |t\nabla K_c||t\nabla G|$. On $D>N$ we have $|t\nabla K_c|\lesssim L\le 2D$ by the kernel bound, so (5) suffices. On $D\le N$ apply Cauchy–Schwarz with the weight $(K_c+\epsilon M)M^{-\epsilon}$. The factor involving $G$ is at most $(I_{r,c}+C)^{1/2}$ by (5), and the other squared factor is at most $C R_{r,c}$, since

$$
 \frac{M^\epsilon |t\nabla K_c|^2}{K_c+\epsilon M}
 \lesssim N^{p-2}|t\nabla U^c|^2 .
$$

Indeed $M^\epsilon K_c/(K_c+\epsilon M)\lesssim N^\epsilon$ by $K_c\le N$ and boundedness of $\epsilon^{-\epsilon}$. Use Young's inequality to prove (9). The products with Lipschitz functions here obey the distributional product rule, as all other factors are smooth inside the cylinder. Estimates can first be taken with the nonnegative cutoff from Section 3 and the mixed term absorbed before passing to the limit. Gradients vanish almost everywhere on the zero set of a locally Lipschitz function.

The remaining key estimate is, for each fixed dyadic $h>0$ with $H=\max(h,h^{-1})$,

$$
 \sum_{c,r\in\mathcal D:\ c/r=h} R_{r,c}
 \lesssim \frac{H^{1/2}+1+\log H}{\epsilon}.
\tag{10}
$$

Before proving it we show that it finishes the upper bound. The integrated identity on $ZG$ gives the pairing of the boundary data, since $U$ and $P_t T_r A$ tend to zero at infinity. The boundary correction $\int\Phi_r(U_0)g$ costs $O(1)$ and the term containing $\mathcal L Z$ costs $O(1/r)$ by (5). By (8) the other term, multiplied by $\sqrt r$, is bounded up to a constant by

$$
 \sum_{c\in\mathcal D} H^{-1/2}
 \left(\sqrt{I_{r,c}}\left(\int_* c\,M^\epsilon D\right)^{1/2}
       +\sqrt c\int_* M^\epsilon D\right)
 \lesssim
 \sum_{c\in\mathcal D} H^{-1/2}\left(\sqrt{I_{r,c}}+c^{-1/2}\right),
\tag{11}
$$

using $K_c=N$ on $S_c$ and $|t\nabla G|\lesssim M^\epsilon$. The terms involving $c^{-1/2}$ sum over $r,c$ to $O(\delta^{-1/2})$, and similarly the boundary and measure terms after weighting by $\sqrt r$. For each $h$ there are $O(\log(1/\epsilon))$ pairs and $\sum 1/c\lesssim1/\epsilon$. By (9), (10) and Cauchy–Schwarz, their contribution from the square roots is

$$
 \lesssim H^{-1/2}\sqrt{\log(1/\epsilon)}
 \left(\frac{H^{1/2}+1+\log H}{\epsilon}\right)^{1/2}.
$$

This sums over all dyadic $h$, proving the torus upper bound by duality. Common ordinary order lets one place any Euclidean test inside a period cell by rescaling, with the ratio unchanged.

## 5. Reduction of (10) to an angularly selected radial band

We always have $R_{r,c}\lesssim1/\epsilon$. For $c=1$ this follows from (6) for the two components. Otherwise $N\asymp |X|$ on $\Omega_c$ off zero, and

$$
 |t\nabla(Y/c)-d\,t\nabla X|\lesssim\sqrt{LD},
 \qquad d=Y/(cX),
$$

by (7), since $|d|\le4$. On the good set $D\le N$ this error costs $O(\int_* M^\epsilon D)\lesssim1/c$ by $N\lesssim M$ on $\Omega_c$ and (5). The $X$ term costs $O(1/\epsilon)$ by (6). Thus it is enough to sum

$$
 \int_{*,\,\Omega_c,\ D\le N,\ N>0}
 N^{p-2}|t\nabla X|^2
\tag{12}
$$

for interior $c$; the two endpoints have already been handled.

For interior $c$ choose a fixed smooth cutoff $\psi$ on $(0,\infty)$ equal to one on $[1/8,8]$ and supported in $[1/16,16]$. Let $\Pi_c$ be the multiplier $\psi((\eta/\xi)^m/c)$. On $\Omega_c$, $1/4\le|d|\le4$. The off-cone part $t\nabla (I-\Pi_c)X$ is at most $C H^b\sqrt{LD}$ for a fixed finite $b$. Indeed the multiplier

$$
 \frac{1-\psi(z/h)}{z/h-d},\qquad z=(v/u)^m ,
$$

is smooth across the positive potential pole (zero near it) and the axes. Its fixed finite angular derivatives cost at most powers of $H$, by the chain rule, using $1/z$ at infinity. Apply the kernel estimate to $Y/c-dX$ and then (7). Thus the off-cone cost in (12) is at most $C H^{2b}/c$. For the pairs with $c\le\epsilon H^{2b}$ use instead the preceding crude $C/\epsilon$ for the **whole** expression: there are $O(1+\log H)$ such pairs at fixed $h$. For the others the off-cone costs sum to $O(1/\epsilon)$ geometrically. We therefore only need the sum of (12) with $t\nabla\Pi_c X$ replacing $t\nabla X$ on a suitable good subset. Below, any additional discarded subsets will be estimated for **the original** $t\nabla X$ using $|t\nabla X|\lesssim L\le2N$ on the domain of (12).


## 6. A common fine heat state and two angular defects

Continue with $h=c/r$, $H=\max(h,1/h)$ fixed. Decompose each component of $t\nabla\Pi_c X$ with a smooth dyadic partition at radii

$$
 |t(\xi,r^{-1/m}\eta)|\asymp \lambda,\qquad \lambda\in2^\mathbb Z .
$$

For this band write

$$
 l_x=\frac{t}{\lambda}\max(1,h^{1/m}),\qquad
 l_y=l_x c^{-1/m}
     =\frac{t r^{-1/m}}{\lambda}\max(1,h^{-1/m}).
$$

On the support of the symbol both $|l_x\xi|$ and $|l_y\eta|$ are bounded above and bounded away from zero by absolute constants depending only on the fixed cutoffs and $m$. Let $\mathsf H_{a,b}$ denote the product heat convolution with multiplier $\exp(-a^2\xi^2-b^2\eta^2)$. Define

$$
 V=\mathsf H_{l_x,l_y} U_0^c,\qquad
 V_f=\mathsf H_{\delta^{1/m}l_y/2,\ l_y/2} U_0^c,\qquad
 U_0^c=(A,B/c).
$$

Here the subscript $f$ means the **fine** state. We have $V=J*V_f$ with a positive product heat kernel $J$ by subtraction of the squared widths. Most importantly, when parameterized by $l=l_y$, all $V_f$ are obtained from the same functions

$$
 a_l=\mathsf H_{\delta^{1/m}l/2,l/2} A,\qquad
 b_l=\mathsf H_{\delta^{1/m}l/2,l/2} B
$$

as $(a_l,b_l/c)$.

For each $\lambda$, its contribution to $t\nabla\Pi_c X$ is a convolution

$$
 K_\lambda * (l_y\partial_y V_1)
 = K_\lambda * J * (l_y\partial_y a_{l_y})
\tag{13}
$$

with

$$
 |K_\lambda|\le C b(\lambda)\rho_l,\qquad
 b(\lambda)=
 \begin{cases}
 \lambda,&\lambda\le1,\\
 C\lambda^{C} e^{-c_0\lambda},&\lambda>1,
 \end{cases}
\tag{14}
$$

where $c_0>0$ is fixed, and $\rho_l$ is a probability kernel obtained by dilation to widths $(l_x,l_y)$ of a constant times $(1+|z|)^{-12}$, then periodization. Indeed in frequency coordinates $(l_x\xi,l_y\eta)$ the multiplier in (13) is obtained by dividing the original band symbol by $\mathrm i l_y\eta\,e^{-(l_x\xi)^2-(l_y\eta)^2}$. The cutoff $\Pi_c$ becomes a fixed ratio cutoff, and the scaled annulus argument divided by $\lambda$ has uniformly bounded smooth derivatives on this support since its Euclidean norm there is bounded away from zero. The same holds for the gradient symbol divided by $\lambda$. Integration by parts gives (14), independently of $h$.

We compare the fine and Poisson states by two nonnegative defects, writing $u=t/(2\max(1,\lambda))$,

$$
 D_\lambda=P_{t-u}|U^c(\cdot,u)|-N,\qquad
 B_\lambda=\rho_l*(J*|V_f|-|V|).
$$

Their bounds are

$$
 \int_* D_\lambda^p\lesssim \frac{1+\log^+\lambda}{c},\qquad
 \int_* B_\lambda^p\lesssim \frac{1+\log(c/\delta)}{c}.
\tag{15}
$$

For the first, the space integral is at most $\|U^c(\cdot,u)\|_p^p-\|U^c(\cdot,t)\|_p^p$, by Jensen and $(a-b)^p\le a^p-b^p$ for $a\ge b\ge0$. Integrate in $dt/t$ using monotonicity and $\|U_0^c\|_p^p\le c^{-p}\lesssim c^{-1}$, since $\epsilon^{-\epsilon}$ is bounded. For the second, the identical estimate is the difference $\|V_f(t)\|_p^p-\|V(t)\|_p^p$. It is bounded above by replacing $V(t)$ by $V_f(2(c/\delta)^{1/m}t)$, whose two widths are at least those of $V(t)$. This gives the second logarithm.

Set $w_\lambda=\min(\lambda,1/\lambda)^{1/4}$, $\tau=(\delta/c)^{1/8}$. Discard from (12) the part where

$$
 \sum_\lambda w_\lambda(D_\lambda+B_\lambda)>\tau^2 N .
\tag{16}
$$

By $|t\nabla X|\lesssim 2N$ there, Minkowski and (15), its cost in (12) is bounded by

$$
 \frac{C\tau^{-2p}}c(1+\log(c/\delta)).
$$

This sums to $O(1/\epsilon)$ over $c$ since $p/4<1$. On the retained part we will use $D_\lambda+B_\lambda\le w_\lambda^{-1}\tau^2 N$ for every $\lambda$.

## 7. Transfer of slope labels

Let $e=U^c/N$ be frozen at a retained parent. Let $\mathcal B$ be the set in the fine state where $|b_l/a_l|$ is outside $[c/8,8c]$, with arbitrary convention when both vanish. Put $\mathcal Q=\rho_l*J$. We claim

$$
 \begin{aligned}
 \mathcal Q*|V_f|&\le C \mathfrak C_\lambda N,\\
 \mathcal Q*(|V_f|\,\mathbf1_{\mathcal B})&\le C\tau \mathfrak C_\lambda N,\qquad
 \mathfrak C_\lambda=H^{2/m}(\lambda^2+\lambda^{-1})w_\lambda^{-1}.
 \end{aligned}
\tag{17}
$$

First we verify the following kernel comparison between the coarse heat and Poisson states. For a constant unit row $b$,

$$
 (\rho_l*|b V|)(x)
 \le C H^{2/m}(\lambda^2+\lambda^{-1})
 \left(P_{t-u}*|b U^c(\cdot,u)|\right)(x).
\tag{18}
$$

Work in Euclidean physical coordinates scaled to $(t,t r^{-1/m})$, with dual frequency $\zeta=t(\xi,r^{-1/m}\eta)$. In these coordinates the heat widths are $1/\lambda$ and $T/\lambda$, with $T=H^{1/m}\ge1$, possibly interchanged. The multiplier recovering $V$ from $U^c(\cdot,u)$ is

$$
 \exp\left(-\frac{\zeta_1^2+T^2\zeta_2^2}{\lambda^2}
               +\frac{u}{t}|\zeta|\right)
$$

after that interchange. With $T=1$ the absolute kernel is bounded by $C\lambda^2(1+\lambda|x|)^{-3}$, since $\lambda u/t\le1/2$ and the rescaled symbol, after subtracting a smooth cutoff equal to one near zero, is of first order on low annuli as in Section 3. For $T>1$ convolve this majorant in the second coordinate with a Gaussian of width comparable to $\sqrt{T^2-1}/\lambda$. The resulting kernel is bounded by $C\lambda^2/T$ everywhere and by

$$
 C\lambda^2(1+\lambda|x|)^{-3}
 +\frac{C\lambda^2}{T}\,(1+\lambda |x|/T)^{-5}
$$

away from zero. For $T\ge2$ split displacements at $|x|/2$ and use the Gaussian tail in sup norm on the large part, integrating the first kernel along a line; for $1\le T<2$ the same conclusion follows from its bounded scaled Gaussian moments. These bounds imply the majorant $C T^2(\lambda^2+\lambda^{-1})(1+|x|)^{-3}$ by distinguishing $|x|\le1$ and $|x|>1$. Convolution of the **original** kernel majorant with $\rho_l$ preserves this last bound: on shifts at most $|x|/2$ use it directly, and on larger shifts use the sup bound $C\lambda^2 T^{-1}(1+\lambda|x|/T)^{-5}$ for $\rho_l$ and the bounded mass of the original majorant. Thus (18) follows from $1/2\le(t-u)/t<1$ and periodization.

By (18) and the definition of $D_\lambda$,

$$
 \rho_l*|V|\lesssim H^{2/m}(\lambda^2+\lambda^{-1})(N+D_\lambda).
$$

Together with $B_\lambda$ this gives the first line of (17). For the second, take a unit $\ell\perp e$. The right side in (18) for $b=\ell$ is bounded, up to its stated prefactor, by $\sqrt{2(N+D_\lambda)D_\lambda}$ as in (7). On $\mathcal B$ the fine direction is separated from both $e$ and $-e$, since in scaled coordinates the absolute parent slope lies in $[1/4,4]$ and the fine slope is outside $[1/8,8]$. Hence

$$
 J*(|V_f|\mathbf1_{\mathcal B})
 \lesssim J*|V_f|-|e\cdot V|
 \le J*|V_f|-|V|+|\ell\cdot V|.
$$

Convolve with $\rho_l$ and use (16) and (18). This proves the claimed gain of $\tau$.

## 8. Summation of radial energies

For clarity define the scalar fine heat energy density

$$
 E_l=|a_l|^{p-2}|l\partial_y a_l|^2
$$

with the same zero-set convention as in (6). From the heat equation and integration by parts on the torus,

$$
 \int_0^\infty\!\int E_l\,\frac{dl}{l}
 \lesssim \frac{\|A\|_p^p}{p-1}\lesssim\frac1\epsilon .
\tag{19}
$$

Indeed $l\partial_l a_l=(l^2/2)(\delta^{2/m}\partial_{xx}+\partial_{yy})a_l$, so differentiation of $\int |a_l|^p$ controls the indicated derivative by $p(p-1)/2$, with regularization at zero if needed.

Use (13)–(14), splitting the fine integral on $\mathcal B$ and its complement. For either piece $S$,

$$
 \left(\mathcal Q*(|l\partial_y a_l|\mathbf1_S)\right)^2
 \le \big(\mathcal Q*(|V_f|\mathbf1_S)\big)^{2-p}
      \big(\mathcal Q*(E_l\mathbf1_S)\big).
$$

This follows by Cauchy–Schwarz with weight $|a_l|^{2-p}$ and concavity of that power. By (17), the contribution of the single band to (12) on the retained set, using the square of this band alone, is therefore bounded by

$$
 C b(\lambda)^2 \mathfrak C_\lambda^{\,2-p}
 \int_*\left[\mathcal Q*(E_l\mathbf1_{\mathcal B^c})
              +\tau^{2-p}\mathcal Q* E_l\right].
\tag{20}
$$

Now remove the probability convolutions by integrating in space and set $l=l_y$, a constant multiple of $t$ for each fixed $r,c,\lambda$. At fixed $l$ the functions $a_l,b_l,E_l$ are independent of $c,r$. Thus the indicators $\mathbf1_{\mathcal B^c}$ for varying $c$ have bounded overlap, because $|b_l/a_l|\in[c/8,8c]$; at common zeros the energy can be taken zero. Also $\sum_{c\in\mathcal D}\tau^{2-p}\lesssim1$. By (19), summing (20) over all pairs with fixed $h$ costs at most

$$
 C b(\lambda)^2 \mathfrak C_\lambda^{\,2-p}/\epsilon .
$$

Take square roots, use the $L^2$ triangle inequality over $\lambda$ (on the disjoint union of the retained weighted integration spaces), and square again. Since

$$
 \sum_{\lambda\in2^\mathbb Z} b(\lambda)
 \big[(\lambda^2+\lambda^{-1})w_\lambda^{-1}\big]^{(2-p)/2}
 \lesssim 1
$$

by (14), the result is $C H^{2/m}/\epsilon\le C H^{1/2}/\epsilon$. Combining this with the discarded costs in Sections 5 and 6 proves (10), and hence (1).
