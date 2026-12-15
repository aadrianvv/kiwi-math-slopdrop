# Non-isolated singularities in Smith's Liénard class: a degree dichotomy

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r538.md). This is not peer review or formal verification.

[Filipuk–Kecker, §§5 and 7](https://link.springer.com/article/10.1007/s00025-021-01577-1) conjecture the presence of non-isolated singularities also in non-autonomous Liénard equations. We treat their specific (23), including arbitrary analytic forcing. R. A. Smith (Proc. London Math. Soc., 1953, 498–512), as described in §5 there, already gave such a phenomenon for the autonomous $y''+4y^3y'+y=0$, and his finite-length analysis supplies the basic regularization. Neither the occurrence of infinite blow-up cascades nor the classification of general time-dependent Liénard systems is asserted here.

## 1. Result

On a simply connected plane domain $\Omega$ let
$$
 y''+f(y)y'+g(y)=P(z),\qquad \deg f=n\ge1,\quad \deg g<n ,
 \tag{1}
$$
with $f,g$ polynomials, allowing $g=0$, and $P$ analytic.

* If $g$ is constant then every endpoint in $\Omega$ of continuation, even along an infinite-length path, is regular or an algebraic pole (including an ordinary pole).
* If $1\le m=\deg g<n$, then at each initial time an **open nonempty set of germs** has the following property. For each such germ, every $T\in\Omega$ is the endpoint of some infinite-length path of continuation along which the cluster set of $y$ is the whole sphere. On that path, arbitrarily far out, straight segments shrinking toward $T$ lead to pairwise distinct movable algebraic branch points different from $T$. The germ also has an unbounded set of regular values obtainable by continuation to $T$.

As in [the polynomial-acceleration note](../r539-filipuk-halburd-infinite-paths/PROOF.md), paths may cross themselves and we follow germs, not a single branch on a plane domain. This addresses the existence phenomenon for (1), not a universal assertion for all solutions. The distinction from the polynomial-acceleration result is the nonconstant coefficient of $y'$ here. The common path arguments are given in §§3 and 5 of that note; the return maps and the resonant brackets for (1) are derived below.

Let $F'=f$, $F(0)=0$, $B'=P$, $N=n+1$, and $\ell$ the leading coefficient of $F$. Put
$$
 v=y'+F(y)-B(z),\qquad y'=v+B(z)-F(y),\qquad v'=-g(y).
 \tag{2}
$$
If $g$ is constant, $v$ is affine along each continuation. A finite cluster value of $y$ at an endpoint implies continuation there: from a subsequence with bounded data the local existence disks have uniformly positive radius and contain the remaining tail. Otherwise $y\to\infty$. In $h=1/y$ the inverse equation
$$
 dz/dh=h^{n-1}/(h^N F(1/h)-h^N(v(z)+B(z)))
$$
is regular at $h=0$. A uniform existence disk as before gives one analytic solution in $h$ for the entire tail; its leading time difference is $h^n/(n\ell)$. This proves the first assertion.

## 2. Paths and returns

Henceforth $m\ge1$, so $n\ge2$. Set $a=n+N-m>n$. At time $z$ start on $y=0$, $v=s^{-N}$, with $s$ small and nonzero. In one transport use $t=z+s^n X$, $U=s y$, $W=s^N v$, keeping the initial $s$ fixed. Then
$$
 dX=\frac{dU}{W+s^N B(t)-s^N F(U/s)},\qquad
 dW=-s^a s^m g(U/s)\,dX.
 \tag{3}
$$
Initially $X=U=0$, $W=1$. Take based loops in the $U$-plane avoiding the roots of $R(U)=1-\ell U^N$. At $s=0$ we have $W=1$, $dX=dU/R$. Thus each fixed piecewise regular analytic loop lifts analytically for small $s$ by the regular ODE theorem, uniformly over compact time sets. As $dX/dU\ne0$, this gives continuation, with time length comparable to $|s|^n$ for a fixed nonconstant loop. Its return map has form
$$
 z'=z+s^n p(z,s),\qquad \log(s'/s)=s^a q(z,s),\qquad
 p(z,0)=u=\oint\frac{dU}R,\qquad
 q(z,0)=w=\frac{g_m}{N}\oint\frac{U^m dU}R ,
 \tag{4}
$$
where $p,q$ are analytic, $g_m$ is the leading coefficient of $g$, and the logarithm is near zero, since $s'=sW_{\rm end}^{-1/N}$. Inverses also represent continuations: use the regular path for the nearby preimage backwards. The lengths and excursions for fixed words are $O(|s|^n)$.

For a positive loop around just $\rho_i=\rho\exp(2\pi\mathrm i\,i/N)$, where $\ell\rho^N=1$ and $i=0,\ldots,N-1$, the residues give
$$
 u_i=-2\pi\mathrm i\,\rho_i/N,\qquad
 w_i=(g_m/N)\rho_i^m u_i .
$$
Thus the horizontal vectors $u_i$ span $\mathbb C$ over $\mathbb R$. For $1\le m\le n-2$ the pairs span $\mathbb C^2$ over $\mathbb R$, except when $2(m+1)=N$, in which case they span $\mathbb C\times \mathbb R w_0$. Indeed the Fourier frequencies are $1,m+1$ and their negatives, with only the indicated collision. For $m=n-1$ instead
$$
 w_i=\kappa\,\overline{u_i},\qquad \kappa\ne0 ,
 \tag{5}
$$
so a higher-order calculation is needed.

## 3. What control suffices

Write $\lambda=s^a/|s|^a$. We work in a fixed small closed sector $|\arg s-\theta_*|\le\delta$; differences of arguments here mean local differences. There will be a dense open set of admissible centers $Z$ in $\Omega$. At each such center we seek, locally uniformly in $z$ and $s$ in this sector, moves with
$$
 \frac{z'-z}{s^n}=O(1),\qquad
 \frac{\log(s'/s)}{|s|^a}=R_* b+O(1).
 \tag{6}
$$
Here $R_*$ is arbitrarily large but then fixed, $b$ is bounded with real part uniformly negative, and its imaginary part points inward with magnitude bounded below when $|\arg s-\theta_*|\ge\delta/3$. The two errors are bounded independently of $R_*$ for sufficiently small $|s|$ depending on $R_*$. The full move must have time excursions $O_{R_*}(|s|^n)$, finite length at least $c_{R_*}|s|^n$, and consist of regular continuations.

Indeed (4) for finitely many basic loops and inverses gives horizontal control exactly as in [§3 of the polynomial-acceleration note](../r539-filipuk-halburd-infinite-paths/PROOF.md). If $|z-Z|>A|s|^n$ for a sufficiently large fixed $A$, a basic step decreases the distance by $\ge c |s|^n$ at complex log cost $O(|s|^a)$. Transport along a fixed polygonal route, subdivided inside compact neighborhoods, costs $O(|s_{\rm start}|^{a-n})=o(1)$ in complex log in total, by summing until the first factor-two exit (which this estimate precludes). The last vertex is reached to within $A|s|^n$ in final-parameter units.

Starting in this bound at an admissible $Z$, apply (6) and restore the bound by a bounded number of horizontal steps **independent of** $R_*$, since endpoint displacement in (6) is bounded independently of it. Their total log cost is $O(|s|^a)$. Thus for large enough $R_*$ the full stage satisfies
$$
 -C|s|^a\le\log|s'/s|\le-c|s|^a,
 \qquad |\arg(s'/s)|\le C|s|^a ,
$$
with angle moving inward by at least $c|s|^a$ in the outer part of the sector. For sufficiently small $s$ the sector is therefore invariant at stage ends. As $|s_k|^{-a}$ grows linearly up to constant factors, $\sum |s_k|^a=\infty$, so the angle enters the inner half-sector and can be kept there at stage ends. The lengths sum to infinity as $n<a$. We can consequently wait for an arbitrarily small parameter in the inner half-sector while staying in any designated neighborhood of $Z$. The $o(1)$ angular loss on transfers between centers is harmless.

For $1\le m\le n-2$, take real combinations of the pairs in §2 with horizontal component zero. In the full-span case prescribe vertical component $R_*\bar\lambda(-1\pm\mathrm i)$ choosing the sign inward. In the line case prescribe $R_*w_0/|w_0|$, and choose the sector narrow with $e^{\mathrm i a\theta_*} w_0/|w_0|=-1$. Then $b=-e^{\mathrm i a(\arg s-\theta_*)}$ has the required signs. Round coefficients in a fixed real basis to integers and use the corresponding loops with signs. This incurs bounded errors in both components, independent of $R_*$. For fixed $R_*$ only finitely many words occur, with errors from (4) tending uniformly to zero as $s\to0$. This proves (6) at every center in this range.

## 4. The resonant case $m=n-1$

Now $a=n+2$. For the basic maps (4) we need two additional coefficients. Use $O_j$ for analytic functions divisible by $s^j$ (also using this order notation for Laurent expressions). Then
$$
 p=u+O_1,\quad q=w+O_1,\qquad
 p_z=-\frac nN u P(z)s^N+O_{N+1},\qquad
 q_z=-\frac1N w P(z)s^N+O_{N+1}.
 \tag{7}
$$
In (3) dependence on $z$ first enters through $s^N B(z)$. At this order one varies the constant $1$ of $R$ to $1+\epsilon$, ignoring all other positive-order terms; the feedback on $W$ gains $s^a$ and the variation in $t-z$ gains $s^n$. The two residue integrals in (4) thereby scale by $(1+\epsilon)^{-n/N}$ and $(1+\epsilon)^{-1/N}$ respectively. This proves (7). If $P$ is constant we **may instead** absorb it in $g$ and take $B=P=0$, which is understood below; $g_m$ does not change.

For two maps define
$$
 [A,B_1]=(A\circ B_1)^{-1}\circ(B_1\circ A).
$$
Choose basic maps $A,B_1$ with real-independent horizontal components, and put
$$
 H=[A,B_1],\qquad Z_0=n(w_A u_{B_1}-w_{B_1}u_A)\ne0
$$
by (5). We claim that the increments of $H$ in time and log parameter are $s^{n+a} h$ and $s^{2a} k$ with
$$
 h=Z_0+O_1,\quad k=O_1,\qquad
 h_z=O_n,\qquad k_z=\frac{Z_0}{nN}P'(z)s^{n-1}+O_n.
 \tag{8}
$$
For a basic $C$ put $K_C=[C,H]$. Its increments are $s^{n+2a} l_C$, $s^{3a} r_C$ with
$$
 \begin{aligned}
 l_C&=(n+a)w_C Z_0+O_1+O_{n-2},\\
 r_C&=\frac{Z_0}{nN}P'(z)u_C s^{n-3}+O_1+O_{n-2}.
 \end{aligned}\tag{9}
$$
In the autonomous case all terms displayed with $P'$ or $O_{n-2}$ can be dropped.

Here are details of the order calculations, including the borderline exponents. Put $D=s\partial_s$ and take Taylor expansions in $z,\log s$. First compare the two compositions before applying the inverse. For (8) their normalized differences are, writing $B_1$ as $J$,
$$
 \begin{aligned}
 &q_A(n+D)p_J-q_J(n+D)p_A+s^{-2}(p_A\partial_z p_J-p_J\partial_z p_A)+O_n,\\
 &q_A(a+D)q_J-q_J(a+D)q_A+s^{-2}(p_A\partial_z q_J-p_J\partial_z q_A)+O_n .
 \end{aligned}
$$
The terms with $z$-derivatives in the first line cancel to order $O_n$ by (7); in the second they give $Z_0 P(z)s^{n-1}/(nN)+O_n$. The other terms before the errors have $z$-derivatives $O_N$. Taylor terms beyond first order have orders at least $a$, $n+N$, $2n+N-a$ according as there are zero, one, or at least two $z$ derivatives. These suffice since $2n+N-a=2n-1\ge n$. This gives (8) for the differences.

For (9) the normalized differences up to $O_1$ are
$$
 \begin{aligned}
 &q_C(n+a+D)h-k(n+D)p_C+s^{-2}(p_C h_z-h\partial_z p_C),\\
 &q_C(2a+D)k-k(a+D)q_C+s^{-2}(p_C k_z-h\partial_z q_C).
 \end{aligned}
$$
For $H$ evaluated after $C$ the worst second-order term with two time derivatives is of order $2n+(n-1)-a=2n-3\ge1$ by (8); the other second and higher terms are likewise $O_1$ (two log derivatives cost $a$, one of each at least $n$). For $C$ after $H$ the increments entering Taylor are even smaller, with two time derivatives giving order at least $2(n+a)+N-2a=2n+N$. This gives (9) for the differences. Finally, applying the inverse composition to both outputs changes the normalized differences by $O_n$ in (8) and by $O_1$ in (9): in $(z,\log s)$ the inverse Jacobian minus identity has row orders $(O_{n+N},O_n)$ and $(O_{a+N},O_a)$ by (7), also for a fixed composition. Integrate this estimate along the short segment between outputs; in (9) the normalized second difference may be $O_{-1}$ but the first is bounded. This proves the claimed formulas including their derivative bounds, since all maps are analytic in $z,s$ before division and $z$ differentiation preserves the orders.

## 5. Making the tiny commutators effective

For $n\ge3$ or the autonomous case set $b_0=2a$. The leading pair for $K_C$, normalized by $s^{n+b_0},s^{a+b_0}$, is
$$
 (L_C,J_C)=\left((n+a)\kappa Z_0\overline{u_C},\
     \mathbf 1_{\{n=3\}}\frac{Z_0}{nN}P'(z)u_C\right).
 \tag{10}
$$
If $n=2$ and $P$ is nonconstant, take $b_0=2a-1$; by (9) the pair is instead $(0,Z_0 P'(z)u_C/(nN))$. In all cases the remaining normalized errors are $O_1$.

For bounded real $\tau$ perform the nearest integer to $\tau |s|^{-b_0}$ repetitions of $K_C$, using its inverse for negative integers. The actual net pair normalized by $s^n,s^a$ is
$$
 \tau \mu(L_C,J_C)+o(1),\qquad
 \mu=(s/|s|)^{b_0}.
 \tag{11}
$$
Indeed until a factor-two exit or exit from a compact neighborhood, summing (9) gives total log variation at repetition ends $O(|s|^a)$ and time displacement $O(|s|^n)$. Neither exit occurs for small $s$, and the relative parameter changes and variations of the leading coefficients tend uniformly to zero. Inverse maps have the negative leading pair. Thus one may sum with the initial leading terms to obtain (11). Within each repetition the fixed-word excursions remain $O(|s|^n)$. This also works for finitely many such blocks in succession, using the same starting normalization and counts, and together with any bounded number of basic words.

Take real combinations of the $u_C$ to represent an arbitrary complex number $U_*$. The corresponding pairs in (11) are real-linear in $U_*$. Compensate their time component by the opposite horizontal basic combination from (4), whose log component is $\kappa$ times the conjugate of its time component in these normalizations. Thus the remaining log component is
$$
 \begin{cases}
 \mu Z_0P'(z)U_*/(nN), & n=2,\ P\text{ nonconstant},\\[2mm]
 \left(\mathbf 1_{\{n=3\}}\mu Z_0 P'(z)/(nN)
       -\bar\mu(n+a)|\kappa|^2\overline{Z_0}\right)U_*, &\text{otherwise}.
 \end{cases}
 \tag{12}
$$
In the first case take centers with $P'\ne0$. In the second the multiplier is nonzero for all phases if $n\ne3$. For $n=3$ and nonconstant $P'$, take centers with $|P'|\ne nN(n+a)|\kappa|^2$, a dense open set by the open mapping theorem. For constant $P'$ choose a narrow sector on which the two terms do not cancel, possible since $\mu$ and $\bar\mu$ rotate in opposite directions. Thus in every case a fixed sector works at a dense open set of centers, with the multiplier locally bounded away from zero there.

Prescribe the log component in (12) to be $R_*\bar\lambda(-1\pm\mathrm i)$ with sign inward. All required coefficients are locally bounded by a constant times $R_*$. Use (11) for the commutator blocks and round the compensating basic combination to integer coefficients in a fixed real basis. The latter rounding costs $O(1)$ independent of $R_*$, and (11) costs $o(1)$ after $R_*$ is fixed. This proves (6). For fixed $R_*$, one first fixes a bound on the coefficients (uniform over the allowed phases and the local time neighborhood) and only then decreases the smallness threshold for $s$. The move has finite length for each $s\ne0$ and includes at least one nonconstant basic arc, giving the required lower bound, regardless of the large number of intermediate repetitions.

## 6. Endpoint construction

Start at a section with small $s$ in the inner half-sector. Transport to an admissible center, and shrink there as in §3. The smallness threshold can be chosen uniformly for nearby section times, so by the implicit function theorem at a simple zero the same access holds on an open set of initial data.

The regular excursions needed for [§5 of the polynomial-acceleration note](../r539-filipuk-halburd-infinite-paths/PROOF.md) follow directly from (3). Any prescribed finite value can be visited and left by a short out-and-back path to $U=s y$. For a path to infinity avoiding the roots of $R$, use $h=1/U$ near infinity. Then
$$
 \frac{dX}{dh}=\frac{h^{n-1}}{h^N(s^N F(1/(sh))-W-s^N B(t))},\qquad
 \frac{dW}{dh}=-s^a s^m g(1/(sh))\frac{dX}{dh}.
$$
These equations are analytic at $h=0$, since $m\le n-1$ and the denominator tends to $\ell$. Thus $X-X(0)$ is $h^n$ times a unit, giving actual branch points. As in the cited note one may approach along a final straight segment or turn back at its beginning.

For clarity, given any $T$ choose admissible centers approaching $T$ in nested punctured disks about it, each center also in the next disk. Near each center use §3 to spend a finite length at least one, obtaining an arbitrarily small parameter in the inner half-sector. Insert the two regular excursions just described and transport to the next center, all in shrinking neighborhoods avoiding $T$. At the finite-value excursions use a sequence with all sphere points as subsequential limits. At each stage take $s$ small enough for the next fixed route and local sector threshold, and for the excursions (including the marked straight segments) to fit inside a small ball avoiding $T$. Concatenation gives precisely the claimed infinite path and accumulation.

Finally, for regular evaluation at $T$, use separate finite transports after arbitrary shrinking to reach sections with $|X_*|=|(T-z)/s^n|\le A$. In the limiting (3), every such $X_*$ can be reached from $U=0$ at a regular nonzero $U$. Indeed near a simple root $\rho$ of $R$, the primitive of $dU/R$ after a fixed approach is $c+\beta\log \zeta$, $\beta=1/R'(\rho)$, in a local coordinate $\zeta$ vanishing there (absorb the regular part into the coordinate). Prepend loops to add a period $p_*$ with $\operatorname{Re}(p_*/\beta)$ arbitrarily large, possible since the periods span the plane. Now $(X_*-c-p_*)/\beta$ is in the left half-plane of allowed logarithms. One can continue from the approach point to this logarithm within that half-plane, staying off the root. This gives a finite regular path to a point near $\rho$, with $U\ne0$. Nearby targets follow by short regular flows, so compactness gives finitely many paths with short final flows and a common positive lower bound on $|U|$. They persist under (3) by analytic dependence for small $s$, correcting $o(1)$ time errors by the same short flows. Hence $|y(T)|\gtrsim |s|^{-1}$ is unbounded.
