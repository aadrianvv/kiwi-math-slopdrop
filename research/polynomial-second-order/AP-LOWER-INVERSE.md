# Finite branching in the two lower-degree inverse-power normal forms

Research draft. We treat exactly the displayed families [Halburd, arXiv:2502.15103v1, (37a) and (37b)](https://arxiv.org/pdf/2502.15103v1#page=24), complementing [(37c)](AP-QUINTIC-INVERSE.md). We do **not** use a claimed reduction from more general Laurent equations to these forms. All coefficient assumptions below are hypotheses.

## 1. Statement

On a disk let $a$ be affine, $b,\kappa$ constants, and $\sigma,\ell$ analytic. Consider
$$
 y''=P(z,y)+\kappa(y-\sigma)^{-3}+\ell(y-\sigma)^{-2},\qquad
 P(z,y)=
 \begin{cases}
 6y^2+a(z),&n=2,\\
 2y^3+a(z)y+b,&n=3 .
 \end{cases}
 \tag{1}
$$
In the displayed families $\kappa=c_0$ and $\ell=c_0\rho$, so $\kappa=0$ means **both** inverse terms are absent. AP is pointwise finite branching under analytic continuation around loops in the disk for each regular solution germ, with no common branch bound.

**Theorem.** In the no-pole case both forms have AP. For $\kappa\ne0$ the degree-two form never has AP, and the degree-three form has AP exactly when
$$
 \ell=\sigma=b=0 .
 \tag{2}
$$

In the no-pole case this is classical Painlevé I or II, or an autonomous limit, as recalled in [AP-GLOBAL](AP-GLOBAL.md). In (2), $u=y^2$ satisfies
$$
 u''=(u')^2/(2u)+4u^2+2au+2\kappa/u .
$$
With $\epsilon^2=-4\kappa$ and $H=(u'-\epsilon)/(2u)$ one has
$$
 H'=-H^2+2u+a,\qquad H''=2H^3-2aH+2\epsilon+a'.
$$
Thus $H$ and $u=(H'+H^2-a)/2$ are meromorphic by Painlevé II or elliptic integration, proving sufficiency.

Assume henceforth $\kappa\ne0$ and AP. Write
$$
 e=1,\qquad p=2/(n-1),\quad m=p+1,\quad D=2m=p(n+1),
 \quad W=y-\sigma,\quad v=y',
$$
$$
 \Pi(z,y)=2\int_0^y P(z,t)\,dt,\qquad
 E=v^2-\Pi+\kappa/W^2+2\ell/W .
$$
Thus
$$
 E'=-\Pi_z+2\ell'/W+2\ell\sigma'/W^2+2\kappa\sigma'/W^3.
 \tag{3}
$$

## 2. Sections and outer cycles

We recall the details from [the quintic proof, §§2–3](AP-QUINTIC-INVERSE.md) needed to use a singular section. At infinity put $h=y^{-1/p}$ and take a sign of $h^m v$ near the corresponding nonzero limiting square root. When $p=2$ the two choices of $h$ switch signs, so one fixed sign suffices. Use the corrected energy $F_\infty=E+P_{\rm corr}$ with the following corrections, using a sign $\varepsilon=\pm1$:
$$
\begin{array}{c|c|c}
 n& h^mv\text{ near}& P_{\rm corr}\\ \hline
 2&2\varepsilon&2\varepsilon a'/h\\
 3&\varepsilon&\varepsilon a'/h .
\end{array}
$$
These are the regular inverse charts of [AP-GLOBAL, §§2–4](AP-GLOBAL.md), with zero residues since $a''=0$ and $b$ is constant. The extra terms of (3) are regular in $h$, while those in $(h^mv)^2$ start at order at least $D+p$, so regularity is unchanged. Here $dz/dh=-p/(h^mv)$ is nonzero at the center.

At the finite pole take the moving-frame velocity $v_W=v-\sigma'$ and energy
$$
 H=v_W^2+\kappa/W^2+2\ell/W-\Pi(z,W+\sigma)+\Pi(z,\sigma)+2\sigma''W .
 \tag{4}
$$
This differs from the finite-chart energy of the quintic proof only by a bounded coefficient on compact time sets. Its derivative is $2\ell'/W+O(1)$ near the pole. As there, $\eta=W v_W$ near either $\eta_0^2=-\kappa$ gives a regular chart in $W$ for $z,H$ via $dz/dW=W/\eta$. The correction $-2\ell'W/\eta_0$ for the growth estimate, cut off according to $\eta$, works unchanged: $\eta-\eta_0=O(|W|+|W|^2|H|)$ there. Thus the patched linear growth bound and compact-time continuation argument of that proof apply: finite-length obstructions are Puiseux singularities, and pointwise AP gives finitely many sheets for each solution. In particular there are only finitely many infinity data $(z,F_\infty)$ of a continued solution over compact subdisks. At the regular section $W=\rho$ with any fixed $\rho>0$ the same holds for pairs $(z,v)$ unless $W\equiv\rho$ for that solution. Our returns there will have $|v_W|$ large, excluding this exception.

On the infinity section put $F_\infty=s^{-D}$. Transport as in the quintic proof, with
$$
 U=s^p y,\qquad V=s^m v,\qquad {\rm time}=z+sX,\qquad K=s^D E .
$$
At $s=0$ the limiting elliptic curve and time form are
$$
 V_0^2=1+C U^{n+1},\qquad C=4\ (n=2),\quad C=1\ (n=3),
 \qquad \omega=dU/V_0 .
$$
Take closed cycles $\Gamma$ based at the chosen infinity, otherwise missing the infinities, $U=0$ and $V_0=0$. Their periods $P_\Gamma=\oint_\Gamma\omega$ span $\mathbb C$ over $\mathbb R$. The maps of the infinity section have the expansions
$$
 \Delta z=s P_\Gamma+O(s^{1+2p}),\qquad
 \Delta s=c_*a'\overline{P_\Gamma}s^{2+2p}+O(s^{3+2p}),
 \qquad c_*\ne0 .
 \tag{5}
$$
Indeed $dX=dU/V$ and in $V^2$ the first correction to $K+C U^{n+1}$ has order $2p$. In $dK$ the leading possible term by (3) is $-2a's^{1+2p}U^{n-1}\omega/(n-1)$; the $F_\infty$ correction regularizes it by an exact differential at the base. The period of $U^{n-1}\omega$ is a nonzero constant multiple of $\overline{P_\Gamma}$: the form is residue-free, with character inverse to that of $\omega$ under the primitive $(n+1)$st-root rotation, and is not exact. For the last assertion, the odd part of a primitive without affine poles would have form $V_0 Q(U)$ for a polynomial $Q$; then $V_0\,d(V_0Q)/dU$ has degree $n+\deg Q$ for $Q\ne0$. The root conversion $s_{\rm end}=s(s^D F_{\infty,{\rm end}})^{-1/D}$ gives (5).

These analytic maps preserve $s^{-D-1}dz\wedge ds$, by preservation of $v\,dz\wedge dv$ at fixed $y$ and passage to the regular chart, and conjugation by $(z,s)\mapsto(z,\zeta s)$, $\zeta^D=1$, rotates the cycles by $(U,V_0)\mapsto(\zeta^p U,\zeta^m V_0)$ or its inverse. This rotation fixes the selected infinity. As in the quintic proof, concatenations represent analytic continuation using detours at that section. Thus finite lists have finite local orbits by the compact-time conclusion above.

### 2.1. A zero-period identity

We claim that each cycle with $P_\Gamma=0$ gives the identity germ in either of the situations
$$
 a'\ne0 \qquad\text{or}\qquad \text{all coefficients constant}.
 \tag{6}
$$
For the autonomous situation the motion on the section is translation in $z$ by $sP_\Gamma(s)$, $P_\Gamma(0)=P_\Gamma$, keeping $s$ fixed. With two basic real-independent periods the real coordinates of $P_\Gamma(s)$ in the moving basis must be rational for small positive $s$. Otherwise repeated translation and bounded corrections after each step back to a fundamental parallelogram give an infinite local orbit. Continuity then forces those coordinates to be constant, hence zero.

For $a'\ne0$ we detail the minor order changes in [AP-DISK, §§3 and 5](AP-DISK.md). The group of any finite list including the cycle under test, two independent periods, and all deck rotations is solvable by [Ribón, Theorem 1(1)](https://arxiv.org/pdf/1509.01153#page=2): the linear parts here are **unipotent** upper triangular, which suffices. The horizontal reset and vertical-leading-word exclusion in AP-DISK work with $e=1$, $d=2p$ there. The same formal logarithms exist in the $s$-adic filtration since substitution minus identity increases that filtration by at least one, even for these nonidentity linear parts.

For a generator log $X_i$ put $B_i=c_*a'\overline{P_i}$. Then
$$
 (X_i)_z=P_i s+O(s^{1+2p}),\qquad
 (X_i)_s=B_i s^{2+2p}+O(s^{3+2p}),\qquad
 \partial_z(X_i)_z=B_i s^{1+2p}+O(s^{2+2p})
$$
by (5) and preservation of the area form. Count order $q$ by horizontal degree at least $q$ and vertical degree at least $q+1$. The first derived group has order at least $2+2p=D$, since the leading fields $P_i s\partial_z$ commute and the remaining fields have order at least $1+2p$. This replaces the estimate $4e>D$ used there.

If the group is nonabelian, its last nontrivial derived group has commuting logs of order $q\ge D$. Their mutual area pairings are constant and vanish by order, so the logs have a common slope. The vertical-leading exclusion and the deck of order $D$ force this slope to be $O(s^{D+1})$ by the exact argument of AP-DISK. Thus any nonzero such log $Y$ has $Y_z=A_0s^q+O(s^{q+1})$ for a nonzero constant $A_0$, $\partial_zY_z=O(s^{q+D})$, $Y_s=O(s^{q+D+1})$. Bracketing with the two basic logs gives independent horizontal terms $(q-1)A_0B_i s^{q+1+2p}$. The corresponding commutator words, still in that last group, reset the time variable at cost $O(s^{D+2})$ in $s$ after a basic step of size $O(s)$ in time. Since $D>2p$, this is negligible compared with the decrease in $|s|$ of size $\gtrsim |s|^{2+2p}$ available by choosing a signed basic step. Iteration contradicts finite orbits. The group must be abelian. The two basic logs are then an independent commuting frame over the formal fraction field, so each commuting log is a constant linear combination of them. Comparing its $P,\bar P$ components as in the first paragraph of AP-DISK §6 proves the zero-period claim.

### 2.2. Relating the outer and fixed sections

One cycle to which the claim applies goes from infinity to a small circle about $U=0$, goes once around it on one sheet, then returns by the connector. Its limiting period is zero. The same cycle can be taken down to the **fixed** section $W=\rho$ and circle $|W|=\rho$, with positive orientation. We give details both for this deformation and for the basic time resets needed later.

On a small collar use $u=s^p W=U-s^p\sigma$ instead of $U$ and continue from $u=\delta$ to $u=s^p\rho$ for real positive $s$ with $0<s^p\rho<\delta$, $\delta$ fixed small. On $s^p\rho\le |u|\le\delta$ we have $|W|\ge\rho$, and
$$
 \frac{d\,{\rm time}}{du}=\frac{s}{V-s^m\sigma'},\qquad
 \left|\frac{dK}{du}\right|\le C_1 |s|^{D+1-p(n-1)}
$$
by (3) whenever the denominator stays bounded away from zero. Starting with $K=1+o(1)$, the equation for $V^2$ keeps $V$ close to the selected square root near $1$ or $-1$ on all these circles and connectors, by taking $\delta$ small and using the bounds over paths of uniformly bounded length in $u$. The exponent is positive. This proves existence throughout the deformation, with the same endpoint by analytic continuation. The initial switch between $U$ and $u$ away from zero is a small deformation, since $\sigma$ is bounded on the compact time neighborhood. Going out to the fixed circle and back along the reverse connector conjugates its local return to the outer return: transports between the fixed sections are locally invertible by uniqueness, and intermediate paths at nearby data can be kept in the same homotopy by regularity. In particular under (6) the fixed-circle return is the identity at the incoming data, whose times tend to the chosen initial time and whose moving velocities have magnitude tending to infinity. The paths can be taken on either local sheet by choosing the connector.

We also need two basic cycles based at $W=\rho$ when $a'=0$. There take $E=s^{-D}$ with $v$ near $s^{-m}$. Transport out to a small fixed scaled radius, follow cycles with real-independent limiting periods away from $U=0$, and return down the connector, now never needing infinity. This works for complex $s$ too: join $s^p\rho$ radially and by an arc to the fixed scaled point, with bounded length, using the same estimates. Since $a'=0$, the right side of (3) is bounded on these paths ($|W|\ge\rho$ on the collar) and tends uniformly to zero away from each small scaled neighborhood of $u=0$. The part inside a scaled radius $\epsilon$ has length $O(\epsilon)$ in $u$ by the radial and arc choices, hence time length $O(\epsilon |s|)$. We obtain signed steps
$$
 \Delta z=s(P_i+o(1)),\qquad \Delta E=o(|s|),\qquad
 \Delta s=o(|s|^{D+2}) .
 \tag{7}
$$
Indeed the two connector integrals after dividing the time by $s$ cancel to $o(1)$, since $K=1+o(1)$ on both and the scaled time integrands converge uniformly to the same unperturbed integrand. The estimates are uniform in the direction of $s$. Thus from $|z-z_*|\le B|s|$ these steps reset to $|z-z_*|\le A|s|$ in a bounded number of steps for fixed $B$, with $A$ independent of $B$, by choosing the projection toward $z_*$ as in AP-DISK §3. This estimate uses only the uniform $o(1)$ and not holomorphic dependence of a choice of connector on the entire punctured $s$ disk.

## 3. The annulus coefficient

On the fixed section $W=\rho$ consider the return around $|W|=\rho$. Write the moving-frame equation as
$$
 W''=\kappa W^{-3}+\sum_{i=-2,0,1,\ldots,n} c_i(z)W^i,\qquad
 c_{-2}=\ell,\qquad \sum_{i\ge0} c_i W^i=P(z,W+\sigma)-\sigma''.
$$
Let $j$ be the first even index with $c_j\not\equiv0$, if there is one, and put $q=j+5$. Use initial $H=r^{-2}$ from (4), choosing $v_W=r^{-1}+O(r)$ (the two directions are included by the choice of $r$). Then
$$
 \begin{split}
 \Delta z&=L_j c_j r^q+O(r^{q+1}),\\
 \Delta H&=M_j c_j' r^{q-2}+O(r^{q-1}),\\
 c_j\ {\rm constant}:\qquad &\Delta H=O(r^q),
 \end{split}
 \tag{8}
$$
where $L_j,M_j$ are nonzero constants. In addition, if $j=-2$ with $\ell$ constant,
$$
 \Delta z=2\pi i\ell r^3+O(r^4),\qquad
 \Delta H=-2\pi i\kappa c_0' r^3+O(r^4).
 \tag{9}
$$
All coefficients on the right are at the starting time.

For $j=-2$ and varying $\ell$, the first two lines of (8) follow directly on the fixed circle. Indeed
$$
 H=v_W^2+\kappa/W^2-\sum_i 2c_i W^{i+1}/(i+1),\qquad
 dH=-\sum_i 2c_i'W^{i+1} dz/(i+1).
 \tag{10}
$$
Thus $dz=dW/v_W$, and expanding gives $\Delta z=2\pi i\ell r^3+O(r^4)$ from the $1/W$ term and $\Delta H=4\pi i\ell' r+O(r^2)$. Along the fixed circle $H-H_{\rm initial}=O(r)$, costing only $O(r^4)$ in $dz$.

For the remaining claims $\ell$ is constant (possibly zero). First perform the return on a smaller circle in the variables
$$
 W=r x,\qquad {\rm time}=z+r^2 X,\qquad V=r v_W,\qquad K=r^2H .
$$
Use the circle $|x|=R$ with $R$ large fixed, based at $R$. For the moment take $K=1$ initially. The equations are
$$
 \begin{aligned}
 dX&=dx/V,\quad
 V^2=K-\kappa/x^2+\sum_i 2c_i r^{i+3} x^{i+1}/(i+1),\\
 dK&=-\sum_i 2c_i' r^{i+5}x^{i+1} dX/(i+1).
 \end{aligned}
 \tag{11}
$$
Use $V_0=(1-\kappa/x^2)^{1/2}$ near $1$. The limiting period of $dX$ vanishes. Transport is analytic in $r$ and the initial $K$ near one.

Compare with the model in which all even-indexed $c_i$ vanish. Its return is exactly the identity for small $r$. To verify this, $u=x^2$ satisfies
$$
 (du/dX)^2=4u\left(K+\sum_{i\ {\rm odd}}2c_i r^{i+3}u^{(i+1)/2}/(i+1)\right)-4\kappa .
$$
Differentiating, the explicit coefficient derivatives cancel by (11), giving
$$
 d^2u/dX^2=2K+\sum_{i\ {\rm odd}}2(i+3)c_i r^{i+3}u^{(i+1)/2}/(i+1)
$$
together with the regular $K$ equation of (11) in $u$. At $r=0$ this is an entire quadratic solution, with $K$ constant. For small $r$ the regular system therefore has a single analytic solution on a disk containing all $X$ excursions of the fixed circle, by ordinary analytic ODE dependence on a compact disk. Explicitly one may continue on radial segments with uniform bounds close to the quadratic solution and use local uniqueness to patch neighboring segments. Since $du/dX$ at the base stays away from zero, the return to the same $u$ at an $X$ tending to zero gives $X=0$ and the same $K$.

The first difference in $V^2$ from that comparison at order $r^{j+3}$ is $2c_j x^{j+1}/(j+1)$ as a coefficient, since energy changes from this term start two orders later. The leading differences in $X$ and $K$ are therefore $L_j c_j r^{j+3}$ and $M_j c_j' r^{j+5}$ respectively, with
$$
 L_j=-\frac1{j+1}\oint\frac{x^{j+1}dx}{V_0^3},\qquad
 M_j=-\frac2{j+1}\oint\frac{x^{j+1}dx}{V_0}.
$$
These coefficients are nonzero by the binomial term of index $(j+2)/2$ in the Laurent expansion. If $c_j$ is constant, the difference in $K$ is $O(r^{j+7})$: the next possible even derivative has index $j+2$, while all odd derivatives in (11) are multiplied by at least $r^6$, and their time integrands differ only at order $r^{j+3}$ or higher. In particular for $j=-2$ with $\ell$ constant, the $K$ difference at order five comes only from $-2c_0' x\,dX$, giving coefficient $-2\pi i\kappa c_0'$. This proves the desired inner-circle estimates on converting back to time and $H$. The calculations hold also with initial $K$ near one: the integral coefficients vary analytically with it, using $V_0=(K_{\rm initial}-\kappa/x^2)^{1/2}$ instead.

To transfer the estimates to $W=\rho$, take $r>0$ first. The fixed circle can be deformed to the inner circle with a radial connector out and back. On $Rr\le |W|\le\rho$ the scaled velocity $r v_W$ stays uniformly close to $1$ for large $R$ and small $r$, since $r^2\kappa/W^2=O(R^{-2})$ and the remaining potential terms are $O(r)$ or smaller after multiplying by $r^2$. In fact along the circles and connectors $z$ changes by $O(r)$ and $H$ by $O(r)$ since $\ell'=0$ in (10). This proves existence during the deformation and gives $K_{\rm initial}=1+O(r^3)$ on arrival at the inner circle. With the connector endpoints fixed during differentiation, the derivative matrix of the reverse transport in $(z,H)$ has diagonal entries $1+O(r)$ and off-diagonal entries $\partial_H z_{\rm end}=O(r^3)$, $\partial_z H_{\rm end}=O(r)$. Indeed $(1/v_W)_H=O(r^3)$, its partial time derivative is $O(r^3)$ by constancy of $\ell$, and the coefficient multiplying $dz$ in $dH$ and its partial time derivative are bounded. The bounds follow by the variational equation on the bounded connector and hold also along the segment between the nearby return data. Hence reversal preserves the displayed leading terms, including the sharper constant-$c_j$ estimates. The incoming time change $O(r)$ is likewise harmless. Finally on the original fixed circle the displacements of $z,H$ are analytic in $r$ at zero, by using $H-r^{-2}$ as variable in (10) and the square root near $r v_W=1$. The expansions derived for positive $r$ thus hold for complex $r$ as well, locally uniformly in time. This proves (8)–(9).

## 4. Consequences of the annulus

If there is no such even $j$, the shifted acceleration is odd, which immediately gives the desired necessity: the degree-two leading coefficient rules this out for $n=2$, whereas in degree three $c_2=6\sigma$ forces $\sigma=0$ and then $c_0=b=0$, with $\ell=0$ as well. Suppose therefore that $j$ exists.

Under either condition in (6), §2.2 contradicts (8) by starting at a time with $c_j\ne0$ and taking $s$ small positive: the incoming time tends to the chosen time and $|r|\to0$, so the fixed circle has a nonzero time shift. Thus it remains to show that $a'=0$ forces all coefficients constant in this case.

Take $a'=0$ and write $P=P(y)$. On the fixed section we have
$$
 E=H+2\sigma' v_W+(\sigma')^2-\Pi(\sigma)-2\sigma''\rho.
 \tag{12}
$$
In variables $(z,H)$ the partial derivative of $E$ in $H$ is $1+O(r)$ and in $z$ it is $2\sigma'' r^{-1}+O(1)$, since at fixed $H$ the time derivative of $v_W$ is $O(r)$. Thus (8) gives
$$
 \begin{array}{ll}
 c_j'\not\equiv0: &\Delta E=M_j c_j' r^{q-2}+O(r^{q-1}),\\
 c_j\text{ constant}: &\Delta E=2\sigma''L_j c_j r^{q-1}+O(r^q).
 \end{array}
 \tag{13}
$$
If $j=-2$, $\ell$ constant and $\sigma''=0$, the next term is by (9), (12)
$$
 \Delta E=-2\pi i\,\sigma'
       \big(\kappa P'(\sigma)+2\ell P(\sigma)\big)r^3+O(r^4).
 \tag{14}
$$
Here $c_0'=P'(\sigma)\sigma'$ and $\Pi'=2P$. All the derivative comparisons may be integrated on the straight segment between the initial and returning data; $H$ varies by $O(r)$ or less there.

For completeness, each nonzero leading coefficient in (13)–(14) violates finite orbits. In the parameter $E=s^{-D}$ of (7) we have $r=s^m(1+O(s^m))$ by (12) and the positive velocity choice. Set $h_*=mq$. If the term in $\Delta E$ has exponent $q-2+t$, $t=0,1,2$ respectively, then
$$
 \Delta z=O(s^{h_*}),\qquad
 \Delta s=B(z)s^{h_*+mt+1}+O(s^{h_*+mt+2})
$$
for $B$ a nonzero constant multiple of that leading coefficient. Choose a center with $B_*\ne0$ and work with $|B/B_*-1|<1/4$. Put $k=h_*+mt$. Start at the center with $J=-s^{-k}/(kB_*)$ large positive. In blocks of $\lfloor |s|^{1-h_*}\rfloor$ fixed-circle returns the change in $z$ is $O(|s|)$, the relative change of $s$ is $O(|s|^{1+mt})$, and $J$ gains $B/B_*+O(s)$ per step. Reset time after each block by (7). The bounded number of reset steps costs $o(|s|^{D+1-k})$ in $J$, negligible compared with the block gain since $mt\le D$. The little-oh in (7) matters at equality. Iteration keeps all times local and sends $s$ to zero, contrary to finiteness.

It follows successively that $c_j$ is constant and $\sigma''=0$. For $j=-2$, (14) now forces $\sigma$ constant since the polynomial $\kappa P'+2\ell P$ is not identically zero. For $j\ge0$ one has $\ell=0$ and $c_0=P(\sigma)$ is constant (zero if $j>0$), again forcing $\sigma$ constant. Thus all coefficients are constant, already excluded under (6). This completes the proof. $\square$
