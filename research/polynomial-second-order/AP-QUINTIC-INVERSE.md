# Which equations in the inverse-power quintic family have finite branching?

Research draft. This answers the question about **(37c)** discussed on pp. 24–26 of [R. Halburd, *Global branching of solutions to ODEs and integrability*, arXiv:2502.15103v1](https://arxiv.org/pdf/2502.15103v1#page=24). In particular we take the displayed family as the input, not any claimed necessity of that family among more general Laurent equations. The earlier double-sheet and surface-regularisation hypotheses of [Halburd–Kecker](https://pure.port.ac.uk/ws/files/2953593/IL70_Article_Halburd_Kecker.pdf#page=3) and [Filipuk–Stokes](https://arxiv.org/abs/2209.10515) are not imposed. The proof uses the finite-orbit and symplectic-germ argument of [AP-DISK](AP-DISK.md), now on a section of **singular times**.

## 1. Statement

On a disk take $a$ affine, $c=a^2/4+\gamma$ with $\gamma$ constant, $\kappa\ne0$ constant, and $b,d,\ell,\sigma$ analytic. Consider
$$
 y''=\tfrac34 y^5+a y^3+b y^2+cy+d+
       \frac{\kappa}{(y-\sigma)^3}+\frac{\ell}{(y-\sigma)^2}.
 \tag{1}
$$
The algebro-Painlevé property (AP) means that for each regular solution germ at each base time, its analytic continuations around closed curves in the disk give finitely many values at that time. There is no uniformity in the solution.

**Theorem.** Equation (1) has AP if and only if
$$
 b=d=\ell=\sigma=0
 \tag{2}
$$
identically. For the pole-free case of (37c), i.e. both $\kappa$ and $\ell$ zero, the corresponding criterion is $b=d=0$ by [AP-QUINTIC](AP-QUINTIC.md).

Sufficiency is classical: with (2) the square $u=y^2$ satisfies
$$
 u''=\frac{(u')^2}{2u}+\frac32u^3+2au^2+2cu+2\kappa/u.
$$
For $a'\ne0$ this is a constant rescaling and translation of Painlevé IV, whose solutions are meromorphic. Indeed with $\alpha^2=a'/2$ take $x=a/(2\alpha)$ and $u=\alpha U(x)$. For $a$ constant, $(u')^2$ is a quartic polynomial in $u$ by one integration, giving meromorphic solutions by elliptic integration or its degenerations. These observations also apply with $\kappa=0$.

## 2. The two singular charts and the finite-orbit property

Put $v=y'$, $W=y-\sigma$,
$$
 \Pi=y^6/4+ay^4/2+2by^3/3+cy^2+2dy,\qquad
 E=v^2-\Pi+\kappa W^{-2}+2\ell W^{-1}.
$$
With $\Pi_z$ denoting the partial derivative at fixed $y$,
$$
 E'=-\Pi_z+2\ell'/W+2\ell\sigma'/W^2+2\kappa\sigma'/W^3 .
 \tag{3}
$$
Near infinity use $h=1/y$, $h^3v\sim\varepsilon/2$ for $\varepsilon=\pm1$, and
$$
 F=E+\varepsilon\left(\frac{a'}{2h^2}+\frac{4b'}{3h}\right).
 \tag{4}
$$
The system in $h$ for $z,F$ is regular analytic for bounded data near $h=0$, with $dz/dh=-h/(h^3v)$. This is the quintic calculation of [AP-GLOBAL, §§2–4](AP-GLOBAL.md), with the same zero residue by $a''=0,\ c'=aa'/2$. Indeed the extra terms of (3) are regular there, and the extra terms in $(h^3v)^2$ are $O(h^7)$, so the singular coefficients are unchanged. In particular the time projection has order two at the chart center. The parameter $F$ in (4) at $h=0$ will be used without any further correction.

Here are details giving the compact-time continuation argument for this equation with a finite pole. As in §5 of AP-GLOBAL, for the growth estimate only, add a term $O(h)$ to (4) cancelling the constant term of $dF/dh$ at $F=0$. Its effect through the square root and its partial time derivative are $O(h)$, and the dependence on the new energy contributes $O(|h|^3|F_{\rm new}|)$ by the reciprocal square-root estimate there. Thus in the infinity sign neighborhoods the modified energy obeys $|dF_{\rm new}|\le C(1+|F_{\rm new}|)|dz|$. The same large-$y$ cutoffs as in that proof patch this to $E$ off those neighborhoods.

Near $W=0$ use instead the moving-frame energy
$$
 H=(v-\sigma')^2+\kappa W^{-2}+2\ell W^{-1}
       -\Pi(z,W+\sigma)+2\sigma''W,\qquad
 \eta=W(v-\sigma').
$$
Its time derivative is $2\ell'/W+O(1)$ uniformly on compact time sets, since the remaining terms are partial derivatives at fixed $W$. In the sign neighborhoods $\eta\sim\eta_0$ with $\eta_0^2=-\kappa$ the system in $W$ is analytic at zero for bounded $H$, by
$$
 \frac{dz}{dW}=\frac W\eta,\qquad
 \frac{dH}{dW}=\frac{2\ell'+O(W)}{\eta},\qquad
 \eta^2=-\kappa-2\ell W+W^2\big(H+\Pi-2\sigma''W\big).
$$
For the growth estimate replace $H$ by $H-2\ell' W/\eta_0$ there. Its time derivative is bounded by $C(1+|H|)$ because $|\eta-\eta_0|\le C(|W|+|W|^2|H|)$. Cut off just this last correction by a smooth cutoff in $\eta$, equal to one close to the sign and supported in a small neighborhood of it. On the transition $|H|\gtrsim |W|^{-2}$ and $|d\eta/dz|=O(|W|^{-2})$, so the same bound holds. Off the sign neighborhoods $|H|\gtrsim |W|^{-2}$ gives it directly. Finally interpolate between $H$ and $E$ on a fixed small annulus in $W$. Their difference there is $O(1+|v|)$, each derivative is bounded, and the cutoff derivative costs $O(1+|v|)$. The resulting energy is $v^2+O(1+|v|)$ there, sufficient for the same estimate.

This gives one modified energy satisfying the linear growth bound everywhere over compact time sets. Along a finite-length path it stays bounded. Failure of regular continuation at its end must therefore approach one of the two singular regions: on the intervening compact sets of $y$ off $W=0$, bounded energy gives bounded $v$ and uniform local existence. The corresponding chart energy stays bounded and the sign stabilizes, so the regular chart gives a convergent Puiseux expansion. Under AP the countable-exceptional-set argument of [AP-GLOBAL, §5](AP-GLOBAL.md) now gives finite sheets on the disk: the reachable projected obstructions form a countable set, continuations along segments avoiding that set have only finitely many germs by pointwise AP at a generic point, and the finitely many germs extend by regular or Puiseux charts at each exceptional point. The same argument applies to Puiseux zeros of $W$ as to poles. In particular a single continued solution has only finitely many infinity data $(z,F,\varepsilon)$ over a compact subdisk.

## 3. Return maps at infinity

Fix one infinity sign. At $h=0$ take $F=s^{-6}$ with $s$ small and nonzero. Use
$$
 \text{time}=z+s^2X,\qquad U=s y,\qquad V=s^3v,\qquad K=s^6E,
$$
holding the initial $s$ fixed along each transport. The limiting curve and periods are
$$
 S:\ V_0^2=1+U^6/4,\qquad \omega=dU/V_0,\qquad P_j=\oint_\Gamma U^j\omega,\qquad P=P_0.
$$
Cycles are based at the chosen infinity, otherwise avoiding both infinities, $U=0$ and $V_0=0$. Periods of residue-free forms singular at the base are taken after a small detour there. For $P_{-1}$ the cycles also specify the winding at $U=0$.

In scaled coordinates the transport equations are $dX=dU/V$ and
$$
 \begin{aligned}
 V^2={}&K+U^6/4+s^2aU^4/2+2s^3bU^3/3+s^4cU^2+2s^5dU\\
       &-\frac{\kappa s^8}{(U-s\sigma)^2}-\frac{2\ell s^7}{U-s\sigma},\\
 dK={}&\left[-s^4a'U^4/2-2s^5b'U^3/3-s^6c'U^2-2s^7d'U\right.\\
       &\left.\qquad+\frac{2s^9\ell'}{U-s\sigma}
       +\frac{2s^{10}\ell\sigma'}{(U-s\sigma)^2}
       +\frac{2s^{11}\kappa\sigma'}{(U-s\sigma)^3}\right]dX .
 \end{aligned}
 \tag{5}
$$
All coefficients are at $z+s^2X$. Use $w=1/U$ and
$$
 f=s^6F=K+\varepsilon(s^4 a'U^2/2+4s^5b'U/3)
$$
at the base. Equations (5) are regular there in $w,X,f$: the reciprocal square root after extracting $U^3$ is analytic near the chosen sign and the negative Laurent coefficients of $df/dw$ vanish by (4). This cancellation also holds at $s=0$ by analyticity of those coefficients. Away from this chart the fixed paths stay clear of the shrinking excluded region near $U=0$. Thus transport from $X=0,f=1$ defines analytic germ maps
$$
 T_\Gamma:(z,s)\longmapsto
 (z+s^2 X_{\rm end},\ s f_{\rm end}^{-1/6})
 \tag{6}
$$
using the root near one. Each leaves the sign unchanged. The limiting time shift in $X$ is $P$. All excursions in original time cost $O(|s|^2)$.

The maps (6) preserve $s^{-7}dz\wedge ds$. As in [AP-DISK, §2](AP-DISK.md), transport between fixed $y$ sections preserves $v\,dz\wedge dv=\tfrac12 dz\wedge dF$ there, and we pass to the limit $h=0$ by regular dependence. Small deformations of the intermediate paths at fixed ends do not affect the transports, so this applies to the scaled choices of paths too. Conjugation by $(z,s)\mapsto(z,\zeta s)$, $\zeta^6=1$, permutes the maps for cycles rotated by $(U,V_0)\mapsto(\zeta U,\zeta^3 V_0)$ or its inverse. This rotation fixes each infinity sign.

For any finite list of cycles and their rotations, the maps and their inverses on a sufficiently small bidisk have finite local orbits. Indeed concatenation starting from singular data stays on the same continued solution: joins at the infinity section may be replaced by arbitrarily small detours around $h=0$ in its regular chart, without changing the incoming and outgoing germs. The initial and final ends of such paths simply give Puiseux data of that solution. Inverses represent reverse transports. Thus §2 gives finiteness, with at most six lifts for each nonzero energy.

For use below, on $S$ one has
$$
 \begin{gathered}
 P_4=\kappa_0\bar P,\quad \kappa_0\ne0,\qquad
 P_{-2}=P_4/2,\qquad P_{-3}=P_3/8,\\
 J_j:=\oint_\Gamma U^j\,dU/V_0^3=(2-j)P_j/3 .
 \end{gathered}
 \tag{7}
$$
The first relation and the existence of cycles with $P=0$ but $P_1,P_3\ne0$ are proved in [AP-QUINTIC, §2](AP-QUINTIC.md): use the characters of $U\mapsto e^{2\pi i/6}U$ and anti-invariant cycles under $(U,V_0)\mapsto(-U,-V_0)$. One may rebase by paths out and back avoiding the forbidden finite set, or take based differences of cycles and their images. The other identities follow by differentiating $V_0/U$, $V_0/U^2$ and $U^{j+1}/V_0$ respectively. Also a small circle around $(0,1)$ gives $P=0$ but $P_{-1}\ne0$. These period statements concern the limiting curve only.

## 4. Every zero-period cycle must give the identity

We prove
$$
 P=0\quad\Longrightarrow\quad T_\Gamma={\rm id}.
 \tag{8}
$$

**Nonconstant $a$.** Equations (5)–(7) give
$$
 \Delta z=P s^2+O(s^4),\qquad
 \Delta s=(a'\kappa_0/12)\bar P s^5+O(s^6).
 \tag{9}
$$
For the energy coefficient one integrates $-(a'/2)U^4\omega$, regularized at the base by the exact correction in $f$. More explicitly, the coefficient on the base chart is $-(a'/2)(U^4\omega-d(\varepsilon U^2))$, regular at the base. Closing by a small detour shows that the resulting period is $-(a'/2)P_4$ before the root conversion in (6). This rule also applies to the $b'$ term below, with the corresponding exact correction.

Apply the group argument of [AP-DISK, §5 and the first paragraph of §6](AP-DISK.md). To make clear its range: the proof of commutativity there uses the leading orders (9) with $e=2,p=1$, $D=6$ in the area form, $4e>D$, and a deck rotation of order greater than $2p$. Here the deck order is six instead of three, giving the stronger slope estimate $Y_s/Y_z=O(s^7)$ in that proof. The horizontal reset, no-vertical-word argument, and solvability input [Ribón, Theorem 1(1)](https://arxiv.org/pdf/1509.01153#page=2) apply exactly as there, by the finite local orbits just proved. In particular, if the group were nonabelian, bracketing a last-derived log of order $q\ge4$ with two basic logs would give independent horizontal corrections of order $q+4$ with vertical cost $O(s^{q+11})$, contradicting finite orbits via (9).

Include the cycle under test and two real-independent $P$ periods in the finite list. For the resulting abelian group the two corresponding logs have nonzero determinant by (9). Any commuting log is a constant linear combination of them as in AP-DISK, since both partial derivatives of the coefficients vanish. Comparing $P,\bar P$ in (9) proves (8). The small-time interpolation at the end of AP-DISK is **not** needed.

**Constant $a$.** Then $c$ is constant. We first show that all the other coefficients must be constant too. If not, choose the first varying coefficient in the following table. For a suitable zero-period cycle the change of $f$ in (6) starts as indicated:
$$
 \begin{array}{c|c}
 \text{first varying coefficient} &\text{leading term of }\Delta f\quad(P=0)\\ \hline
 b&-(2b'/3)s^5 P_3\\
 d&-2d's^7 P_1\\
 \ell&2\ell's^9 P_{-1}\\
 \sigma&(4\ell\sigma+2\kappa)\sigma's^{11} P_{-3}.
 \end{array}
 \tag{10}
$$
Indeed (5) gives the first three directly, using the regularization already explained. In the last line the earlier $2\ell\sigma's^{10}P_{-2}$ vanishes by (7). The first change in $dX$ from $\omega$ is of order at least two in $s$, as is the change in the argument of a coefficient, so only the indicated expansion of the denominators contributes next. The last displayed coefficient cannot vanish identically for nonconstant $\sigma$ and constant $\ell$ because $\kappa\ne0$. The needed cycles exist by (7).

For precision, let $r$ denote the power of $s$ in (10). For the selected map we have
$$
 \Delta z=O(s^4),\qquad \Delta s=B(z)s^{r+1}+O(s^{r+2}),\quad B\not\equiv0.
$$
Two basic real-independent $P$ maps have $\Delta z=P s^2+O(s^4)$ and $\Delta s=O(s^r)$, allowing for the earlier term in the last case. Choose a center $z_*$ with $B_*\ne0$, $B_*=B(z_*)$, and restrict to $|B/B_*-1|<1/4$. Starting at the center with $J=-s^{-r}/(rB_*)$ large positive, iterate the selected map in blocks of $\lfloor |s|^{-2}\rfloor$ applications, using the parameter at the beginning of each block. Each step increases $J$ by $B/B_*+O(s)$; along a block the relative change of $s$ is $O(|s|^{r-2})$, and the $z$ change is $O(|s|^2)$. After each block reset $z$ to within $A|s|^2$ of the center in a bounded number of signed basic steps by [AP-DISK, §3](AP-DISK.md). These cost $O(|s|^{-1})$ in $J$, negligible compared with the block gain. Thus $\operatorname{Re}J$ grows without bound and $s\to0$ in a local orbit, impossible.

The equation is now autonomous. In (6) $s$ is unchanged and $z$ is translated by $s^2P_\Gamma(s)$ with $P_\Gamma(s)$ analytic, $P_\Gamma(0)=P$. Take two other cycles with real-independent limiting periods. For small positive $s$, the real coordinates of $P_\Gamma(s)$ in the moving basis of their periods must be rational: otherwise, repeatedly using $\Gamma$ and correcting by a bounded number of basic cycles at each stage to stay in a centered fundamental parallelogram would give an infinite local orbit. The basis stays nondegenerate, so the corrections are uniformly bounded and all time excursions cost $O(|s|^2)$. These rational coordinates are continuous in $s$, hence constant. For $P=0$ both tend to zero, so $P_\Gamma(s)=0$ identically. This proves (8) in the remaining case.

## 5. Four horizontal periods

Compare (1) with the equation having the same $a,c,\kappa$ but satisfying (2). Its maps for $P=0$ are also identities by (8), since that equation has AP. For the first nonzero entry down the following table the leading difference in $X_{\rm end}$ between (1) and the comparison is
$$
 \begin{array}{c|c}
 b&- b\,s^3 J_3/3\\
 d&- d\,s^5 J_1\\
 \ell&\ell\,s^7 J_{-1}\\
 \sigma&\kappa\sigma\,s^9 J_{-3}.
 \end{array}
 \tag{11}
$$

To verify the calculation, denote the indicated exponent by $\nu$. In $V^2$ in (5), at fixed $K$ and $X$, the first difference from comparison is respectively
$$
 s^\nu\left(\tfrac23 b U^3,\quad 2dU,\quad -2\ell/U,\quad -2\kappa\sigma/U^3\right)
$$
with the appropriate entry taken and coefficients evaluated at the initial time $z$. At fixed $f$ instead of $K$ on the base chart the extra difference from the correction in (4) is of higher order, since $b'$ appears only at order five and is zero in the last three cases. The explicit differences in the $dK$ coefficients start at order at least $\nu+2$. Consequently the transported energy variables agree through order $\nu$: at the first possible differing order their limiting differential equation is $dK=0$, with no inhomogeneous term there. The limiting equation for $dX$ is independent of $X$, so at order $\nu$ its difference is just $-1/2$ times the indicated $V^2$ coefficient times $dU/V_0^3$. These comparisons are Taylor comparisons of regular path systems. On the base chart they hold first off $w=0$ and extend by analyticity of the regularized system; the resulting time differentials themselves are regular at the base. Integration proves (11).

Every $J$ in (11) is nonzero on some cycle with $P=0$ by (7) and the cycles described there. Since $s^2 X_{\rm end}$ is the time shift, (11) contradicts (8) at any point where the first surviving coefficient is nonzero. This proves (2) and the theorem. $\square$
