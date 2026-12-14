# Superlinear rational accelerations: removing the logarithmic obstructions

Research draft. We use pointwise finite branching as in [Halburd, Definition 1.1](https://arxiv.org/pdf/2502.15103v1#page=3), with no uniformity over the initial data. Compare the resonance and continuation hypotheses in [Filipuk–Halburd](https://arxiv.org/abs/0804.2859) and the polynomial proof in [AP-GLOBAL](AP-GLOBAL.md). This note works directly with the rational acceleration. It does not transfer finite branching to a limiting equation.

## 1. Setup and result

In a complex disk consider
$$
 y''=P(z,y)+\sum_{i=1}^N\sum_{\lambda=1}^{L_i}
                k_{i\lambda}(z)(y-\sigma_i(z))^{-\lambda},
 \qquad
 P(z,y)=L y^n+\sum_{j=0}^{n-2}a_j(z)y^j .
 \tag{1}
$$
Here $n\ge2$, $L\ne0$ constant, all coefficient functions and pole positions are analytic, the positions are pairwise distinct throughout and $k_{iL_i}$ never vanishes. AP means that for each regular solution germ at each base time only finitely many values are obtained by continuation around loops in the disk.

**Proposition.** Under AP:

* Each $k_{i1}$ is zero. In particular $L_i\ge2$ for every finite pole.
* The simple inverse-chart residues defined below at infinity and at each finite pole vanish identically, for each sign. In particular at a pole of order three $k_{i3}$ is constant.
* Every solution is algebroid on the disk, with all finite-length obstructions described by the regular power charts below.

The point of the proof is that a nonzero residue produces an energy increment while changing time extremely little. Conjugation by two ordinary period cycles then controls the time error **without assuming** finite-sheetedness on compact subsets. The condition $n\ge2$ is essential to this method.

Write
$$
 g=\gcd(2,n-1),\quad p=2/g,\quad e=(n-1)/g,\quad
 m=p+e,\quad D=2m=p(n+1),\quad C=2L/(n+1).
$$
Use $v=y'$, $\Pi=2\int_0^y P(z,t)\,dt$, $W_i=y-\sigma_i$ and
$$
 Q=\Pi+\sum_{i,\lambda\ge2} \frac{2k_{i\lambda}}{1-\lambda}W_i^{1-\lambda},
 \qquad E=v^2-Q,\qquad
 E'=-Q_z+2v\sum_i k_{i1}/W_i ,
 \tag{2}
$$
with partial derivative at fixed $y$ and the sum in $Q$ over all poles and $\lambda\ge2$.

## 2. Steering a sequence of actual continuations

Fix an interior time $z_*$ and a small neighborhood with compact closure. Take a fixed real $y_*>0$ larger than ten times $1+\max_i|\sigma_i|$ there. On the regular section $y=y_*$ parametrize the starting data by time $z$ and
$$
 E=s^{-D},\qquad v=s^{-m}(1+O(s^D)).
$$
All returns below use the nearby root of the parameter, on the indicated velocity sheet. We work on small sectors about any prescribed direction of $s$. Sectorial estimates are locally uniform in time and valid on closed smaller sectors. The paths described by scaled coordinates define holomorphic maps there: locally a small change of data permits the same path in the independent phase coordinate, up to short variable endpoint arcs, and small deformations preserve the transport by analytic ODE uniqueness. In particular the use of radial connectors below does not mean that their parametrizations have to depend holomorphically on the data.

First, the section admits basic maps and their inverses with
$$
 T:\quad z'=z+s^e P_\Gamma+o(s^e),\qquad
 s'=s+O(s^{e+2p+1}),
 \tag{3}
$$
where $P_\Gamma$ ranges over two real-independent periods and their integer multiples. To see this put
$$
 U=s^py,\quad V=s^m v,\quad {\rm time}=z+s^e X,\quad K=s^D E
$$
with $s$ fixed for this transport. The limiting curve and time form are
$$
 V_0^2=1+C U^{n+1},\qquad \omega=dU/V_0.
$$
The form is nonzero holomorphic on the compact smooth model; two real-independent periods exist since otherwise after rotation the imaginary part of a primitive would be harmonic and single-valued. Use closed cycles avoiding infinity, $U=0$ and $V_0=0$, joined to the initial section by connectors from $U=s^p y_*$ and back on the same sheet. Near zero take a radial segment and a circular arc to a fixed small scaled point. On this collar $|U|\ge |s|^p y_*$ and $|W_i|\gtrsim |U|/|s|^p$. There and on the cycles,
$$
 dX=dU/V,\quad V^2=K+s^D Q,\quad
 dK=-s^{D+e}Q_z\,dX+2s^D\sum_i k_{i1}\frac{dU}{U-s^p\sigma_i}.
$$
The first term in $dK$ integrates absolutely to $O(|s|^{e+2p})$ since the polynomial part of $Q_z$ has degree at most $n-1$. The second costs $O(|s|^D(1+|\log|s||))$, of smaller order. These estimates bootstrap from $K=1$ since the chosen lift of $V_0$ stays away from zero, and give (3) by uniform convergence of the time integrand and cancellation of the connectors at leading order. Fixed repetitions have the same estimates. For each direction one can take the connectors in a fixed angular sector, so (3) also gives differentiated estimates by Cauchy's inequality, with a factor $O(1/|s|)$ for an $s$ derivative.

**Steering lemma.** Under AP there cannot be a sectorially holomorphic return $B$ of the same regular section, available near each direction of $s$, whose time paths stay local and for which
$$
 \Delta z=A(z,s)s^{D+e},\quad A=O(1),\qquad
 \Delta E=B_0(z)+o(1),\quad B_0(z_*)\ne0.
 \tag{4}
$$
Here $B_0$ is analytic and the same leading energy increment can be used in each direction.

Indeed $\Delta s=(b(z)+o(1))s^{D+1}$ with $b=-B_0/D$. Choose a direction with $-s^{-D}/(D b_*)$ positive, $b_*=b(z_*)$. On a small sector about it consider $T^{-1}BT$, applying $T$ first. Its changes satisfy
$$
 \Delta s=(b(z)+o(1))s^{D+1},\qquad
 \Delta z=(A(z,s)-e P_\Gamma b(z)+o(1))s^{D+e}.
 \tag{5}
$$
In fact $A(T(z,s))=A(z,s)+o(1)$ by the sectorial derivative bounds $A_z=O(1)$, $A_s=O(1/|s|)$. The derivative of the time component of $T^{-1}$ in the second variable is $-eP_\Gamma s^{e-1}+o(s^{e-1})$, and the other derivatives follow likewise from (3). Integrating those derivatives across the small displacement in (4) gives (5).

Put
$$
 J=-s^{-D}/(D b_*),\qquad X_*=(z_*-z)/s^e .
$$
Choose a small nonzero $\chi$ in the direction of $s^p y_*$ on the central ray, and require $X_*$ in a small closed disk about $\chi$ of radius less than $|\chi|/10$. Then $z\to z_*$ as $s\to0$. A step (5) gives
$$
 \Delta J=1+o(1),\qquad
 \Delta X_*=s^D\big(-A+eP_\Gamma b-e b X_*+o(1)\big).
$$
Choose as $P_\Gamma$ either sign of a sufficiently large fixed multiple of one of the two independent periods. Whatever the direction of $s^D$, some choice makes the projection of the change toward $\chi$ at least $c|s|^D$ when $X_*$ is in the outer half of this disk by radius, because the other terms are bounded. Squaring the distance then keeps $X_*$ in the disk. In the inner half any step is small enough. Start with $X_*=\chi$ and $J$ large positive. The estimates keep $J$ in a narrow cone about the positive axis and its real part tends to infinity, so $s$ remains on the chosen sector and tends to zero. All intermediate excursions of the fixed words stay local.

After any number of steps one can close in time to the **same** $z_*$ by $X=tX_*$, $0\le t\le1$, using again the scaled system above. The values there have unbounded modulus. In detail, $dU/dX=V$ stays close to $1$ when $|\chi|$ and $|s|$ are small: as long as this holds the projected motion points outwards, with $|U|\ge |s|^p y_*$ and $|U|\gtrsim |s|^p y_*+t|\chi|$ by the choice of sector. The same bounds on $dK$ as in (3) and $V^2=K+C U^{n+1}+o(1)$ then maintain the closeness by continuity. At the end $|y|\gtrsim |s|^{-p}|\chi|$. All end germs are continuations of the same starting solution; reversing the first closing path identifies them as returns at $z_*$. This contradicts AP and proves the lemma.

In particular take a fixed bounded loop in the physical $y$ coordinate based at $y_*$ winding once around a single pole position and avoiding all the others. The time change is $O(s^{3m})$: on this path $E-E_{\rm initial}=O(1)$ by (2), so $d\,{\rm time}=(s^m+O(s^{3m}))dy$ and the leading integral vanishes. The energy change tends to $4\pi i k_{i1}(z)$ by (2). Since $3m>D+e$, this is (4) if that coefficient is nonzero. Hence all $k_{i1}=0$.

## 3. The inverse charts

With the simple coefficients removed, both types of singularity admit the following common calculation. We use a local variable $u$, an energy $H$, integers $b_0,e_0>0$, $D_0=2b_0$ and a nonzero constant $c_0$ so that
$$
 \eta^2=S(u,z)+u^{D_0} H,\qquad
 z_u=c_0 u^{e_0-1}/\eta,\qquad
 H_u=-c_0 u^{e_0-1-D_0} S_z/\eta .
 \tag{6}
$$
Here $S$ is analytic with $S(0,z)\ne0$.

* At infinity take $y=u^{-p},\ \eta=u^m v,\ H=E,\ b_0=m,\ e_0=e,\ c_0=-p,\ S=u^DQ$. Then $S_z=O(u^{2p})$.
* At a pole of order $L_0\ge2$ use $W=y-\sigma(z)$ and
$$
 p_0=2/\gcd(2,L_0+1),\quad e_0=p_0(L_0+1)/2,\quad b_0=e_0-p_0,\quad
 W=u^{p_0},\qquad \eta=u^{b_0}(v-\sigma'),\qquad c_0=p_0.
$$
Write $W''=R(z,W)$, including the $-\sigma''$ term, and take a local meromorphic primitive $Q_0$ of $2R$ in $W$ with zero constant term. It exists since there is no simple pole. Take $H=(v-\sigma')^2-Q_0$ and $S=u^{D_0}Q_0(z,u^{p_0})$.

Fix a sign branch $\eta_0=\sqrt S$ near zero. In (6) with $1/\eta$ replaced by $1/\eta_0$, cancel all powers below $-1$ of $H_u$ by adding the partial $u$ derivative of a Laurent polynomial $P_-$ in negative powers only. At infinity $P_-=O(u^{-e_0})$, and at a finite pole it uses at most powers $u^{-j}$ for $1\le j\le D_0-e_0$ (none if the range is empty). Put $F=H+P_-$. Substitution in (6) gives
$$
 F_u=R_*(z)/u+\text{regular analytic terms in }(u,z,F)
 \tag{7}
$$
near $u=0$ for bounded $F$. Indeed the cost of replacing the reciprocal by $1/\eta$ in the first calculation includes a factor $u^{D_0}(F-P_-)$ and is regular, using the improved $S_z$ at infinity. The $P_{-,z}z_u$ term starts at worst at $-1$, and is regular at finite poles. We call $R_*$ the inverse-chart residue. When $p$ or $p_0$ is two the equivalent sign choices are interchanged by $u\mapsto-u$, giving the same residue. In particular at a cubic pole $D_0=e_0=2$, $S(0,z)=-k_{i3}$, and $R_*=k_{i3}'/\eta_0(0,z)$.

## 4. Transporting a residue to the regular section

Suppose $R_*(z_*)\ne0$. At infinity use $\tau=s$; at a finite pole use a sectorial choice $\tau^{b_0}=s^m$. Thus $\tau^{D_0}=s^D$. Near the chart set
$$
 u=\tau w,\quad {\rm time}=z_{\rm in}+\tau^{e_0}X,\quad f=\tau^{D_0}F .
$$
The system has
$$
 X_w=c_0 w^{e_0-1}/\eta,\qquad
 \eta^2=S(\tau w,{\rm time})+w^{D_0} f-(\tau w)^{D_0}P_-(\tau w,{\rm time}),
 \qquad
 f_w=\tau^{D_0}R_*({\rm time})/w+\text{regular terms}.
 \tag{8}
$$
The latter terms are analytic also in $\tau$ for $w$ small, $f$ near one, and vanish at $\tau=0$. To verify this, the uncorrected $H_u$ contribution to $f_w$ is $-c_0\tau^{e_0} w^{e_0-1-D_0} S_z/\eta$. All powers of $\tau$ in the correction are positive since the pole order of $P_-$ is strictly less than $D_0$. The finitely many negative coefficients in $w$ therefore cancel as in (7), except for the displayed residue.

On a fixed small positive circuit of $w=0$ starting near energy one, (8) gives
$$
 \Delta f=\tau^{D_0}\big(2\pi i R_*(z)+o(1)\big),\qquad
 \Delta X=O(\tau^{D_0}),
 \tag{9}
$$
when the entering time tends to $z$. Indeed the regular system with the pole term removed has trivial return on a sufficiently small disk. The difference first arises at order $D_0$ in the parameter by analytic dependence along the circle; at that order the inhomogeneous variation has $f$ equation just $d(\delta f)/dw=R_*(z)/w$ since the limiting $f$ equation is zero. This calculation does not require bounded **unscaled** energy along a logarithmic trajectory.

At infinity, join the regular section of §2 to this circle by its scaled collar and a fixed path on $V_0^2=1+C U^{n+1}$, staying clear of the forbidden points except for the chart at the end. The desired sign is accessible by connectedness, using paths avoiding the zeros of $V_0$. The reverse transport of (9) gives $\Delta K=s^D(2\pi i R_*(z)+o(1))$ and $\Delta z=O(s^{D+e})$. Here and below the scaling is held fixed for taking the differences. To see the derivative bounds explicitly, in scaled time and energy the maps along fixed outer paths and the collar have uniformly bounded derivatives and converge with their first derivatives to the unperturbed transports, whose energy coordinate is unchanged. This follows by the same estimates as in §2 for data in a fixed small complex neighborhood of the initial scaled time and energy, and Cauchy's inequality. In changing from $K$ to $f$ at a fixed nonzero $w$ the correction also tends to zero with its derivatives. The reverse transport follows the reversed phase paths, not the reversed time path.

For the finite pole we detail the additional matching. Write
$$
 r=s^m,\qquad \alpha=2/(L_0-1),\qquad \tau^{p_0}=r^\alpha .
$$
First transport from $y_*$ to a small fixed $W=\rho>0$ along a bounded path in the regular region, avoiding the other poles. At this section
$$
 H=E-2\sigma' v+O(1)
$$
with regular coefficients (the difference after the velocity term involves only local potentials and time). Thus $r^2H=1+o(1)$. In coordinates of physical time and scaled energy, transports on bounded regular phase paths have upper-right derivative $O(r)$, lower-left $o(1)$ and diagonal $1+o(1)$: the time integrand has size $O(r)$ with that derivative bound, and the energy integrand in the $y$ coordinate is $O(r^3)$ after scaling, since the simple coefficients vanish. At the endpoint the change to $W$ is regular as $v$ is large; equivalently use the moving $W$ coordinate on the last segment. The energy change of coordinates above has scaled size and derivatives $O(r)$.

Next use the collar $R|r|^\alpha\le|W|\le\rho$ with $R$ fixed large, going by a radial segment and an arc to $W=r^\alpha R$. In terms of $K_0=r^2H$, the equations are
$$
 \frac{d\,{\rm time}}{dW}=\frac{r}{\sqrt{K_0+r^2 Q_0}},\qquad
 \frac{dK_0}{dW}=-r^2 (Q_0)_z\,\frac{d\,{\rm time}}{dW}.
$$
The square root stays near one, since $r^2 Q_0$ is uniformly small for large $R$, and the change in $K_0$ is
$$
 O\left(|r|^3\int_{\rm collar}|W|^{1-L_0}|dW|\right)=o(1).
 \tag{10}
$$
Indeed the integral costs $O(1+|\log|r||+|r|^{-\alpha(L_0-2)})$. The time change is $O(r)$, and again these bounds hold for incoming time and scaled energy on fixed small neighborhoods, giving the same derivative estimates as in the preceding paragraph in both directions.

In the inner scale $W=r^\alpha x$, $V=r(v-\sigma')$ the limiting curve is
$$
 V^2=1-\frac{2 k_{iL_0}(z)}{L_0-1}x^{1-L_0},\qquad dX=dx/V.
 \tag{11}
$$
Join the section at $x=R$ to the small circle of (9) by a fixed regular path on this curve, using $x=w^{p_0}$ near the chart. The curve is connected because the right side has simple roots; the desired sign can be reached while avoiding the zeros of $V$ and avoiding $x=0,\infty$ along the connecting arcs. On the fixed arcs $K_0$ tends to the constant energy coordinate, and the change from $K_0$ to $f$ at fixed $w\ne0$ tends to zero. Thus reversing this last transport gives
$$
 \Delta K_0=r^2(2\pi i R_*(z)+o(1)),\qquad
 \Delta{\rm time}=O(r^2\tau^{e_0}) .
$$
Here $\tau^{e_0}=r^{1+\alpha}$, so reversal through the two longer legs using their derivative estimates gives
$$
 \Delta E=2\pi i R_*(z)+o(1),\qquad
 \Delta z=O(r^3)=O(s^{D+e}).
$$
All joining paths can be selected locally in the initial data, the same leading increment being obtained on any sector by choosing the specified sign. In particular the returns in both the finite and infinite cases satisfy (4), which is impossible. This proves all the residue assertions.

## 5. Finite sheets

We explain the extension of the growth argument of [AP-GLOBAL, §5](AP-GLOBAL.md). With $R_*=0$, add to $P_-$ a polynomial in $u$ with powers $1,\ldots,e_0-1$ cancelling the terms of degrees $0,\ldots,e_0-2$ in $F_u$ at $F=0$. Its partial $z$ derivative times $z_u$ and its effect on the reciprocal square root do not affect these degrees. Dependence on $F$ in the reciprocal has a factor $u^{D_0}$, so the new energy in each sign neighborhood satisfies
$$
 |F_u|\le C_2|u|^{e_0-1}(1+|F|),\qquad
 |dF|\le C_3(1+|F|)|dz|.
$$
For example the factor in the first bound from the $H_u$ term is exactly $|u|^{e_0-1}$ before any extra gain from $S_z$. The sign neighborhoods are taken where the reciprocal is uniformly regular near the limiting square-root sign.

At a finite pole the full correction is $O(|u|^{e_0-D_0})$, including the order-two pole where $e_0-D_0=1$. Cut it off in $\eta$ outside small sign neighborhoods. On the transition $|H|\gtrsim |u|^{-D_0}$ and $|d\eta/dz|=O(|u|^{-e_0})$, by (6) or the original equation. The derivative cost is thus $O(|u|^{-D_0})$, including the derivative of the correction itself using $du/dz=O(|u|^{1-e_0})$ for bounded $\eta$. Off the sign neighborhoods $|H|\gtrsim |u|^{-D_0}$ absorbs the raw energy derivative. Interpolate to $E$ on a fixed annulus in $W$; the difference is $O(1+|v|)$, so the time derivative of a smooth cutoff there costs at most $O(1+|v|^2)$ after multiplication by this difference. The interpolated energy there is $v^2+O(1+|v|)$. At infinity exactly the cutoffs of AP-GLOBAL apply: the correction is $O(|u|^{-e})$, and $2e<D$. For sign charts with a double choice of $u$ one may always choose the root giving the prescribed sign; the corrections agree under the joint sign change by (6) and the coefficient construction. The estimates are local uniformly over compact time sets, with disjoint small neighborhoods of the separated poles.

The patched energy is bounded along finite-length paths by Gronwall. If continuation fails at an interior endpoint, the phase must approach infinity or a finite pole, since elsewhere bounded energy gives bounded velocity and uniform regular existence. It must eventually be in a single such region, with bounded chart energy and a limiting sign. The regular system extends over $u=0$ by uniform analytic existence from sufficiently late data, and the time projection has order $e_0$ by (6). Thus all these obstructions have convergent power-chart expansions. Finally the countability and continuation argument of AP-GLOBAL §5 applies: reachable projected obstructions are countable, off them a common segment separates any countable family of distinct germs at a generic point and AP forces finiteness, and approaching exceptional points on segments gives finitely many regular or Puiseux charts there. This proves the proposition. $\square$
