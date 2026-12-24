# Classification on a disk for superlinear rational accelerations

Research draft. This is a result for **all** local solutions with pointwise finite branching. It differs from the [one-solution result](RATIONAL.md), which has global growth and algebraic-independence hypotheses. Compare [Halburd, arXiv:2502.15103v1, Definition 1.1 and Theorems 4.2–4.4](https://arxiv.org/pdf/2502.15103v1#page=19), especially the classification question on pp. 24–26. We use the normalized polynomial part and the pole/residue analysis below, **not** a general inverse-power exclusion by passage to a scaling limit. The restriction to growth of degree at least two at infinity matters.

## 1. Statement and ingredients

Consider on a disk
$$
 y''=P(z,y)+\sum_{i=1}^N\sum_{\lambda=1}^{L_i}
                  k_{i\lambda}(z)(y-\sigma_i(z))^{-\lambda},
 \qquad P(z,y)=L y^n+\sum_{j=0}^{n-2}a_j(z)y^j
 \tag{1}
$$
where $n\ge2$, $L\ne0$ constant, and the coefficient functions and pole positions are analytic. The positions are pairwise distinct and the top polar coefficients are nonzero throughout. AP means that for each regular solution germ at each base time, only finitely many values are obtained on analytic continuation around closed paths in the disk. There is no bound assumed uniform across solutions.

**Theorem.** After normalizing the constant leading coefficient by a constant scaling of $y$, AP holds precisely for the following right sides, where $a$ is affine and $\gamma,\kappa$ are constants:
$$
 \begin{array}{ll}
 n=2:& 6y^2+a,\\
 n=3:& 2y^3+ay+\gamma+\kappa/y^3,\qquad \gamma\kappa=0,\\
 n=5:& \tfrac34 y^5+a y^3+(a^2/4+\gamma)y+\kappa/y^3 .
 \end{array}
 \tag{2}
$$
In particular if a pole occurs it is unique and is at zero in these coordinates. Sufficiency follows from the classical Painlevé properties and elliptic limits in [AP-GLOBAL](AP-GLOBAL.md), [AP-LOWER-INVERSE](AP-LOWER-INVERSE.md) and [AP-QUINTIC-INVERSE](AP-QUINTIC-INVERSE.md). For an initially nonconstant, nowhere-zero leading coefficient and a term at degree $n-1$, use the change of variables of [AP-DISK, §1](AP-DISK.md). It also transforms the proper rational part into a proper rational part. The necessity is local and the coefficient identities extend on the disk; the classified solutions pull back by the analytic time map without requiring it to be globally injective.

The case $N=0$ is AP-DISK. Suppose $N\ge1$ and AP holds. We use the [residue and continuation proposition](AP-RESIDUES.md) with its notation. In particular
$$
 p=2/\gcd(2,n-1),\quad e=p(n-1)/2,\quad
 m=p+e,\quad D=2m=p(n+1),\quad C=2L/(n+1).
$$
All $k_{i1}=0$, all $L_i\ge2$, and $k_{i3}$ is constant whenever $L_i=3$. Every continued solution has finitely many regular or Puiseux germs locally and is algebroid on the disk. On the high-energy sections used below this gives finite local orbits, since intersections over compact time sets with any fixed section $y=y_*$ or $y-\sigma_i=\rho$ are finite unless the solution stays on the section identically (excluded by large velocity). The same holds for infinity data by the regular power chart. Joins at infinity represent actual continuations by small detours in that chart.

We first give the local finite-pole calculations. We then distinguish varying and constant polynomial parts. In the varying case it is essential to justify analyticity of the inner-period words at high energy; in the constant case we use only uniform estimates on angular sectors.

## 2. Calculations at a finite pole

Fix a pole, suppress its index and put $W=y-\sigma$, $l=L_i$, $k_\lambda=k_{i\lambda}$. Define
$$
 \Pi(z,y)=2\int_0^yP(z,t)\,dt,\qquad
 A(z,y)=\Pi(z,y)+
 \sum_{h\ne i,\lambda\ge2}
       \frac{2k_{h\lambda}(z)}{1-\lambda}(y-\sigma_h(z))^{1-\lambda},
 \qquad A_0(z)=A(z,\sigma(z)).
$$
Here $A$ is regular near this pole. Write $v=y'$, $v_W=v-\sigma'$ and use
$$
 \begin{aligned}
 E&=v^2-A(z,y)-\sum_{\lambda\ge2}\frac{2k_\lambda}{1-\lambda}W^{1-\lambda},\\
 H&=v_W^2-Q_0,\qquad
 Q_0=\sum_{\lambda\ge2}\frac{2k_\lambda}{1-\lambda}W^{1-\lambda}
        + A(z,W+\sigma)-A_0-2\sigma''W .
 \end{aligned}
$$
Thus $H'=-(Q_0)_z$ at fixed $W$ and
$$
 E=H+2\sigma'v_W+(\sigma')^2-A_0-2\sigma'' W .
 \tag{3}
$$
On a small fixed section $W=\rho>0$ use $H=r^{-2}$ initially with $v_W=r^{-1}+O(r)$. Equivalently $E=s^{-D}$, $r=s^m(1+O(s^m))$.

### 2.1. The fixed annulus and cubic poles

The return around the fixed circle $|W|=\rho$ has
$$
 \Delta z=O(r^3),\qquad \Delta H=O(r),\qquad \Delta E=O(r).
 \tag{4}
$$
Indeed $dz=dW/v_W$, $dH=-(Q_0)_z dz$ and the leading time integrand $r\,dW$ has zero integral. This is an analytic return in $r$ at zero by expanding with $H-r^{-2}$ as the bounded energy variable.

For $l=3$ write $\kappa=k_3\ne0$, $\ell=k_2$, and
$$
 W''=\kappa W^{-3}+\ell W^{-2}+\sum_{j\ge0}c_j(z)W^j,\qquad c_{-2}=\ell.
$$
In particular $c_0=A_y(z,\sigma)/2-\sigma''$. If $j$ is the first even index with $c_j\not\equiv0$, put $q=j+5$. By [AP-LOWER-INVERSE, §3](AP-LOWER-INVERSE.md),
$$
 \Delta z=L_j c_j r^q+O(r^{q+1}),\qquad
 \Delta H=M_j c_j' r^{q-2}+O(r^{q-1}),\qquad
 c_j\ {\rm constant}\ \Longrightarrow\ \Delta H=O(r^q),
 \tag{5}
$$
where $L_j,M_j\ne0$. If $j=-2$ and $\ell$ is constant, then
$$
 L_{-2}=2\pi i,\qquad \Delta H=-2\pi i\kappa c_0' r^3+O(r^4).
 \tag{6}
$$
That calculation is local in $W$ and works verbatim for the analytic remainder here. In detail, on the inner circle $W=r x$ of fixed large $|x|$, the analytic series and their first time derivatives converge normally in a neighborhood of $r=0$, and terms of index $i$ enter the squared scaled velocity at order $i+3$ and the scaled energy differential at order $i+5$. The comparison using only odd terms is still a regular analytic system for $x^2$ and the scaled energy on every fixed bounded set for small $r$. The radial estimates use only bounded analytic remainders on a smaller fixed disk, and the same Laurent coefficient calculation gives the nonzero constants for every even $j$. This explains why no degree cutoff on $j$ is needed.

### 2.2. Periods for $l\ne3$

Put
$$
 \alpha=2/(l-1),\qquad q=1+\alpha,\qquad W=r^\alpha x,\qquad
 {\rm time}=z+r^q X,\qquad V=r v_W,\qquad K=r^2H .
$$
Work first on sectors with chosen fractional powers. The limiting curve and time form are
$$
 V_0^2=1-\frac{2 k_l(z)}{l-1}x^{1-l},\qquad \nu=dx/V_0.
$$
For cycles based at a fixed large $x=R$, away from $0,\infty$ and the zeros of $V_0$, put
$$
 T=\oint \nu,\qquad Q_\lambda=\oint x^{1-\lambda}\nu\quad (2\le\lambda\le l).
$$
We may use cycles locally transported with $z$. The period $T$ is not identically zero on cycles, nor is any $Q_\lambda$. For $t=1/x$ the curve is $V_0^2=1+C_0 t^{l-1}$, $C_0\ne0$, and these forms are respectively $-t^{-2}dt/V_0$ and $-t^{\lambda-3}dt/V_0$. The latter has nonzero residues at $t=0$ when $\lambda=2$. For $\lambda\ge3$ it cannot have a meromorphic primitive: the odd part would have form $V_0 B(t)$ with $B$ polynomial, and $V_0\,d(V_0 B)/dt$ has degree at least $l-2$. For $T$, if $l=2$ there is a nonzero residue at $t=0$. If $l\ge4$, an odd primitive $V_0 B(t)$ would have at worst simple poles above $t=0$ and no others. Then $B$ is polynomial plus a multiple of $1/t$ (a pole of $B$ at any finite branch point would give a pole of $V_0 B$). Regularity at infinity forces $B=0$ since $l-1\ge3$. These arguments use that zero periods on the punctured curve give a single-valued primitive, meromorphic at the punctures by the residue condition. Finally, when $\lambda=(l+1)/2$ is integral the periods $T,Q_\lambda$ are independent over $\mathbb C$: their characters under primitive $(l-1)$st-root rotation of $t$ are distinct.

Transport from $W=\rho$ down to $W=r^\alpha R$, follow such a cycle and return by the reverse connector. Then
$$
 \Delta z=r^q(T+o(1)),\qquad \Delta H=O(r^{q-2}).
 \tag{7}
$$
If $\lambda$ is the largest index with nonconstant $k_\lambda$, then more precisely
$$
 \Delta H=r^{q-2+\delta}
      \left(\frac{2k_\lambda'}{\lambda-1}Q_\lambda+o(1)\right),
 \qquad \delta=\alpha(l-\lambda)<2 .
 \tag{8}
$$
If all $k_\lambda$ are constant then $\Delta H=o(r^q)$.

Here are the estimates for (7)–(8). On the connector $R|r|^\alpha\le |W|\le\rho$ use a radial segment and an arc, as in [AP-RESIDUES, §4](AP-RESIDUES.md). The time variation is $O(r)$ and the change in $K$ is $O(r^3 J_\lambda)$ with
$$
 J_\lambda=1+|\log|r||+|r|^{-\alpha(\lambda-2)}
$$
when the largest varying pole coefficient has index $\lambda$; use $J=1$ when all are constant. This follows from $K_W=-r^2 (Q_0)_z\,dz/dW$ and $dz/dW=O(r)$, since $(Q_0)_z=O(|W|^{1-\lambda})$ or $O(W)$ respectively. These estimates are uniform for initial time and $K$ in small fixed neighborhoods, so the time and energy **changes** have derivatives in these variables bounded by the same respective estimates. At inner entry $K=1+o(1)$. On the fixed inner cycle use $dX=dx/V$ and $dK=-r^{q+2}(Q_0)_z dX$. The time form tends to $\nu$, and the first possible contribution from the varying pole coefficient in $dH$ is exactly (8); regular terms give $O(r^{q+\alpha})$. On reversing the connector, the effect of $\Delta K=O(r^q)$ on time is $O(r^{q+1})$, and the effect of $\Delta z=O(r^q)$ on $H$ is $O(r^{q+1}J_\lambda)$. This last quantity is $o(r^{q-2+\delta})$ since $\alpha(\lambda-2)+\delta=\alpha(l-2)<2$, or $o(r^q)$ for constant pole coefficients. This proves the estimates, with all small errors uniform on smaller time neighborhoods and closed sectors. The changes in $E$ then follow from (3).

## 3. A varying polynomial part

Use the regular infinity chart of AP-RESIDUES §3, with one sign fixed, initial corrected energy $F=s^{-D}$ and scaled phase
$$
 U=s^p y,\qquad V=s^m v,\qquad {\rm time}=z+s^e X,\qquad K=s^D E.
$$
The scaled energy correction uses the negative powers there; the chart is regular at its center. The limiting curve is $V_0^2=1+C U^{n+1}$ with time form $\omega=dU/V_0$. Take closed outer cycles based at the selected infinity avoiding both infinities otherwise, $U=0$ and $V_0=0$, and set
$$
 P_\Gamma=\oint_\Gamma\omega,\qquad Q_{\Gamma,j}=\oint_\Gamma U^{j+1}\omega.
$$
When a form has a pole at the base take the period by a small detour. If $j$ is the largest index with $a_j$ nonconstant, transport defines analytic germs on $(z,s)$ with
$$
 \Delta z=P_\Gamma s^e+O(s^{e+2p}),\qquad
 \Delta s=\frac{2 a_j'(z)}{D(j+1)} Q_{\Gamma,j}s^{e+p(n-j)+1}
                 +O(s^{e+p(n-j)+2}).
 \tag{9}
$$
To check this use $dX=dU/V$, $V^2=K+s^D Q$ in the notation of AP-RESIDUES (2), and $dK=-s^{D+e}Q_z dX$. Along the outer cycles proper rational terms in $s^D Q$ and its partial time derivative enter no earlier than $D+p$. At the infinity ends use $w=y^{-1/p}/s$ and $s^D F$ as in AP-RESIDUES (8), regular in $w$ and $s$. The first correction to the energy differential adds the exact differential of the leading negative-power correction there, so its integral uses the detoured period. The first possible energy term is of order $e+p(n-j)$: this follows also from $S_z=O(u^{p(n-j)})$ in that chart and the explicit correction by partial derivatives. The forbidden index $j+1=e/p$ cannot occur, as its residue term could not vanish; at $j=n-2$ one has $a_j''=0$ by the sign and parity argument of [AP-DISK, §1](AP-DISK.md), since all proper terms are regular at the residue orders. These observations give (9) by the energy root conversion.

For $j<n-2$ the pairs $(P_\Gamma,Q_{\Gamma,j})$ span $\mathbb C^2$ over $\mathbb R$ by [AP-DISK, §2](AP-DISK.md); cycles may be rebased using an outgoing and returning path, with detours as above. Thus [AP-DISK, §§3–4](AP-DISK.md) excludes this case: round real combinations with bounded horizontal period and arbitrarily large vertical coefficient in four prescribed directions, use one to decrease $|s|$, and reset the time coordinate with two basic periods. That argument needs only $e\ge1$ and the indicated orders, not identity linear parts.

Now $j=n-2$, and $Q_{\Gamma,j}$ is a nonzero fixed constant times $\overline{P_\Gamma}$ by the same character calculation. The maps in (9) preserve $s^{-D-1}dz\wedge ds$, since $v\,dz\wedge dv$ is preserved between fixed $y$ sections and equals $\tfrac12dz\wedge dF$ there; pass to the limit in the regular infinity chart. They are normalized as a family by the deck $(z,s)\mapsto(z,\zeta s)$, $\zeta^D=1$, which leaves the physical infinity data unchanged. We state a useful version of the group argument allowing additional maps.

### 3.1. An order lemma for enlarged return groups

Suppose a finite list of local analytic maps in $(z,t)$ fixes $t=0$ pointwise. Its generated pseudogroup has finite local orbits. The group of germs is normalized by deck rotation of $t$ of order $d_0$ and preserves $t^{-d_0-1}dz\wedge dt$. The basic maps satisfy
$$
 \Delta z=P_i t^h+O(t^{h+l_0}),\qquad
 \Delta t=c\overline{P_i}t^{h+l_0+1}+O(t^{h+l_0+2}),
 \quad d_0=2h+l_0,\quad h\ge1,\quad l_0>0,\quad c\ne0
 \tag{10}
$$
with constant periods spanning the real plane. Allow additional maps of order strictly greater than $d_0/2$, counting order $q$ by $\Delta z=O(t^q)$, $\Delta t=O(t^{q+1})$.

**Claim.** The group is abelian, and every map with zero leading horizontal period, including every additional map, is the identity.

Here are the details of the application of [AP-DISK, §§3,5–6](AP-DISK.md). Linear parts are unipotent. Finite orbits give solvability by [Ribón, Theorem 1(1)](https://arxiv.org/pdf/1509.01153#page=2). The $t$-adic log calculus applies for $h\ge1$. For the basic logs $X_i$ the two leading coefficients are as in (10), and $\partial_z(X_i)_z=h c\overline{P_i}t^{h+l_0}+O(t^{h+l_0+1})$ by the area form. The derived group has order strictly greater than $d_0/2$: basic brackets start at order at least $2h+l_0$ since the leading horizontal translations commute, and all brackets involving additional logs have order greater than $d_0/2$ too.

If the group is nonabelian, in its last nontrivial derived group the commuting logs have zero pairwise area contractions, since the contractions are constant and have strictly positive order. A vertical-leading word of order $q>h$ is impossible by the block argument in AP-DISK §3, using (10) to reset. Hence their common vertical/horizontal slope starts at order at least two, so by deck invariance at least $d_0+1$. For any such nonzero log $Y$ of order $q$, preservation of area then gives $Y_z=A t^q+O(t^{q+1})$ with constant $A\ne0$, $\partial_zY_z=O(t^{q+d_0})$. As in AP-DISK §5 the brackets $[X_i,Y]$ start horizontally with
$$
 (q-h)A c\overline{P_i}\,t^{q+h+l_0}.
$$
The corresponding commutator words in the last derived group give two independent horizontal resets, with vertical cost $O(|t|^{h+d_0+1})$ after a basic step. This is negligible compared with the decrease of size $\gtrsim |t|^{h+l_0+1}$ available by choosing a signed basic map. Iterating contradicts finite orbits.

The group is therefore abelian. Two basic logs for real-independent periods form an independent commuting frame by (10), so any log is a constant combination of them as in AP-DISK §6. If its horizontal period vanishes, either both coefficients are zero or its map has $\Delta z=O(t^{h+1})$ and $\Delta t=B t^{h+l_0+1}+O(t^{h+l_0+2})$ with constant $B\ne0$. The latter is impossible: take blocks of $\lfloor |t|^{-1}\rfloor$ steps, resetting $z$ within $O(|t|^h)$ in a bounded number of signed basic steps after each block. Each step increases the real part of $-t^{-(h+l_0)}/((h+l_0)B)$ by $1+o(1)$, while the basic reset costs $O(1)$ in this variable. Starting large positive, the real part grows unboundedly, and $t$ tends to zero in a local orbit. This proves the claim.

### 3.2. Passing from outer to inner words

First apply the claim to the outer maps alone, with $t=s$, $h=e$, $l_0=2p$, $d_0=D$, including the deck conjugates in the list. In particular a loop in a small scaled annulus around $U=0$, reached by a connector from infinity and followed by its reverse, is the identity at infinity. Its limiting period is zero.

This implies there is a **single-valued** analytic transport from the chosen infinity to the exterior regular section $y=y_*$ of AP-RESIDUES §2. We detail the continuation and subsequent use of this fact. Use a fixed connector in the limiting scaled phase from infinity to a small positive $U=\delta$ on the chosen regular sheet near $V_0=1$, then a radial segment and arc to $s^p y_*$. On sectors these give holomorphic transports. Their continuation as $s$ goes around zero changes the endpoint path by windings in the collar $|s|^p y_*\le |U|\le\delta$. All such paths used for a full turn, and their deformations with boundedly many windings, are regular by the estimates of AP-RESIDUES §2: $K=1+o(1)$, $V$ near one on the collar, and the time changes by $O(s^e)$. The time and energy at entry to this collar have the required estimates by the fixed outer transport. On overlaps, each extra winding can be moved out to $|U|=\delta$. It has trivial transport by the preceding identity, conjugating by the connector to infinity. More explicitly, paths used in this comparison are in the physical phase coordinate with the starting scale held fixed; the reverse connector at nearby data is the local inverse by uniqueness. Thus the identity of its conjugated section map makes a winding return to exactly the same intermediate data. The sectorial continuations consequently agree after one turn. At the regular section the coordinates $(z_1,s_1)$ with $E=s_1^{-D}$ satisfy $z_1=z+O(s^e),\ s_1=s(1+o(1))$, using the nearby parameter root. Boundedness removes $s=0$ and this transport is locally invertible there. A bounded connector in physical coordinates avoiding the other poles takes it further to $W_i=\rho$ at any one pole, with the same estimates and analyticity; one may use the moving phase coordinate on the last segment.

For each individual fixed circle in §2.1 conjugate its return back to infinity by this analytic transport. In the coordinates $(z,s)$ at the regular section the map has order at least $3m$ by (4). This lower bound is preserved by such conjugation, by the stated estimates and analyticity. Area preservation on returning to infinity follows either from transport on fixed $y$ sections or from the following general argument. The time-velocity-phase field $(1,v,y'')$ has zero divergence in $(z,y,v)$; contraction of the volume form with it is preserved on any transverse sections by the flow. On a fixed $y$ section this gives $v\,dz\wedge dv$ up to sign. In particular moving intermediate sections do not alter the return identity for the area form. Since $3m>D/2$ we may add the conjugated word and all its deck conjugates to (10); these represent actual continuations and still have finite local orbits. The claim forces **every individual fixed annulus return to be the identity**.

For $l=3$, (5) now rules out every even index $j$. For $l\ne3$ consider instead any inner cycle of §2.2 with $T\ne0$. The parameter $r$ at the fixed section satisfies $r=s^m(1+o(1))$ in terms of the initial infinity parameter and is holomorphic there, by (3) and the choice of the velocity sheet. Pass to $s=t^B$, $B=l-1$, so $r^\alpha$ and $r^q$ are single-valued. Use the analytic transport to the fixed section, the sectorial radial connector to the inner cycle, the cycle itself, and the reversed connectors. This gives a single-valued map on a punctured $t$ neighborhood: after one turn the inner paths return to the same scaled choices, and the radial connectors can differ only by windings in $R|r|^\alpha\le |W|\le\rho$. Such windings can be moved to the fixed circle by the uniform collar estimates of §2.2 and have trivial holonomy by the preceding paragraph. This also applies to the reverse connector at the nearby returned data, since the fixed-circle identity is an identity of germs on the section. On sectors the paths define holomorphic maps as before, using analytic dependence on regular phase paths (the square-root lift of the inner cycle continues near the fixed limiting lift). Hence the map is holomorphic off zero.

By (3), (7)–(8) its displacements on the fixed section satisfy $\Delta z=O(r^q)$, $\Delta E=O(r^{q-2})$, so the parameter change there is relatively $O(r^q)$. These orders persist on conjugating to infinity. Boundedness removes the puncture, and the lifted map has order at least $Bmq>BD/2$ in $(z,t)$, using the nearby parameter root. Apply the claim with $h=Be$, $l_0=2Bp$, $d_0=BD$. The lifted outer words still satisfy (10), with the vertical coefficient divided by $B$; the area form pulls back to a nonzero constant times $t^{-BD-1}dz\wedge dt$. Include the deck conjugates of the inner word. They have finite local orbits with the basic maps, since the lifts of a given nonzero physical parameter are finite and the paths stay inside the same compact time neighborhood. The claim forces this word to be the identity too, contradicting (7) on the fixed section. Thus only cubic poles are possible, and at each such pole the moving-frame acceleration is odd.

## 4. A constant polynomial part

Here $P=P(y)$. We do not assume the analytic extension of inner maps at zero used in §3. Instead we work directly at $W_i=\rho$ with the energy coordinate of §2. On basic outer cycles with real-independent limiting periods, based at this section, the signed steps satisfy
$$
 \Delta z=s^e(P_\Gamma+o(1)),\qquad
 \Delta E=o(s^e),\qquad \Delta s=o(s^{D+e+1}).
 \tag{11}
$$
Indeed connect first to $y_*$ by a bounded physical path away from all the poles, costing $O(|s|^m)$ in time and energy. Use the scaled outer paths of AP-RESIDUES §2, and return on reversed connectors. The raw energy derivative is bounded along these paths, and tends uniformly to zero away from any small scaled neighborhood of $U=0$, since only the proper rational terms vary. Inside scaled radius $\epsilon$ the chosen connectors have length $O(\epsilon)$ in $U$, hence time length $O(\epsilon |s|^e)$. This gives (11) uniformly in angular sectors. These maps reset a time deviation of size $O(|s|^e)$ to within $A|s|^e$ of the center in boundedly many steps by projection as in [AP-DISK, §3](AP-DISK.md).

We will use the following immediate consequence. Suppose a selected return has
$$
 \Delta z=O(|s|^h),\qquad
 \Delta s=s^{k+1}(B(z)+o(1)),\qquad h>e,\quad h\le k\le h+D .
 \tag{12}
$$
Here the powers may be fractional with a fixed choice on the sector. If $B(z_*)\ne0$ and this expansion is available around the direction giving $J=-s^{-k}/(k B(z_*))$ large positive, then (12) is impossible. Indeed start at $z_*$ and take blocks of $\lfloor |s|^{e-h}\rfloor$ steps. During one block $s$ changes relatively by $O(|s|^{k+e-h})$, $z$ changes by $O(|s|^e)$, and $J$ gains $1+o(1)$ per step. Reset by (11), costing $o(|s|^{D+e-k})$ in $J$, negligible even at $k=h+D$. Starting far enough out, $J$ stays in a narrow cone about the positive axis and its real part tends to infinity. The resulting infinite local orbit contradicts AP. The expansions below are available for any lifted argument of $s$, using radial connectors and arcs with bounded winding for each chosen sector. In particular one can first solve for the argument making $J$ positive on the logarithmic parameter cover and then work entirely in that sector.

### 4.1. Poles of order other than three

For $l\ne3$ let $q,\alpha,T$ be as in §2.2. By (3),
$$
 \partial_H E=1+O(r),\qquad \partial_z E=2\sigma''/r+O(1)
$$
at the fixed section in the variables $(z,H)$. In the second formula $v_W$ at fixed $H$ has partial time derivative $O(r)$. Thus in addition to $\Delta H$, the first possible energy term in $\Delta E$ is
$$
 2\sigma'' T\, r^{q-1}.
 \tag{13}
$$
These leading comparisons follow by integrating the derivatives along the displacement: $\Delta H/H=O(r^q)$ and $\Delta z=O(r^q)$.

If some $k_\lambda$ varies, take the largest such index and $\delta$ from (8). The term (8) has exponent $q-2+\delta$ in $\Delta E$, earlier than (13) if $\delta<1$. Choose a cycle with $Q_\lambda\ne0$ in that case. If $\delta>1$ and $\sigma''$ is not identically zero, (13) comes first and one uses $T\ne0$. If $\sigma''=0$, the partial time derivative in (3) is bounded, so (8) again comes first. If $\delta=1$, then $\lambda=(l+1)/2$, and independence of $T,Q_\lambda$ shows the sum cannot vanish on every cycle. In each case one has a nonzero leading energy term of order $r^{q-2+t}$ with $0\le t<2$. This gives (12) with $h=mq$, $k=h+mt$ by conversion from $E$ to $s$, a contradiction.

Hence all the pole coefficients at this pole are constant. Now $\Delta H=o(r^q)$, so (13) similarly forces $\sigma''=0$. With this and (3) the next term in $\Delta E$ is $-A_0' T r^q+o(r^q)$: the variation of $2\sigma'v_W$ is $o(r^q)$ by the derivative bounds. This is (12) at $k=h+D$ if $A_0'\not\equiv0$. Thus $A_0$ is constant.

### 4.2. Cubic poles

Call a cubic pole symmetric if the moving-frame acceleration is odd as a function of $W$. At a nonsymmetric cubic pole use the first even $j$ and $q$ of (5). If $c_j'\not\equiv0$, (3) and (5) give a leading term $M_j c_j' r^{q-2}$ in $\Delta E$. If $c_j$ is constant, the leading possible term is $2\sigma'' L_j c_j r^{q-1}$. As in §4.1 both are forbidden when nonzero by (12). Thus $c_j$ is constant, $\sigma''=0$ and $\ell$ is constant (zero if $j\ge0$). If $\ell=0$ we have $c_0$ constant, possibly zero. If $\ell\ne0$, (3), (6) give
$$
 \Delta E=-2\pi i(\kappa c_0'+\ell A_0')r^3+O(r^4).
$$
The endpoint $k=h+D$ of (12) now forces $\kappa c_0+\ell A_0$ constant. At a symmetric cubic pole $\kappa$ is constant by the residue result and $\ell=0$ by symmetry.

### 4.3. The centers and the autonomous obstruction

At a symmetric pole reflection about $\sigma_i(z)$ preserves the finite pole set for each $z$, because the odd germ identity extends as a rational identity. Consequently that center is the arithmetic mean of all centers, and there is at most one such pole. If it is the only pole, then the polynomial part in the moving coordinate must be odd after subtraction of $\sigma_i''$. This forces odd $n$ and $\sigma_i=0$ by the absent $y^{n-1}$ term. If there are several poles, all other centers are affine by §§4.1–4.2, so the possible symmetric center is affine as well.

Now each $A_0$ is $\Pi(\sigma_i)$ plus a rational function of $z$ bounded at infinity: every contribution from a different pole has constant numerator and a negative power of a nonzero affine difference. Likewise at a cubic pole $c_0$ is $P(\sigma_i)$ plus such a bounded-at-infinity term. These are rational identities, so one may compare them at infinity even though the equation was given only on a disk. At a pole of order other than three the constancy of $A_0$ forces $\sigma_i$ constant. At a nonsymmetric cubic pole the constancy of $c_0$ or $\kappa c_0+\ell A_0$ for $\ell\ne0$ also forces $\sigma_i$ constant, by degrees $n$ and $n+1$. The arithmetic mean then gives the same for any remaining center.

The whole equation is autonomous. The outer periods in (11) now give genuine translations of time at fixed energy. The same holds for the inner returns (7) and fixed circles (5): the phase point returns exactly, since the nearby velocity root cannot switch. For small positive $s$ any such time translation must have rational real coordinates in the basis of the two outer translations. Otherwise repeated applications with bounded corrections to a centered fundamental parallelogram give infinitely many distinct times of the same section on one continued solution over a compact subdisk. The excursions of each step are uniformly small, $O(s^e)$ or smaller, so this is impossible. The rational coordinates are continuous on an interval of positive $s$, hence constant. For (7) and (5) they tend to zero since $mq>e$, so these time translations must vanish. This contradicts (7) for every pole of order other than three and (5) for every nonsymmetric cubic pole. We have again reached precisely cubic poles with odd moving-frame acceleration.

## 5. Conclusion

In either polynomial case each finite pole is a reflection center of the entire finite pole set. Two such centers are impossible, so there is a single cubic pole. Oddness of the moving-frame acceleration forces the polynomial degree odd and the center zero, by its $y^{n-1}$ coefficient. Its inverse-square term vanishes, and the polynomial part is odd. The proper rational term is now $\kappa/y^3$ with $\kappa$ constant.

For clarity, the degree restriction itself follows as follows. If the polynomial part varies, §3.1 gives a commuting group for each list of outer cycles, with the two basic logs an independent commuting frame as in (10). Each outer log is the **real** combination corresponding to its period by comparison of $P,\bar P$. For $n\ge4$, $n\ne5$, use the rotations of a nonzero period under $U\mapsto e^{2\pi i/(n+1)}U$. Their periods are its multiples by the powers of this root, whether or not the rotation changes the base infinity: rebase by connectors on the curve. The digit-interpolation proof of [AP-DISK, §6](AP-DISK.md) now applies word for word. Indeed $e\ge2$ gives tangency to identity, and it uses only the formal linear relations among the logs and finite local orbits. It excludes all these degrees. If the polynomial part is constant, use instead two independent limiting outer periods and the same rational-coordinate argument as in §4.3 for all their rotations. The limiting periods would have rational rank at most two, whereas a nonzero period and its rotations span rank $[\mathbb Q(e^{2\pi i/(n+1)}):\mathbb Q]>2$ for the excluded degrees.

Thus in the presence of poles only $n=3,5$ remain. In both, the infinity residue identities are unchanged from [AP-GLOBAL, §4](AP-GLOBAL.md), since the proper rational terms contribute only regular terms at those orders. They give $a''=0$ and in degree five the linear coefficient $a^2/4+\gamma$. This proves (2). $\square$
