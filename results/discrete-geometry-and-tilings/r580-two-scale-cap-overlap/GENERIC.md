# A single-body strengthening: generic failure of the cap-overlap bound

Companion to [the two-scale cap-overlap manuscript](PROOF.md). The genericity assertion is in the volume-one Hausdorff space, not in a smooth topology. All notation and numbered references below are to that proof unless prefixed by G.

**Theorem.** In every $d\ge6$ there is a dense $G_\delta$ set in the Hausdorff space of volume-one convex bodies such that **each fixed body** in that set admits scales $T_n\to0$, $0<t_n/T_n\to0$, with
$$
             I_n/J_n\ \ge\ c_d\log(1/T_n)
             \tag{G1}
$$
for every choice of the saturated covers at these scales. The constant is dimensional. In particular the failure is not just nonuniformity in the body.

The idea is to attach a small copy of the counterexample at a new tip of an arbitrary polytope. One must keep the entire fine curved part inside the tip, and prevent long caps reaching the old polytope from affecting the large-scale weight on that part. We do both explicitly.

## 1. The local attachment

First work in the coordinates of §§2–5 of PROOF.md. Let $L$ be an arbitrary fixed full-dimensional polytope satisfying
$$
                   z\ge2,\qquad |X|\le z/2,\qquad w\ge z/4.
                   \tag{G2}
$$
The height of $L$ need not be uniformly bounded. Retain $P_0$ and all parameters there for small $T$. Put
$$
 P_* = P_0\cap\{w\ge b(z)\},\quad b(z)=10\lambda(z-1/4),\qquad
 P_1=\operatorname{conv}(P_*\cup L),\qquad
 K_1=P_1\cap\{|x|\le z+w\}.
$$
The polytope $L$ satisfies all inequalities of $P_*$ except $z\le1$ by (G2). It satisfies the round inequality as well. Thus $K_1$ contains $L$, and
$$
 K_1\cap\{z\le1\}=P_*\cap\{|x|\le z+w\}=:K_* .
$$
In the whole body, $\delta=z+w-|x|\le\lambda$ implies
$$
  10\lambda(z-1/4)\le w\le\frac{\lambda+(1-f)z}{f}+\delta
          \le \frac{(1+z)\lambda}{1-\lambda}+\lambda .
$$
In particular $z\le3/5$ for sufficiently small $T$. All of (7) therefore holds here. The fine curved part is separated from the seam at $z=1$.

## 2. Uniform large-scale visibility on the fine part

For $y=(X,z)$ in this part, a cap of volume at most $C T$ containing $y$ cannot contain any point $y'=(Y,s)$ with $s\ge2$, for $T$ small depending only on $d,C$. In fact write $y'=(1-\beta)y_0+\beta y_1$ with $y_0\in P_*$, $y_1\in L$. If $s_1$ is the height of $y_1$, then $\beta s_1\ge s-1\ge s/2$. Hence
$$
                   |Y|\le s+C_3\eta-\beta s_1/2,\qquad
                   w'\ge\beta s_1/4 .
$$
On the segment $[y,y']$ take the point at height $4/5$. Its coefficient of $y'$ is $\chi=(4/5-z)/(s-z)$, with $\chi s\ge1/5$. Its vector coordinate has norm at most $4/5+C_3\eta-1/20$, and its $w$-coordinate is at least $1/40$. It is thus the center of a ball of fixed positive radius inside $\mathcal C\cap\{w\ge b(z)\}\subset K_*$. Any closed halfspace containing it has intersection with $K_1$ of at least half that ball's volume. This proves the assertion.

For every remaining second point $y'$, the point $y+(y'-y)/5$ lies in $K_*$ and in the same halfspace, since its height is at most $(4/5)(3/5)+2/5<1$. Restricting halfspaces and using the Jacobian,
$$
               V_{CT}^{K_1}(y)\le 5^d V_{CT}^{K_*}(y)
                                   \lesssim T G_T(z).
                   \tag{G3}
$$
For the last inequality repeat (8): $|K_*\setminus\mathcal C|=O(\eta)$ and $|\mathcal C\setminus K_*|=O(\lambda)$, so moving the plane to include $(ze,z)$ and comparing to $\mathcal C$ still costs only $O(\eta)$.

## 3. Fine wet part and test caps

We verify that (10) holds for $K_1$, with a constant independent of $L$, taking the limsup first at fixed $L,T$. For (11) the new flat polytope is $Q_e^*=Q_e\cap\{w\ge b(z)\}$. It is full dimensional since $b<0$ for $0<z<1/4$, and the same proof works with this polytope and its symmetric region. For (13) use $P_1$: it still implies $z,w\ge0$, and constants depending on the fixed $L$ are allowed in (13) and the tail estimates. For $\delta>\lambda$ the same fixed-polytope integral applies to $P_1$. For $\delta\le\lambda$, the symmetric volume in $P_1$ is at least that in $P_*$, so use (15) with the additional strip factor $w-b(z)$.

Here is the check of (14) with that extra factor. On $R-\delta<\lambda/4$ the new slack is bounded below by a positive multiple of $\lambda$ since $z\le5\lambda/4$. In the other range, write $G=g(z)+\delta$ for the upper $w$-endpoint. After the angular and $u_i$ integrations in §4.1, for $0<z<1/4$ simply use $(w-b(z))^{-\beta}\le (10\lambda(1/4-z))^{-\beta}$, integrable even with $z^{-\beta}$ at zero. For $z>1/4$ the nonempty $w$-range is from $b(z)$ to $G$, and
$$
 \int_{b(z)}^{G} w^{-\beta}(w-b(z))^{-\beta}(G-w)^{-\beta}\,dw
 \lesssim b(z)^{-\beta}(G-b(z))^{1-2\beta}.
$$
Here $\beta=3/5$ as in (14). The affine function $G-b(z)$ has slope between $-10\lambda$ and $-8\lambda$, is at least $\lambda$ at $1/4$, and is negative by $3/5$. Its zero therefore stays a fixed distance from $1/4$. Both singularities are integrable uniformly over $e,0<\delta\le\lambda$ with fixed $T$. This completes the tail estimates. Now (G3) gives (16) with $Q_e^*$, and the proof in §4.2 needs only the upper volume bounds for interval cuts and a uniform bound on their facet counts. Both are unchanged. Thus, writing
$$
 B(T)=
 \begin{cases}
 H,&a=2,\\
 \tau^{2-a},&a>2,
 \end{cases}
$$
we have
$$
          \limsup_{t\downarrow0}
          t^{-1/2}\int_{W_t(K_1)}V_{CT}^{K_1}(y)/T\,dy
                    \lesssim \sqrt D\,B(T).
                  \tag{G4}
$$

The test sets (18) lie below height $1/4$, as do the second points in (20), so these points are unchanged. The caps witnessing (20) already force height $\le\ell$ and $\delta\le\lambda$, giving the same volume estimates. The large caps $z-n\cdot X\le c_5\tau$ used in (19) lie below height $2$ on $K_1$: the bound on $|Y|$ for $s\ge2$ in §2 excludes larger heights. Below height 2 we have $|X|\le z+C_d\eta$ from $X\in(z+C_2\eta)P$, so the cap volume is still $\le T/2$ by taking $c_5$ smaller if necessary. In the union witness for (19), restrict the directions $n$ to the part of the patch with $n_w\ge c_8\sqrt{\tau/r}$ for a sufficiently small fixed $c_8>0$. This retains a constant proportion of spherical area, and at heights in $[1/2,3/4]$ the second points now satisfy the new wall since $\lambda\ll\sqrt\tau$. The conclusions (19) and (20) follow with the half-budgets still in force. Thus the lower bound for $I$ here is $c\sqrt{Dt}\,H B(T)$ for all sufficiently small $t$ depending on $L,T$.

## 4. Robustness

At fixed small $T$ choose $t$ sufficiently small that the preceding lower bound holds and the integral in (G4) at level $2t$ is at most $C'\sqrt{Dt}\,B(T)$, taking $C$ to cover (2) with room to double it. Both choices hold for all sufficiently small $t$. They persist in the following useful form on a full neighborhood of $K_1$.

For any convex body $K'$ with $\Delta=|K'\triangle K_1|<t/2$, the witnessing halfspaces from §3 keep their $T,t$ budgets. On the part of each test set retained in $K'$, their unions lose at most $\Delta$ in volume. The number of test sets is finite for the fixed scales. Choose $\Delta$ so small that for each set at least half its volume remains and the lower bounds on the two union volumes there lose at most a factor two. This gives $I\gtrsim\sqrt{Dt}\,H B(T)$ in $K'$, by (2), with dimensional constants. For $J$ use
$$
 W_t(K')\cap K_1\subset W_{2t}(K_1),\qquad
 V_{CT}^{K'}(y)\le V_{2CT}^{K_1}(y)+\Delta\quad(y\in K_1\cap K').
$$
These follow by using the same halfspaces. The error in the upper bound for $J$ from (2), including $K'\setminus K_1$, is $O_{L,T}(\Delta)$, which can be made at most $\sqrt{Dt}\,B(T)$. Consequently $I/J\gtrsim H$ uniformly in this neighborhood. The small-scale range for (2) holds since $|K_1|$ is bounded below dimensionally by its core volume. Symmetric difference tends to zero under Hausdorff convergence of convex bodies, for instance by convergence of the indicators off the limiting boundary. Thus this gives a Hausdorff neighborhood.

## 5. Density and category

Work in the unit-volume Hausdorff space. To obtain a neighborhood of examples arbitrarily near any given body it suffices to start from a unit-volume polytope $Q$, by outer polyhedral approximation and rescaling. Choose a point $o$ just outside $Q$ and a unit direction $n$ with $\inf_{y\in Q}\langle y-o,n\rangle=h>0$, for instance using a support plane and moving a support point outwards. Fix an isometry $U:\mathbb R^p\to n^\perp$ and let $e_w$ be the unit $w$-vector. Use the affine map
$$
      A(X,z)=o+\rho zn+A_0\rho\,U(X-(3/8)z e_w).
$$
Choose $A_0$ so large that $\sup_{y\in Q}|y-o|/(A_0 h)<1/10$. Then for $\rho<h/2$, $L=A^{-1}Q$ satisfies (G2). Taking $\rho$ still smaller makes the whole bounded tip $A(P_*)$ arbitrarily close to $o$, uniformly in small $T$. As $Q\subset A(K_1)\subset\operatorname{conv}(A(P_*)\cup Q)$, the body $A(K_1)$ is arbitrarily close to $Q$ by the choices of $o$ and $\rho$. The same holds after homothety to volume one, by continuity of volume. The choices of $A,L$ are now fixed.

The combined affine map to the normalized body has volume multiplier $\gamma=|\det A_{\rm lin}|/|A(K_1)|$, bounded above and below by positive constants independent of small $T$ for this placement. Choose $T$ so small that $\widehat T=\gamma T$ is below any prescribed level and $H\ge\frac12\log(1/\widehat T)$. Choose $t$ as in §4 with $\widehat t/\widehat T=t/T$ smaller than any prescribed level as well. The fixed combined affine map identifies a relative neighborhood in the unit-volume space with bodies to which the robust estimates apply. Halfspaces, their volumes up to the same multiplier, and the covering conditions used in (2) are affine covariant. Thus (G1) holds at these **fixed** scales $\widehat t,\widehat T$ throughout that neighborhood, with a uniform dimensional $c_d>0$.

For each $j\ge1$ take the union of the resulting neighborhoods with $\widehat T<1/j$ and $\widehat t/\widehat T<1/j$. Each such union is open dense. The space is complete: nonempty compact sets are Hausdorff-complete, and convexity and volume one persist in the limit by continuity of volume for compact convex sets. Baire's theorem gives a dense $G_\delta$ intersection, proving (G1).
