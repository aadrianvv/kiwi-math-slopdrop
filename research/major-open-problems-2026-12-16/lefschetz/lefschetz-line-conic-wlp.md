# WLP for a smooth conic times a line, including tangency

**Theorem.** A ternary standard graded Artinian Gorenstein algebra in characteristic zero has WLP if its ideal contains a cubic which over the algebraic closure is a product of an irreducible conic and a line. No transversality assumption is needed.

This is a companion to [the concurrent-line proof](lefschetz-concurrent-wlp.md). We use its elementary projection bound, tangent projection and alternating Koszul argument; their applications are specified below.

## 1. Reduction to projective row curves

Work over the algebraic closure, and write $R=K[x,y,z]$, $A=R/I$, $T=R/(f)$, $J=I/(f)$ where $f$ is the given cubic. Normalize the conic as $xz-y^2=0$, with parametrization $C(t)=(1,t,t^2)$. By a projective change preserving the conic, normalize the line to one of the following forms, according to whether it is tangent or secant:
\[
 \begin{array}{c|c|c}
        &H(v)&v \text{ at the chord through }C(s),C(t)\\
 {\rm tangent} &(0,1,v)&s+t\\
 {\rm secant}  &(1,0,-v)&st .
 \end{array}
\]
Indeed the conic admits every linear fractional parameter change by taking the symmetric square of the coordinate transformation. The chord has equation $Z-(s+t)Y+st X=0$.

Use $d=2i+m$, $m=1,2$ and $i\ge2$ as in the concurrent proof, the low degrees being known. Set $W=J_{i+m}$ and $w=\dim W=\dim J_i+3m$. WLP follows if the evaluations on the three intersection points of a general line are independent on $W$. Write $p(t),q(v)\in\mathbb P(W^*)$ for the rows at $C(t),H(v)$, cancelling common factors in polynomial lifts. For either component of degree $k=1,2$ the dimension of the restriction of $W$ there is at least $mk$: apply (3) of the concurrent proof with $f_D$ replaced by that component's equation; only its degree was used. Thus $p$ is nonconstant and $q$ is defined generically. Their images span the ambient projective space by reducedness. Failure implies
\[
           p(s),p(t),q(s+t)\quad\text{or}\quad p(s),p(t),q(st)
                             \quad\text{are collinear}.              \tag{1}
\]
This holds for independent generic $s,t$; the determinant identity after clearing scalar factors holds everywhere.

If $q$ is a point, projection from it makes the projected $p$ constant, so the original images lie on one line, contradicting $w\ge3$. If $p$ is a line then both images lie on that line, also impossible. As in §1 of the concurrent proof, differentiation of (1) with $q$ fixed shows that the two tangents at $p(s),p(t)$ span at most a projective plane: apply $\partial_s-\partial_t$ or $s\partial_s-t\partial_t$ to a vector expression of $q$ in terms of the other two lifts. All three are generically distinct by nonconstancy. Projection of the $p$ curve from a generic tangent has identically zero derivative, hence is constant. Thus $p$ lies in a plane, which contains $q$ too. Consequently
\[
          w=3,\qquad m=1,\qquad J_j=0\quad(j\le i).
\]
Here lower degrees follow by multiplying by a power of a nonzerodivisor. The alternating Koszul argument in §2 of the concurrent proof applies **unchanged**: $T$ is again a cubic hypersurface, $\delta_2$ on $A_i\otimes\Lambda^2 R_1$ has even rank while the source modulo the preceding differential has odd dimension $6i+3$, and $H_2(x,y,z;T)=0$. Thus for any basis $g=(g_0,g_1,g_2)$ of $W$ there is a **nonzero** triple of linear forms $L=(L_0,L_1,L_2)$ with $L\cdot g=0$ in $T$. In particular
\[
                    L(C(t))\cdot p(t)=0,\qquad L(H(v))\cdot q(v)=0.    \tag{2}
\]
Restriction of linear forms to $C(t)$ identifies them with all polynomials of degree at most two.

## 2. Generic secants

Let a general line in the image plane cut the two parametrizations in finite parameter sets $S,U$ respectively, avoiding $0,\infty$. Put $k=\deg(\overline{\mathrm{im}\,p})\ge2$. As in §3 of the concurrent proof, the line meets this image in $k$ distinct generic points, each with a common number $e_p$ of preimages; the analogous fact holds for $q$. All assertions concern generic lines, so intersections of distinct image curves are avoided.

Whenever $s,t\in S$ have distinct images, their sum or product belongs to $U$ with image distinct from both other points. Conversely if $s\in S,v\in U$ have distinct images, then $v-s$ or $v/s$ belongs to $S$, again with a third distinct image. Indeed (1) gives membership, and bad coincidences of images form a set of dimension at most one in the two free parameters because the maps are nonconstant. The joining lines through the two distinct images of bad pairs therefore form at most a one-dimensional family of lines. We also use the generic-pair principle: on a nonlinear image curve two generic points determine a generic line, since this map has finite fibers.

### 2.1. Distinct image curves

For fixed $s\in S$ the sum or product map bijects the parameters in $S$ outside the fiber of $p(s)$ to $U$, by the two secant rules. Thus $|S|=k e_p$ and $|U|=(k-1)e_p$. For each $v\in U$ reflection $t\mapsto v-t$ or inversion $t\mapsto v/t$ permutes the whole set $S$.

In the additive case two different $v$ would give a nonzero translation preserving the nonempty finite set $S$, impossible. Hence $k=2$ and $e_p=1$.

In the multiplicative case let $M=\{\zeta:\zeta S=S\}$, of order $h$. This finite group acts freely on $S$, so $h$ divides $k e_p$. All ratios of members of $U$ lie in $M$ by composing inversions, so $h\ge(k-1)e_p$. The case $h=|S|$ is impossible. Indeed whenever $\zeta S=S$ for a generic line with a fixed root of unity $\zeta$, one has $p(\zeta t)=p(t)$ identically: for generic $t$ a generic line through $p(t)$ must also contain $p(\zeta t)$, forcing equality. Formally apply this on the incidence variety of pairs $(t,\Lambda)$ with $p(t)\in\Lambda$, an irreducible family of projective lines parameterized by $t$. The possible roots of unity form a fixed finite set since their orders divide $|S|$, so after removing finitely many proper closed exceptions the stabilizer is constant. Transitivity would now give only one image point. Therefore $h\le k e_p/2$, forcing $k=2$ and $h=e_p$.

Put $e=e_p$ (so $e=1$ in the additive case). In the multiplicative case $p$ factors via $t^e$: all $e$-th roots of unity act trivially and the invariant rational functions are $K(t^e)$. The resulting parametrization is birational of degree two on its image, so in suitable image coordinates
\[
                       p(t)=(1,t^e,t^{2e}).
\]
This follows also directly from the three independent coefficient polynomials of the reduced parametrization spanning the quadratics. By intersecting chords with $t+s$ or $ts$ fixed in (1), we obtain
\[
     q(v)=(0,1,v)\quad\text{in the additive case},\qquad
     q(v)=(1,0,-v^e)\quad\text{in the multiplicative case}.
\]
Indeed the chord through $(1,s^e,s^{2e}),(1,t^e,t^{2e})$ has equation $Z-(s^e+t^e)Y+(st)^eX=0$, and the nonfixed coefficient varies.

For $e=1$ the projective row map is the original plane inclusion on both components. The cross-products of $g$ with $(x,y,z)$ therefore vanish in $T$. To see that $g=h(x,y,z)$ componentwise for a single $h\in T_i$, take a linear nonzerodivisor $l$ and choose $l'$ whose common zero with $l$ misses the cubic. Then $l'$ is regular modulo $l$ in $T$, and $l'g_l=lg_{l'}$, writing $g_l$ for the same linear combination of components as $l$. Thus $g_l=lh$ and cancellation gives each component. The class of $h$ in $A$ is killed by all linear forms, contradicting $J_i=0$ and absence of an early socle.

For $e\ge3$, (2) on $C$ is impossible by separation of the exponent intervals $[0,2],[e,e+2],[2e,2e+2]$. For $e=2$, the only possible $L$ on the conic is
\[
                    L=A(z,-x,0)+B(0,z,-x).
\]
The line identity then reads $-Av+Bv^2=0$, again impossible.

### 2.2. Coincident image curves

Their degree $k$ is at least three by the distinct-third-point secant rule. For fixed $s$ at one image point, the sum or product with $s$ bijects the parameters on $p$ at the other $k-1$ points with the parameters on $q$ at those points. Hence both generic fiber sizes equal the same $e$. Two different $s$ above the same point yield translations or dilations preserving the same finite complement in $S$; likewise different $v$ above the same point act by the two involutions permuting that complement. Thus in the additive case $e=1$. In the multiplicative case the ratios in each fiber are roots of unity of bounded order dividing $(k-1)e$. Each of the two maps factors through $e$-th powers: for each of the finitely many candidate ratios, equality at a generic parameter implies equality identically (a nonidentity permits only finitely many exceptional parameters). Thus the stabilizer group of the rational map has size at least $e$, and at most $e$ by the fiber size. The group is necessarily the group of all $e$-th roots. Replace $s,t,v$ by their $e$-th powers and call the resulting birational parametrizations $P,Q$; (1) survives, with product as before. In the additive case write $P=p,Q=q$.

Let $t_j,v_j$ correspond to the same $j$-th point on a generic line, now for $P,Q$. For fixed $j$, the map $t\mapsto v_j-t$ or $v_j/t$ permutes the $k-1$ other $t$ values.

* **Addition.** Distinct-pair sums of the $k$ different $t$ values give at least $2k-3$ values, all among the $k$ different $v$ values (order the generated rational vector space lexicographically). Hence $k=3$. The reflection identity gives $v_j=\sum_{l\ne j}t_l$, so $v_j+t_j=\beta$ is constant along this line. The rational correspondence $Q^{-1}\circ P$ and the generic-pair principle make $\beta$ a global constant. Every general line section of $P$ has root sum $\beta$, so its three coefficient polynomials span $\langle1,t,t^3-\beta t^2\rangle$. Thus up to projective coordinates
\[
          p(t)=(1,t,t^3-\beta t^2),\qquad q(v)=p(\beta-v).
\]
Coefficient comparison on the conic in (2) gives
\[
 L=(-Ay+(\beta C-B)z,\ Ax+By-Cz,\ Cx).
\]
On the line this forces $-A+B\beta-2Bv+Cv^2=0$, impossible for a nonzero triple.

* **Multiplication.** Multiplying the involution relations gives $v_j^{k-1}t_j^2=(\prod_l t_l)^2$. Again the generic-pair principle makes it constant globally. Since $v$ is a rational function of $t$, order at zero gives $(k-1)\mid 2$, hence $k=3$ and $v_j=\beta/t_j$ for a nonzero constant $\beta$. The third-distinct-point rule gives $\prod_l t_l=\beta$. Every general line section thus has root product $\beta$; normalize to
\[
    P(T)=(T^3-\beta,T,T^2),\qquad
    p(t)=P(t^e),\qquad q(v)=P(\beta/v^e).
\]
For $e\ge3$ (2) on $C$ is impossible: collecting the independent residues $0,1,2$ modulo $e$ would give constant linear relations among the three polynomials defining $P$. For $e=2$, comparing powers shows $L=C(0,-z,x)$, and the line identity gives $C(vh+h^2)=0$ with $h=\beta/v^2$, impossible for $C\ne0$. Finally for $e=1$, comparison on the conic gives
\[
                 L=(By,\ \beta Bx+Ey+Fz,\ -Ex-Fy-Bz).
\]
On the line, dividing by $\beta/v$, the identity reads $2\beta B-Fv-\beta E/v=0$, forcing all constants zero.

The contradictions in all cases prove the theorem.