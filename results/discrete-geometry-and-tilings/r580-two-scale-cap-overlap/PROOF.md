# The two-scale cap-overlap conjecture fails in dimensions at least six

Research manuscript. The aggregate statement is separate from the known single-cap counterexample and from the random-polytope variance conjecture.

## 1. The problem

In a convex body $K$ write $v_K(y)$ for the least volume of a cap of $K$ containing $y$, and $W_t(K)=\{y\in K:v_K(y)\le t\}$. For the covering caps of [Bárány–Reitzner, Theorem 3.2, pp. 1990–1991](https://www.renyi.hu/~barany/cikkek/121.pdf#page=5), write $D_i(T)$ at scale $T$ and $C_j(t)$ at scale $t$. Put
$$
 I=\sum_{i,j}|D_i(T)\cap C_j(t)|,\qquad
 J=\sum_i|D_i(T)\cap W_t(K)|.
$$
Their [geometric conjecture, p. 1998 and discussion p. 1999](https://www.renyi.hu/~barany/cikkek/121.pdf#page=13) asks for $I\asymp_d J$ uniformly over unit-volume bodies and $0<t\le qT$ for small $T$, for some $q>1$. See also [p. 1987](https://www.renyi.hu/~barany/cikkek/121.pdf#page=2) for the uniform constant convention. The inequality $I\ge J$ is immediate. They note failure of the corresponding upper bound for an **individual** $D_i$ when $d\ge3$. Our result concerns the **aggregate**, not the individual bound.

**Theorem.** For each $d\ge6$ there are volume-one convex bodies and scales $0<t<T$ with $T\to0$, $t/T\to0$, for which
$$
                      I/J\ \gtrsim_d\ \log(1/T)
 \tag{1}
$$
for **every** choice of the two saturated coverings. The bodies may all be polytopes, or all smooth with positive curvature. They vary with the scales. We do not settle $2\le d\le5$ here.

This disproves a proposed geometric sufficient condition. It does not disprove the variance bound that motivated it.

Here is the construction in brief. At the larger scale the body looks like a round cone cut through its axis by a single halfspace. Along the cut, near the tip, a power of the inverse distance to the tip controls the covering multiplicity. At a much smaller scale all but one part of the body is polyhedral. The curved part is governed by a **three-dimensional** ball variable and several flat variables. For that ball dimension each available dyadic length of a thin cap contributes the same order of overlap, giving a logarithmic factor not present in the wet volume. A second logarithm is useful in dimension six.

We work with unnormalized volumes, rescaling both levels together with the body at the end. Constants in $\lesssim,\gtrsim,\asymp$ depend only on $d$ unless explicitly indicated. Write
$$
 V_u^K(y)=\big|\{y'\in K:\text{some cap of volume at most }u\text{ contains }y,y'\}\big|,
$$
and let $M_u^K$ be the covering multiplicity. In the range of Theorem 3.2, after rescaling,
$$
 \frac{V_u^K(y)}{C u}\le M_u^K(y)\le C\frac{V_{C u}^K(y)}{u}.
 \tag{2}
$$
Indeed every cap of volume $\le u$ is contained in a covering cap of volume $\le Cu$, and the covering caps containing $y$ have disjoint cores of volumes $\ge c u$. These two facts give the two bounds respectively. Also $I=\int_K M_T^K M_t^K$ and $J=\int_{W_t(K)} M_T^K$. For a convex body $P$ put $m_P(y)=|(P-y)\cap(y-P)|$. Central symmetry gives
$$
                     m_P(y)\le 2v_P(y).
 \tag{3}
$$

## 2. A visibility bound in the large cone

Use coordinates $(X,z)$ with $X=(x,w,u)\in\mathbb R^p$, $p=d-1$, where $x\in\mathbb R^3$, $w\in\mathbb R$, $u\in\mathbb R^{p-4}$. Write
$$
 \mathcal C=\{(X,z):0\le z\le1,\ |X|\le z,\ w\ge0\},\quad
 a=(p-1)/2\ge2,\quad \tau=T^{1/(a+1)},\quad H=1+\log(1/T).
$$
For $e\in S^2$ regard $e$ also as $(e,0,0)$ in $\mathbb R^p$. For $0\le r<1$ put $r_*=\max(r,\tau)$ and
$$
 G_T(r)=\big(r_*^{-a}+H r_*^{-a+1/2}\big)
             \big(1+\log(1/(1-r))\big).
$$
For any fixed dimensional $C_0$ we have
$$
               V_{C_0 T}^{\mathcal C}((r e,r))\lesssim T G_T(r).
 \tag{4}
$$

To prove this, fix a second height $s\in(0,1)$ and write $Y=(x',w',u')$ for the second vector, $|Y|\le s$, $w'\ge0$. Set
$$
 R=r+s,\qquad b=\min(R,2-R),\qquad \rho=R-|r e+Y|.
$$
Heights with $b<T$ have total length at most $2T$, so can be discarded at cost $O(T)$. Likewise discard $\rho<T$, since $s-|Y|\le\rho$ and a shell of thickness $T$ has $p$-volume $O(T)$ at each height. Split $\rho$ into $O(H)$ dyadic bins $q\le\rho<2q$ with $q\le R$ and put
$$
 L=(R q)^{1/2},\qquad B=\min\big(\sqrt{R/r},\sqrt{R/q}\big),
$$
with the first entry infinite for $r=0$. We record the following bounds within a bin; rotations in the $x$-space put $e$ first.

* All $p$ coordinates of $Y$ other than one index $j$ vary in intervals of length $O(BL)$, and for fixed values of them the remaining coordinate ranges over length $O(q)$. We may partition into a bounded number of cases to choose $j$. If $j$ is not the $w$-coordinate, then $0\le w'\lesssim BL$.
* At the midpoint $m=((r e+Y)/2,R/2)$,
$$
 m_{\mathcal C}(m)\gtrsim b q L^{p-1}
                   \min(1,w'/L).
 \tag{5}
$$
If $j$ is the $w$-coordinate in the partition, then $w'\gtrsim L$.

Here are the details. When $q<c r$ for a sufficiently small dimensional $c$, take $j$ along $e$. The identity
$$
 2r(s-e\cdot Y)+(s^2-|Y|^2)=R^2-|r e+Y|^2\le4Rq
$$
gives $|Y_{\perp e}|\lesssim L\sqrt{R/r}$; the trivial bound by $R$ gives the other alternative. For $s\le r$ the same identity gives $s-e\cdot Y=O(q)$; for $s>r$ it gives $e\cdot Y\ge s/2$ if $c$ is small. The shell $s-|Y|\le2q$ then gives length $O(q)$ on each line parallel to $e$. Also $|(r e+Y)_j|\gtrsim R$. When $q\ge c r$, we have $BL\gtrsim R$. If $q\ge c'R$ for a sufficiently small $c'>0$, take $j$ along $e$ and the bounds on $Y$ are trivial. Otherwise $r\le q/c\ll R$; choose a coordinate with $|Y_j|$ maximal, splitting by sign if necessary. Then $|Y_j|,|(r e+Y)_j|\gtrsim R$, and the shell again gives length $O(q)$.

To see (5), put $Z=r e+Y$ and first suppose $|Z_j|\gtrsim R$ as above. In the fixed-height section of the doubled midpoint, give the coordinates of an increment $V$ other than $j$ widths $c_1 L$, cut down to $c_1\min(L,w')$ in the $w$-coordinate if present. Choose $V_j$ to make $Z\cdot V=0$, then add an independent increment of width $c_1q$ in that coordinate. For $c_1$ small, $|Z\pm V|\le R$ since $R^2-|Z|^2\ge Rq$, and the $w$-coordinate stays nonnegative (if $j$ is that coordinate then $w'\gtrsim R$). In the remaining case $q\ge c'R$ use a coordinate box of widths $c_2 q$ cut down at $w'$ in the $w$-coordinate, using $R-|Z|\ge q$. Halving these centrally symmetric sections gives a section of the symmetric region at $m$. The symmetric region also contains increments $\pm c_3 b (Z/R,1)$ along the radial line, since the heights remain in $[0,1]$. Taking their convex hull with the section proves (5).

If a common cap of volume $\le C_0T$ exists, (3) at its midpoint applies. Put
$$
 q_0=(T/(b R^a))^{1/(a+1)}\gtrsim\tau .
$$
For $q\le C_1 q_0$ bound the section volume of possible $Y$ simply by $O(q(BL)^{p-1})$, which increases at least geometrically as $q$ doubles: $BL=\min(R\sqrt{q/r},R)$. Summing these bins costs at most
$$
 C\,(T/b)\,(R/r_*)^{a}.
$$
Indeed one can evaluate $q(BL)^{p-1}=R^a q^{a+1} B^{p-1}$ at $q=C_1q_0$ even if above the last bin. For $q>C_1 q_0$ with $C_1$ large, (5) forces
$$
                  w'\lesssim L\,T/(b q L^{p-1})\ll L .
$$
In particular $j$ is not the $w$-coordinate, so this width replaces one $BL$ in the preceding section bound. Each such bin costs at most $C(T/b)B^{p-2}\lesssim (T/b)(R/r_*)^{a-1/2}$. There are $O(H)$ bins. Finally for $\gamma=a,a-1/2$,
$$
 \int_0^1\frac{R^\gamma}{b}\,ds
                \lesssim 1+\log(1/(1-r)).
$$
Together with the discarded parts this proves (4).

## 3. The actual body

Take
$$
 \eta=T^2,\quad \lambda=\eta^4,\quad \alpha=\eta/10,\quad
 k=p-4=d-5,\qquad D=\lambda\eta^k .
$$
Let $P$ be a polytope between the Euclidean unit ball in $\mathbb R^p$ and its $(1+\eta)$-dilate. Let $F(x)$ be a maximum of finitely many linear forms $n_j\cdot x$ with unit normals in $\mathbb R^3$, with
$$
                   (1-\lambda)|x|\le F(x)\le |x|.
$$
Both choices are possible by finite spherical nets. Take a dimensional constant $C_2=100d$. Define the polytope $P_0$ by
$$
 \begin{split}
  &0\le z\le1,\quad w\ge0,\qquad X\in(z+C_2\eta) P,\\
  &F(x)\le z+\lambda,\qquad F(x)+\alpha |u_i|\le z+\alpha\eta
                    \quad (1\le i\le k).
 \end{split}
$$
Our body is
$$
                  K=P_0\cap\{|x|\le z+w\}.
 \tag{6}
$$
Then $\mathcal C\subset K$, since $|x|+\alpha|u_i|\le\sqrt{1+\alpha^2}\,z\le z+\alpha\eta$ in $\mathcal C$. Conversely $K$ lies in the region $|X|\le z+C_3\eta$ with $0\le z\le1$, $w\ge0$. Thus $|K|\asymp 1$ and $|K\setminus\mathcal C|\lesssim\eta$.

Write $R=z+w$ from now on and use coordinates $x=(R-\delta)e$, $0\le\delta\le R$, $e\in S^2$. On $K$, if $\delta\le\lambda$ we have
$$
 w\lesssim\lambda,\qquad |u_i|\le2\eta,\qquad |X-ze|\lesssim\eta.
 \tag{7}
$$
These follow directly from the inequalities for $F$. In this region the constraint involving $P$ has strict slack, already by the other inequalities. By (4),
$$
           \frac{V_{C T}^K((X,z))}{T}\lesssim G_T(z)\qquad(\delta\le\lambda).
 \tag{8}
$$
Indeed for any witnessing halfspace, moving its plane outward by $O(\eta)$ to include $(z e,z)$ increases its intersection with $\mathcal C$ by at most $O(\eta)$ since the body is bounded. The second points outside $\mathcal C$ cost only $O(\eta)$ in total. This proves (8) for any fixed dimensional $C$; $z=1$ is immaterial to integration.

At $\delta=0$, the domain in the remaining variables $q=(z,w,u)$ for fixed $e$ is the polytope $Q_e$, given with $f=F(e)$ by
$$
 \begin{split}
 &0\le z\le1,\quad 0\le w\le g(z)=(\lambda+(1-f)z)/f,\\
 &|u_i|\le h(z,w)=(\alpha\eta+(1-f)z-fw)/\alpha .
 \end{split}
 \tag{9}
$$
In particular $\lambda\le g\le3\lambda$ and $\eta/2\le h\le2\eta$ for small $T$. The $(z,w,u)$-volume of $Q_e$ is comparable to $D$. More importantly, intersecting $Q_e$ with any interval in $z$ leaves a polytope with a bounded number of facets.

## 4. An upper bound for the fine wet part, with the coarse weight

We show that
$$
 \limsup_{t\downarrow0} t^{-1/2}
       \int_{W_t(K)} \frac{V_{C T}^K(y)}{T}\,dy
 \ \lesssim\quad
 \sqrt D\,
 \begin{cases}
 H,&a=2,\\
 \tau^{2-a},&a>2 .
 \end{cases}
 \tag{10}
$$
Here and below we first fix small $T$ and the resulting body, then take $t\downarrow0$. The constants in (10) are uniform in $T$.

### 4.1. Reduction to the curved boundary

The polar volume element is $(R-\delta)^2\,d\delta\,de\,dq$. For each $e$ and each $q$ in the interior of $Q_e$, for all sufficiently small $\delta>0$ (depending on the point),
$$
           m_K((R-\delta)e,w,u,z)\gtrsim R\,\delta^2\,m_{Q_e}(q).
 \tag{11}
$$
Here and below the order of the coordinates in point notation is $(x,w,u,z)$. To see (11), take increments $(dz,dw,du)$ in one fourth of the centered symmetric region of $Q_e$ at $q$, and set
$$
 dx=e(dz+dw+\ell)+Y,\qquad Y\perp e,\quad
 |\ell|\le \delta/4,\quad |Y|\le c\sqrt{R\delta}.
 \tag{12}
$$
Both signs keep $R'=R\pm(dz+dw)$ at least $3R/4$. The longitudinal gap $\delta'=\delta\mp\ell$ is between $3\delta/4$ and $5\delta/4$. Thus $2R'\delta'-(\delta')^2\gtrsim R\delta$ and the round constraint holds. All the polyhedral inequalities hold for small enough $\delta$ by strict slack on a compact subset in (9). The increment volume proves (11).

To use (11) in an integral we must rule out escape to edges and vertices at the same order. We give the details. First, for all interior points,
$$
                     m_K(y)\gtrsim R\delta^2 m_{P_0}(y).
 \tag{13}
$$
Use the increments (12) with the flat variables in a fixed bounded box about zero instead, intersected with one fourth of the centered symmetric region of $P_0$. Membership in the latter ensures $|dz|\le z/4$, $|dw|\le w/4$, so the round constraint holds as before. Two centered symmetric convex sets $A,B$ of bounded diameters have $|A\cap B|\gtrsim |A||B|$: integrate $|A\cap (B+v)|$ over $v$, and use that the maximum is at zero by symmetry and Brunn–Minkowski. This proves (13).

We need the following fixed-$T$ integrability estimate, with $\beta=3/5$:
$$
 \sup_{0<\delta\le\lambda}
 \int_{\{(e,q):\,y\in K,\ R>\delta\}}
       (R-\delta)^2 (R\,m_{P_0}(y))^{-\beta}\,de\,dq <\infty .
 \tag{14}
$$
No uniformity in $T$ is needed in (14). Here is an elementary way to handle all ties among the linear forms in $F$. Subdivide $x$-space into finitely many full-dimensional simplicial cones on which $F$ is linear, ignoring null sets. This is possible by triangulating the faces of the polytope $\{F\le1\}$ and coning from zero. In one cone write $x=\sum_{j=1}^3 X_j b_j$ with $X_j\ge0$ and $F(b_j)=1$ on its three rays. Intersect $P_0$ with this sector. Symmetric strips for its defining inequalities, intersected with a fixed ball, give
$$
 m_{P_0}(y)\ \gtrsim_T\
 X_1 X_2 X_3\, z(1-z) w\,(z+\lambda-F(x))\,
       \prod_{i=1}^k (z+\alpha\eta-F(x)-\alpha |u_i|).
 \tag{15}
$$
Indeed the intersected region may only shrink. Each linear constraint of slack $s$ gives a centered strip with ball-intersection volume $\gtrsim_T s$ on this bounded domain. Intersect successively using the symmetric intersection inequality above. The constraints involving $P$ have uniformly positive slack here for fixed $T$. Of the two signed inequalities for each $u_i$, the larger slack is bounded below by $\alpha\eta-\lambda>0$. The remaining constraints are exactly those used in (15).

Write $X_j=(R-\delta)c_j(e)$ on this sector. Then $\int(\prod_j c_j(e))^{-\beta}\,de<\infty$: normalize the three nonnegative coordinates on the rays to sum to one, obtaining a smooth change between the planar triangle and its spherical image with bounded Jacobians for this fixed sector. The factors reduce up to constants to the barycentric coordinates of the triangle. Each $u_i$ integrates out at bounded cost since $\beta<1$. For $R\ge\lambda/2$ and $\delta<\lambda/4$, the remaining factors are integrable: the $w$-range is $0\le w\le g(z)+\delta$ with $z+\lambda-F(x)=f(g(z)+\delta-w)$, and $z^{-\beta}(1-z)^{-\beta}$ is integrable. For clarity, the same bound for arbitrary $0<\delta\le\lambda$ follows by splitting instead at $R-\delta=\lambda/4$. On $R-\delta\ge\lambda/4$ the preceding $w,z$ integrations apply. On $R-\delta<\lambda/4$ the factor $z+\lambda-F(x)$ is at least $3\lambda/4$ and $z\le R\le5\lambda/4$. Change variables to $R,z$ and integrate $z^{-\beta}(R-z)^{-\beta}$ over $0<z<R$. What remains is at most a constant times
$$
            \int_\delta^{\delta+\lambda/4}
                  R^{1-3\beta}(R-\delta)^{2-3\beta}\,dR,
$$
uniformly finite since $\beta=3/5$. This proves (14).

On $\delta>\lambda$ we have $R>\lambda$ too. By (13), (3) and $\int_{P_0} m_{P_0}^{-\beta}<\infty$ the wet volume there is $O_T(t^\beta)$. For the last integral one may triangulate any fixed polytope into simplices: in each simplex the centered symmetric volume is at least a constant times the product of barycentric coordinates, by the same strip argument after affine normalization. Integrating this product to power $-\beta$ is finite. On $L\sqrt t<\delta\le\lambda$, (13), (3), and (14) bound the wet volume by
$$
             O_T\left(t^\beta\int_{L\sqrt t}^{\lambda}\delta^{-2\beta}\,d\delta\right)
                         =O_T(\sqrt t\,L^{1-2\beta}).
$$
The weight $V_{C T}^K/T$ is bounded by $|K|/T$ for fixed $T$, so these estimates allow us to restrict to $0<\delta\le L\sqrt t$, taking $L\to\infty$ **after** the limsup at fixed $T$.

In this last range set $\delta=\sqrt t\,v$. For almost every $(e,q)$ outside $Q_e$ the point leaves $K$ as $\delta\downarrow0$, and the boundary of $Q_e$ has measure zero. In its interior, (3) and (11) allow a wet point in the pointwise limsup only for $v\le C(R m_{Q_e}(q))^{-1/2}$. Apply the bounded reverse Fatou inequality for finite $L$ (using the crude weight bound for domination and (8) for the pointwise estimate), and then let $L\to\infty$. The left side of (10) is at most
$$
          C\int_{S^2}\int_{Q_e}
                  R^{3/2} G_T(z) m_{Q_e}(q)^{-1/2}\,dq\,de.
 \tag{16}
$$

### 4.2. Evaluating the bound

For a polytope $Q$ of bounded dimension and bounded number of facets,
$$
                    \int_Q m_Q^{-1/2}\lesssim |Q|^{1/2}.
 \tag{17}
$$
Indeed triangulate into a bounded number of simplices (for instance by a barycentric subdivision). Use the simplex integral just proved, affine scaling and Cauchy–Schwarz. Thus (17) applies uniformly to every $z$-interval cut of $Q_e$, and restricting the polytope only decreases its symmetric volumes.

On $0\le z\le \tau$ we have $R\lesssim\tau$. This part of (16) costs at most $C\sqrt D\,\tau^2(\tau^{-a}+H\tau^{-a+1/2})$ by (17), since the cut has volume at most $C\tau D$. On dyadic intervals $r\le z\le2r$ from $\tau$ to $1/2$ the same argument gives cost at most
$$
                 C\sqrt D\,\big(r^{2-a}+H r^{5/2-a}\big).
$$
On $1/2\le z\le1$, split into intervals $1-z\asymp 2^{-j}$ and use (17), for cost at most $C\sqrt D\,H\sum_j(1+j)2^{-j/2}$. When $a=2$ the first dyadic sum has $O(H)$ terms of order one, and the second is $O(H)$. For $a\ge5/2$ the total is $O(\tau^{2-a})$ after factoring out $\sqrt D$ (at $a=5/2$, $H^2\lesssim\tau^{-1/2}$). This proves (10).

## 5. Overlap lower bound

We now work on disjoint test sets. Fix small $T$ and take $t$ sufficiently small depending on $T$. Write
$$
             \sigma=c_4\sqrt{t/D}
$$
with a sufficiently small dimensional $c_4$, so that $\sigma\ll\lambda\tau$ for all sufficiently small $t$. Use dyadic pairs $r,\ell$ with
$$
                  \tau\le r,\qquad 16 r\le \ell\le1/2.
$$
For every such pair, take all points with
$$
 r\le z\le 3r/2,\quad 0\le w\le\lambda/4,\quad
 |u_i|\le\eta/4,\quad
 \sigma/(8\ell)\le\delta\le3\sigma/(16\ell),\quad e\in S^2.
 \tag{18}
$$
They lie in $K$ by (6), since $F(x)\le z+\lambda/4$ and $\lambda\ll\alpha\eta$. They have volume $\gtrsim D\,r^3\sigma/\ell$ per pair. These sets are disjoint by their $z$ and $\delta$ intervals.

First, on (18),
$$
                     V_T^K(y)/T\gtrsim r^{-a}.
 \tag{19}
$$
Use caps
$$
                      z-n\cdot X\le c_5\tau,\qquad n\in S^{p-1}.
$$
Their volume is $\le T/2$ for sufficiently small fixed $c_5$ and then sufficiently small $T$: the section at height $z$ lies in a ball of radius $z+C_3\eta$ cut at height at most $c_5\tau+C_3\eta$, of volume $O((c_5\tau+C_3\eta)^{1+a})$ by elementary slicing. For all normals with $|n-e|\le c_6\sqrt{\tau/r}$, the cap contains $y$: by (7), $z-n\cdot X\le z|n-e|^2/2+O(\eta)$, and $c_6$ can be chosen small after $c_5$. In $\mathcal C$, the union of these caps includes heights $s\in[1/2,3/4]$, radial lengths in $[s-c_5\tau/2,s]$, and directions in this spherical patch with nonnegative $w$-coordinate (use the direction itself as $n$). Its volume is $\gtrsim\tau(\tau/r)^a=T r^{-a}$, proving (19).

Second, on (18),
$$
                      V_t^K(y)/t\gtrsim \ell/r.
 \tag{20}
$$
For $n\in S^2$, use
$$
                  z+w-n\cdot x+\sigma z/\ell^2\le \sigma/\ell .
$$
In this cap $z\le\ell$ and $\delta\le\sigma/\ell\le\lambda$, so by (7) the flat variables $(w,u)$ range over volume $O(D)$. For given $z,w,u$, the $x$-section lies in a three-ball of radius $z+w\lesssim\ell$ cut at height at most $\sigma/\ell$, hence of volume $O(\ell(\sigma/\ell)^2)$. Including the height range gives total $O(D\sigma^2)\le t/2$ for $c_4$ small. For all $|n-e|\le c_7\sqrt{\sigma/(r\ell)}$, $y$ is in the cap since
$$
            z+w-n\cdot x=\delta+|x|\,|n-e|^2/2,\quad z\le 3\ell/32 .
$$
In the union of these caps take heights $s\in[\ell/4,\ell/3]$, the same $(w,u)$ ranges as in (18), gaps $0\le\delta'\le\sigma/(4\ell)$ and all $x$-directions in this spherical patch, again taking the direction itself as $n$. These points lie in $K$ for the same reasons as (18). The union has volume at least a constant times
$$
             D\,\ell\,\ell^2(\sigma/\ell)\,\frac{\sigma}{r\ell}
                     =D\sigma^2\ell/r\asymp t\ell/r,
$$
which proves (20).

By (2), (18)–(20), each pair contributes at least
$$
                  c D\sigma\, r^{2-a}
$$
to $I$. If $a=2$ there are $\gtrsim H^2$ pairs. If $a>2$ take just the smallest dyadic $r\ge\tau$, with $\gtrsim H$ choices of $\ell$. Thus
$$
 I\gtrsim \sqrt{Dt}\,
 \begin{cases}
 H^2,&a=2,\\
 H\tau^{2-a},&a>2 .
 \end{cases}
$$
By (2) and (10), $J$ is smaller than this lower bound by a factor of at least order $H$ for all sufficiently small $t$ depending on $T$, uniformly over the coverings.

## 6. Rescaling and regularization

The volume of $K$ is bounded above and below by dimensional constants. Applying a homothety to achieve volume one and scaling $t,T$ by the same **volume** multiplier preserves the ratio and the logarithmic order. We may take $t<T^2$ before this normalization.

The use of polytopes or of smooth bodies in the theorem follows without continuity assumptions on the selected coverings. After fixing $T,t$ as above but before homothety, approximate $K$ from outside by $K'\supset K$ with $\Delta=|K'\setminus K|$ arbitrarily small. All the halfspaces in (19) and (20) retain their original budgets when $\Delta<t/2$, because we arranged half the budget. Hence the same lower estimate holds by (2). On $K$, $W_t(K')\cap K\subset W_t(K)$ and $V_{CT}^{K'}(y)\le V_{CT}^K(y)+\Delta$, by restricting witnessing halfspaces. The cost in the upper estimate for $J$ is therefore $O(\Delta/T)$, including the new region, and can be made negligible. This applies to outer polyhedral approximations, and also to smooth outer approximations with positive curvature. For the latter, given a bounded outer polytope $\{l_j\le0:1\le j\le N\}$ with affine defining functions, use
$$
                  N^{-1}\sum_{j=1}^N \exp(b l_j)\le1 .
$$
As $b\to\infty$ these outer approximations have volume tending to that of the polytope, by the bound $l_j\le(\log N)/b$ and boundedness of a fixed enlarged polytope. The Hessian of the defining function is positive definite as the normals span, and its boundary gradient is nonzero by strict feasibility. Renormalize as above. This finishes the proof.
