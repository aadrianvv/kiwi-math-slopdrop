# The sharp local unbalanced join inequality, at one common center

Research draft. Proposed proof, pending independent review.

This strengthens the [local balanced theorem](LOCAL.md) in dimensions $n\ge3$. We give the argument including the changes at noncentral resonances. It does not use the global order estimates.

## 1. Statement

Let $N=n+1$, $n\ge3$, and $K$ be a convex body with centroid $g_K$. Define
$$
 d=d(K)=1-\frac{|K|}{\min\{|S|:K\subset S,\ S\text{ an }n\text{-simplex}\}},\quad
 f_a(K,p)=\frac{|\operatorname{conv}(a(K-p),b(p-K))|}{|K|},
 \quad b=1-a.
$$
**Theorem.** For each $n\ge3$ there is $\epsilon_n>0$ such that whenever $d\le\epsilon_n$, simultaneously for all $0\le a\le1$,
$$
 f_a(K,g_K)\le M_n(a):=\max_{0\le j\le n}\binom nj a^j b^{n-j}. \tag{1}
$$
There is strict inequality if $K$ is not a simplex and $1/N<a<1-1/N$. On $[2/N,1-2/N]$ the right side may be multiplied by $1-d/(2n)$. For $a\le1/N$ or $b\le1/N$ there is equality for every convex body, without a local hypothesis.

This treats [Artstein-Avidan, Einhorn, Florentin and Ostrover, *On Godbersen's conjecture*, Conjecture 1.2](https://arxiv.org/pdf/1408.2135#page=2) **locally**, and uses one specified center rather than choosing it according to the weight. Their Lemma 2.1 gives $M_n(a)$ for a simplex at its centroid. The case $a=b$ is the original Fáry–Rédei question. No general sharp bound in higher dimensions is asserted. The parameter $d\to0$ means Hausdorff convergence to a simplex after affine normalization as in [the local balanced proof](LOCAL.md).

## 2. Only finitely many weights

First translate $g_K$ to zero. Then $-K\subset nK$: for any unit direction with supports $h=h_K(u)$ and $h'=h_K(-u)$, a uniform $X\in K$ satisfies
$$
 \Pr(h-u\cdot X\ge t(h+h'))\ge(1-t)^n\qquad(0\le t\le1),
$$
by contracting toward a point at the opposite support. Integrating gives $h\ge(h+h')/N$. This proves the endpoint assertion since $M_n(a)=b^n$ for $a\le1/N$, and symmetrically at the other end.

For any fixed interior center $p$, the log volume of the hull of $e^t(K-p)$ and $p-K$ is convex in $t$. Indeed for polytopes triangulate the facets at any parameter using vertices and take pyramids from zero. Each pyramid continues at every parameter by scaling the positive-copy vertices, choosing a label at a tie. The cones do not change, so interiors remain disjoint; these pyramids are still contained in the new hull. The sum of their volumes is a positive sum of exponentials, hence log convex. The hull volume is the supremum of these sums, by equality at the starting parameters. Polytope approximation proves the general case.

Take $t=\log(a/b)$. After division by $b^n$, the log of the right side of (1) is a maximum of affine functions, linear between successive **resonances** $a=k/N$, $1\le k\le n$, by the binomial ratios. Thus it suffices to prove
$$
 f_{k/N}(K,g_K)\le (1-d/(2n)) M_n(k/N),\qquad 2\le k\le N-2. \tag{2}
$$
This also explains strictness on the two transition intervals without claiming a uniform relative gain there. For $n=2$ the endpoint and interpolation arguments alone give (1) for every $K$, as expected from the known planar result; we do not use (2) there.

## 3. Contradiction setup and facets

Fix $k$, put $l=N-k$, and by symmetry take $2\le k\le l$. From now on $a=k/N,b=l/N$. Suppose (2) fails arbitrarily close to simplices. Normalize minimum-volume enclosing simplices to
$$
 S=\{x\in\mathbb R_+^N:\ \sum x_i=1\},\qquad p_0=\mathbf1/N .
$$
Thus $K\subset S$, with $d>0$ tending to zero and $K\to S$. Every facet barycenter lies in $K$: these normalization facts are proved in [§1 of the local balanced proof](LOCAL.md) by compactness and varying one bounding plane. Write $p=g_K=p_0+d w$. Then $w$ has coordinate sum zero and is bounded by the first-moment formula for the set removed from $S$.

Let $H,H_0$ be the hulls at $(K,p)$ and $(S,p_0)$ respectively, in the zero-sum space. The counterexample assumption reads
$$
 |H|/|H_0|\ge1-(1+1/(2n))d . \tag{3}
$$
Use $D=\mathbb R_+K$, $|x|_1=\sum |x_i|$ and $\pi_p(x)=x-p\sum x_i$. Then $H$ is formed by $\pi_p(aX-bY)$ for $X,Y\in D$, $|X|_1+|Y|_1=1$.

The polar of $H_0$ in the zero-sum space is the box $[-1/b,1/a]^N$ intersected with that space. Its vertices are $s=1_A/a-1_B/b$ for ordered partitions of $[N]$ of sizes $k,l$: all but at most one coordinate must be at an endpoint, and the resonance forces the last one there too. On the facet $s\cdot y=1$ write
$$
 y=\pi_{p_0}(a u-b v),\quad
 u,v\ge0,\quad \operatorname{supp}u\subset A,\quad
 \operatorname{supp}v\subset B,\quad |u|_1+|v|_1=1. \tag{4}
$$
The entire fiber is given by $u\mapsto u+t1_A/a,\ v\mapsto v-t1_B/b$ subject to nonnegativity (the sum is unchanged since $k/a=l/b$). Taking $\min_B v=0$ gives $l$ equal-area simplex charts with disjoint interiors, each omitting a $B$ index. Indeed the projection has that one-dimensional kernel on differences and each such coordinate face is transverse. The cone over one chart from zero has volume $a^k b^{l-1}|S|/N$ by scaling the vectors $e_i-p_0$ of an ordinary pyramid to a facet of $S$. Summing gives $|H_0|/|S|=\binom nk a^k b^{l-1}=M_n(a)$, as used in (3).

Choose a uniform partition, then uniform $y$ in that facet, and let $\rho y$ be the corresponding radial boundary of $H$. Write $\rho y=\pi_p(aX-bY)$ as above. Put
$$
 \tau=a|X|_1-b|Y|_1,\qquad
 \ell=1-s\cdot(aX-bY)=\frac1b\sum_{i\in B}X_i+\frac1a\sum_{i\in A}Y_i.
$$
Thus
$$
 1-\rho=\ell+d\tau s\cdot w,\qquad
 |X-u|_1+|Y-v|_1\le C(\ell+d) \tag{5}
$$
for some representation (4). Indeed for an initial representative $u_*,v_*$ we have
$aX-bY=\rho(a u_*-b v_*)+\gamma\mathbf1+d\tau w$. The off-group coordinates are $O(\ell)$, and $|1-\rho|=O(\ell+d)$. Hence $\gamma$ lies within $O(\ell+d)$ of $[-a\min_A u_*,b\min_B v_*]$. Clip it to that interval and use the fiber shift. Constants hereafter may depend on the fixed dimension.

Since $\rho\to1$ uniformly, $1-\rho\ge-O(d)$ and $\mathbb E\rho^n=|H|/|H_0|$ by conical integration, (3) implies
$$
 \mathbb E |1-\rho|=O(d),\qquad n\mathbb E(1-\rho)\le(1+1/(2n))d+o(d). \tag{6}
$$
Indeed the positive part has expectation $O(d)$ by the same estimate for $1-\rho^n$, and the Taylor remainder then has expectation $o(d)$.

## 4. Cuts and the centroid expansion

Use all valid homogeneous inequalities $c\cdot x\ge0$ of $K$ cutting $S$, normalized by $\max c_i=1$. They suffice by separation. Write $h=-\min c_i>0$; uniformly $h\le\epsilon=o(1)$ by $K\to S$, testing near the vertex at the minimum. Put $\eta=\epsilon^{1/4}$. A cut is steep if a second coefficient is at least $\eta$.

The union of portions removed by steep cuts has relative volume $o(d)$. We spell out the estimate since losses may concentrate. Group the witnesses by three distinct indices $r,j,t$ with $c_r=1$, $c_j\ge\eta$, $c_t=-h$. Choose $A$ containing $t$ but not $r,j$, possible as $l\ge2$. Freeze $z=(x_s:s\in A\setminus\{t\})$. For each $z$ let $L(z)$ be the supremum of heights of witnesses excluding some $x$ with these frozen coordinates (zero if none). This is measurable by compact projection after imposing positive lower bounds on the height and the violation, and taking countable unions. The excluded fiber has $x_r\le L(z)$ and $x_j\le L(z)/\eta$, so the relative volume is at most $C\int L(z)^2/\eta\,dz$.

In one of the charts with a $B$ index zero choose $u_{*,s}=x_s/16$ on the frozen coordinates, $u_{*,t}\in[1/2,5/8]$, distributing the rest freely on the remaining $B$ coordinates. Uniform facet measure in this portion dominates a fixed positive multiple of $dz$ after integrating the free variables: the chart has constant Jacobian and the remaining mass is bounded below, also when just one $B$ coordinate remains. On the whole fiber, $u$ can only decrease from $u_*$ by a common amount at most $1/16$, since $k\ge2$. Thus $u_t\ge7/16$. A witnessing cut has $\sum_{c_s>0}c_s x_s\le h$, so $c\cdot u\le h/16-7h/16$. Since $c\cdot X\ge0$, (5) gives $L(z)\le C(|1-\rho|+d)$ there. By (6), $\int L(z)\,dz=O(d)$. Together with $L\le\epsilon$ this proves the claim after finitely many groups.

For each $i$ let $Q_i$ be the supremum of zero and all linear forms $-\sum_{j\ne i}c_j x_j$ from non-steep cuts with $c_i=1$, on the nonnegative orthant of the other $n$ coordinates. These nonnegative convex homogeneous functions are $\eta$-Lipschitz in $\ell_1$, satisfy $Q_i(x)\le\epsilon |x|_1$ and vanish at $\mathbf1$ by facet barycenter contact. A point $X$ in $D$ satisfies $X_i\ge Q_i(X_{\widehat i})$; we drop the hat on vectors zero at $i$.

Let $Z$ have $n$ independent standard exponential coordinates, $q_i=Q_i/d$, and put
$$
 F_i=\mathbb E q_i(Z),\qquad
 b_{ij}=\mathbb E[q_i(Z)(Z_j-1)]\ (j\ne i),\quad b_{ii}=0,\quad
 b_i(C)=\sum_{j\in C} b_{ij}.
$$
The vector of coefficients is denoted by $b_i$, distinct from the scalar $b$. Since $|Z|_1$ has gamma law of shape $n$, independent of $Z/|Z|_1$, we have $\sum_j b_{ij}=F_i$.

We claim
$$
 \sum_i F_i=1+o(1),\qquad
 w=\frac1N\sum_i (F_i e_i-b_i)+o(1). \tag{7}
$$
For uniform $x\in S$ the event $\mathcal D_i=\{x_i<Q_i(x_{\widehat i})\}$ has probability
$$
 \mathbb E_y[1-(1+Q_i(y))^{-n}]
 =(1+O(\epsilon))n\mathbb E_y Q_i(y)=(1+O(\epsilon))d F_i,
$$
using $y=x_{\widehat i}/(1-x_i)$ uniform on the opposite facet and independent of $x_i$, whose density is $n(1-x_i)^{n-1}$. Hence all $F_i$ are bounded, as $\mathcal D_i$ is omitted by $K$. For $j\ne i$ the omitted first moment on $\mathcal D_i$ is
$$
 \mathbb E[x_j\mathbf1_{\mathcal D_i}]
 =n\mathbb E_y[y_j Q_i(y)]+o(d)
 =\frac dN(F_i+b_{ij})+o(d).
$$
The $i$th moment is $o(d)$ since $x_i\le\epsilon$ on the event.

Pairwise overlaps are $o(d)$. Indeed set $s=\sum_{r\notin\{i,j\}} x_r$, $u=x_i/s$, $v=x_j/s$, and freeze the other coordinates normalized by $s$. The density in $u,v$ is proportional to $(1+u+v)^{-N}$, independently of those normalized coordinates (by the simplex Jacobian or exponential representation). Let $a_i,a_j$ be the respective $Q$ values on the remaining normalized coordinates, setting both missing coordinates to zero. A simultaneous violation forces $u+v\le 2\max(a_i,a_j)/(1-\eta)$. If $a_i$ is the larger and positive, then $0\le u<a_i/2$, $0\le v<a_i/(2\eta)$ already ensures the $i$th violation by Lipschitz continuity. As $a_i\le\epsilon$, the density is comparable to a constant throughout both regions. Thus the joint probability is at most $C\eta$ times the sum of the single probabilities conditionally, also when $a_j$ is larger or both vanish. This proves the overlap assertion. The steep estimate and the first moment formula for the remaining body now give (7).

A useful bound follows by integrating by parts in each exponential coordinate:
$$
 b_i(C)=\mathbb E\sum_{j\in C} Z_j\partial_j q_i(Z)
 \le\mathbb E q_i(Z_C),\qquad i\notin C, \tag{8}
$$
where $Z_C$ vanishes off $C$. The inequality uses that the differential at a differentiability point supports the homogeneous convex function from below. Integration by parts is valid by Lipschitz continuity for each fixed body, the factor $Z_j$ at zero and exponential decay.

## 5. Random fibers and the signed shift

By (5), replacing $X,Y$ in the lower bounds for $\ell$ by $u,v$ costs at most $C\eta(\ell+d)$; replacing $\tau$ by $a|u|_1-b|v|_1$ in the shift costs at most $Cd(\ell+d)$ in (5). These errors are $o(d)$ in mean by (6). Thus a lower bound on $n\mathbb E(1-\rho)/d$, up to $o(1)$, is $n$ times the mean over facets and their uniform points of the fiber minimum in (4) of
$$
 \frac1b\sum_{i\in B}q_i(u)+\frac1a\sum_{i\in A}q_i(v)
 +(a|u|_1-b|v|_1)s\cdot w . \tag{9}
$$

Conditional on the partition, choose $U_0,V_0$ supported respectively on $A,B$ with one uniformly chosen zero in each group and independent standard exponentials in the other $k-1,l-1$ positions; choose everything independently. With one more independent standard exponential $E$ put
$$
 U=U_0+\theta E\,1_A/k,\qquad V=V_0+(1-\theta)E\,1_B/l,\qquad 0\le\theta\le1.
$$
After dividing by the sum of the $n$ exponentials this parametrizes the fiber of a uniform facet point. Indeed $\theta=1$ gives independent exponentials on $A$ by the memoryless minimum decomposition, omits a uniform $B$ coordinate, and every allowed shift is obtained since $a/k=b/l$. The sum is independent of the normalized variables and has mean $n$. Thus taking the expectation of the minimum with $U,V$ in place of $u,v$ automatically includes the factor $n$. Take a measurable minimizing $\theta$, for instance the left endpoint of the minimizing interval of the continuous convex function.

For each fixed $i$ use two group labels. The first means $C=A$ conditional on $i\in B$, with $r=k$, $Y_r=U$, $\theta_r=\theta$; the second means $C=B$ conditional on $i\in A$, with $r=l$, $Y_r=V$, $\theta_r=1-\theta$. When $k=l$ **keep both labels**. Write $\mathbb E_r$ for the respective conditional expectation, $\mathbb E_C$ for further conditioning on the particular group $C$, and let
$$
 v_C=1_C/r,\qquad
 L_r=\mathbb E_r q_i(Y_r),\qquad
 R_r=\mathbb E_r[\theta_r E q_i(v_C)],\qquad
 B_r=\mathbb E_r[\theta_r E b_i(C)]/r .
$$
Dependence on $i$ is suppressed. The first two terms of the averaged (9) contribute $\sum_i(L_k+L_l)$.

For the last term the contributions of $a|U_0|_1-b|V_0|_1-b E$ vanish in expectation since the conditional mean given the partition is constant and $\mathbb E s=0$. It remains to average $\theta E s\cdot w$. The expansion (7) gives
$$
 s\cdot(F_i e_i-b_i)
 =\begin{cases}
 -b_i(A)/(ab)&i\in B,\\
 b_i(B)/(ab)&i\in A.
 \end{cases}
$$
Thus the contribution from $i$ is $-B_k+\mathbb E_l[\theta E b_i(B)]/l$, which equals $-B_k-B_l+F_i/n$ since $B$ is a uniform $l$-subset of the other $n$ indices there. The error from (7) is $o(1)$ by integrability. In sum,
$$
 \frac{n\mathbb E(1-\rho)}d
 \ \ge\ \sum_i\left[L_k+L_l-B_k-B_l+\frac{F_i}n\right]-o(1). \tag{10}
$$

## 6. Paying for the shift

Fix $i$ and write $q=q_i$. If $S_j$ is the first $j$ indices of a random permutation of the $n$ coordinates other than $i$, $v_j=1_{S_j}/j$, and $E_j$ are independent standard exponentials independent of the permutation, then
$$
 Z\ \stackrel{\rm law}=\ \sum_{j=1}^n E_j v_j.
$$
Indeed in decreasing order, the gap after coordinate $j$ has rate $j$, independently, including the last gap to zero, as is seen directly from the joint density. The quantities $Q^{(j)}=\mathbb E q(v_j)$ decrease by Jensen since $\mathbb E(v_j\mid S_{j+1})=v_{j+1}$, and $Q^{(n)}=0$.

For either group label realize $S_r=C$, $E_r=E$ and $Y_r=\sum_{j<r}E_j v_j+\theta_r E_r v_r$ by sorting the $r-1$ nonzero exponentials in that group and taking its zero last. Complete the permutation and the remaining exponentials independently. No independence of $\theta_r$ from the spacings is needed. By Jensen given $C$,
$$
 D_C:=\mathbb E_C q(Y_r)-(r-1+\mathbb E_C\theta_r E)\,q(v_C)\ge0,\qquad
 D_r:=\mathbb E_r D_C=L_r-(r-1)Q^{(r)}-R_r.
$$
Completing $\theta_r$ to one gives the independent exponentials on $C$. By (8) and subadditivity,
$$
 b_i(C)\le \mathbb E_C q(Y_r)+(1-\mathbb E_C\theta_r E)q(v_C)
 = r q(v_C)+D_C .
$$
Multiply by $(\mathbb E_C\theta_r E)/r\in[0,1/r]$ and average to find
$$
 B_r\le R_r+D_r/r. \tag{11}
$$

On the other hand, completing *all* spacings and using subadditivity yields
$$
 F_i\le L_r+Q^{(r)}-R_r+\sum_{r<j<n}Q^{(j)} .
$$
Let $\Delta=Q^{(k)}-Q^{(l)}\ge0$, and $T=L_k+L_l-F_i-R_k-R_l$. The last inequality at $r=l$ gives
$$
 T\ge D_k+(k-1)\Delta,
$$
since the $k-1$ terms from $j=l$ through $n-1$ are bounded by $Q^{(l)}$. Applying it instead at $r=k$ gives
$$
 T\ge D_l-(l-k)\Delta,
$$
by bounding the terms $k\le j<l$ by $Q^{(k)}$ and $l\le j<n$ by $Q^{(l)}$. Take the weighted average with weights $1-1/l,1/l$ respectively. The coefficient of $\Delta$ is $k-2+1/l\ge0$, and $1-1/l\ge1/k$. Hence $T\ge D_k/k+D_l/l$, so by (11)
$$
 L_k+L_l-B_k-B_l\ge F_i .
$$
Equations (7) and (10) now imply
$$
 \frac{n\mathbb E(1-\rho)}d\ge1+\frac1n-o(1),
$$
contradicting (6). This proves (2) at each of the finitely many internal resonances; §2 then proves the theorem.
