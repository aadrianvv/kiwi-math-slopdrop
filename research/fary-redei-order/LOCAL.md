# The Fáry–Rédei inequality locally at simplices

Research draft. Proposed proof, pending independent review.

## 1. Result and normalization

For a convex body $K$ in dimension $n\ge2$ put
$$
 d(K)=1-\frac{|K|}{\min\{|S|: S\supset K,\ S\text{ an }n\text{-simplex}\}},\qquad
 H(K,p)=\operatorname{conv}(K-p,p-K).
$$
**Theorem.** In each fixed dimension there are $\epsilon_n,c_n>0$ such that, if $d(K)\le\epsilon_n$, then
$$
 \min_{p\in K}\frac{|H(K,p)|}{|K|}
 \le \binom n{\lfloor n/2\rfloor}\big(1-c_n d(K)\big). \tag{1}
$$
Thus the sharp conjecture of Fáry and Rédei (1950) holds locally with strictness off simplices. The planar inequality is already known. See [Artstein-Avidan, Einhorn, Florentin and Ostrover, *On Godbersen's conjecture*, (4), Conjecture 1.2 and Lemma 2.1](https://arxiv.org/pdf/1408.2135) for the problem, its unbalanced extension and the simplex value. We do not assert global sharpness in higher dimensions. This proof is independent of the [order bound](PROOF.md).

The local parameter is affine invariant: a sequence tends to simplices in this sense precisely when, after invertible affine maps, it converges in Hausdorff distance to a fixed simplex. One direction follows by enclosing the approximants in arbitrarily small outer homothetic enlargements and using volume continuity, and the reverse follows from the normalization below. The conclusion is for the **minimum**, not necessarily at the centroid of $K$. For even $n$ we will use the centroid of an enclosing simplex, and for odd $n$ allow a first-order shift.

The minimum defining $d$ exists: if the body contains a ball of radius $r>0$, the volume of a containing simplex bounds the distance of any vertex to the ball center by considering the cone over a central disk. Thus compactness applies. Put $N=n+1$ and normalize such a simplex to
$$
 S=\{x\in\mathbb R^N:x_i\ge0,\ \textstyle\sum_i x_i=1\},\qquad p_0=\mathbf1/N.
$$
Every facet barycenter of $S$ belongs to $K$. Otherwise on the facet $x_i=0$ choose an affine function $\ell$ positive at its barycenter and strictly negative on its compact contact set with $K$ (use a constant if empty). Extend homogeneously to the other coordinates. Replacing $x_i\ge0$ by $x_i\ge t\ell(x_{\widehat i})$ preserves containment for small $t>0$ by compactness. Its volume ratio is $\prod_{j\ne i}(1+t\ell(e_j))^{-1}$ by the intercepts on the edges from $e_i$, with strictly negative derivative at zero, impossible.

For this simplex the projection $x\mapsto x-p\sum x_i$ maps the unit $\ell_1$ ball onto $H(S,p)$. Each of its $2^N$ facets has area $|S|$, and the projected area factor on the facet of sign $\sigma$ is $|\sigma\cdot p|$, by adjoining the projection direction $p$ to a tangent unit parallelepiped and using $\sum p_i=1$. The boundary covers the projection twice almost everywhere. The half-sum of the projected areas is convex in $p$ and invariant under permutations, hence minimized at $p_0$, where division by $|S|$ gives
$
 \frac1{2N}\sum_{j=0}^N\binom Nj |2j-N|=\binom{N-1}{\lfloor(N-1)/2\rfloor}
$
by telescoping the binomial differences.

If (1) fails, there is a sequence of such normalized bodies with $d=d(K)>0$ tending to zero and
$$
 \frac{|H(K,p)|}{|H(S,p_0)|}\ge 1-d-o(d)\quad(p\in K). \tag{2}
$$
Here $|H(S,p_0)|/|S|$ is the quoted simplex value. Necessarily $K\to S$ in Hausdorff distance: any fixed-size omission has positive volume bounded below, by compactness or a separating cap. In particular for every fixed vector $w$ of coordinate sum zero, $p=p_0+d w$ lies in $K$ eventually. All limits below are on this sequence, in fixed dimension. Estimates may depend on a fixed $w$.

## 2. Facets and radial losses

Use $|x|_1=\sum |x_i|$ and $\pi_p(x)=x-p\sum_i x_i$. Write $D=\mathbb R_+K$. Then $H(K,p)$ consists of $\pi_p(X-Y)$ with $X,Y\in D$ and $|X|_1+|Y|_1=1$.

The facets of $H_0=H(S,p_0)$ have equations $s\cdot y=1$, with $s=1_A-1_B$ where $A,B$ are disjoint of size $m$:
* if $n=2m$, one index $j$ is omitted;
* if $n=2m-1$, none is omitted.

Indeed the polar in the zero-sum space is the section of $[-1,1]^N$ by that space, with precisely those vertices. The facets have equal cone probability by permutations. On the indicated facet write
$$
 y=\pi_{p_0}(u-v),\qquad
 u,v\ge0,\quad \operatorname{supp}u\subset A,\quad \operatorname{supp}v\subset B,\quad
 |u|_1+|v|_1=1. \tag{3}
$$
In even dimension this is a simplex parametrization, hence unique. In odd dimension the entire freedom is to replace $u,v$ by $u+t1_A,v-t1_B$ preserving nonnegativity. The choice $\min_{b\in B}v_b=0$ partitions the facet up to null sets into $m$ equal-area simplices, each omitting one $B$ coordinate. Indeed the kernel direction just described is transverse to each of these coordinate faces and their relative interiors project disjointly; permutations of $B$ give equal areas.

Take $y$ uniform on a uniformly chosen facet, and $\rho=\rho(y)$ such that $\rho y\in\partial H(K,p)$ on the given ray. Write $\rho y=\pi_p(X-Y)$ as above. Set
$$
 \tau=|X|_1-|Y|_1,\qquad
 \ell=1-s\cdot(X-Y)=\sum_i(1-s_i)X_i+(1+s_i)Y_i\ge0.
$$
Then
$$
 1-\rho=\ell+d\tau s\cdot w. \tag{4}
$$
There exists a choice $(u,v)$ in (3) with
$$
 |X-u|_1+|Y-v|_1\le C_w(\ell+d), \tag{5}
$$
and at $w=0$ the bound is $C\ell$. To see this, the coordinates of $X$ outside $A$ and of $Y$ outside $B$ sum to at most $\ell$. For any initial representation $u_*,v_*$,
$$
 X-Y=\rho(u_*-v_*)+\gamma\mathbf1+d\tau w .
$$
At an omitted coordinate this gives $|\gamma|\le \ell+d\|w\|_\infty$. In odd dimension nonnegativity gives $\gamma$ in $[-\min_A u_*,\min_B v_*]$ up to errors $O_w(\ell+d)$, by (4) and the off-group bounds. Clipping to that interval and using the resulting shift proves (5).

By Hausdorff convergence $\rho\to1$ uniformly. Volume ratio is $\mathbb E\rho^n$ by conical integration on the facets. Since $1-\rho\ge-O_w(d)$, (2) implies
$$
 \mathbb E|1-\rho|=O_w(d),\qquad n\mathbb E(1-\rho)\le d+o_w(d). \tag{6}
$$
Indeed the positive part first has expectation $O_w(d)$ by the estimate for $1-\rho^n$, and uniform convergence then makes its Taylor remainder $o_w(d)$ in mean. Also $\ell\le |1-\rho|+O_w(d)$. All choices in (5) may be used pointwise: we will minimize the resulting lower bounds over the fiber (3).

## 3. Which cuts of the enclosing simplex matter

Represent $K$ in $S$ by all its valid inequalities $c\cdot x\ge0$ normalized by $\max_i c_i=1$. This includes the coordinates; any separating affine inequality has this form on $S$ after normalization, since $K$ has interior. For those cutting $S$, put $h=-\min c_i>0$. Uniformly $h\le\epsilon=o(1)$, by using a point of $K$ tending to the vertex at that minimum (if its coordinate is at least $1-\xi$, then $h\le\xi/(1-\xi)$). Take $\eta=\epsilon^{1/4}$.

Call a cutting inequality steep if, besides a coordinate $c_l=1$, another $c_j\ge\eta$ occurs. We claim that points of $S$ excluded by **any** steep inequality have total relative volume $o(d)$. This step prevents concentration at thin lower-dimensional strata.

Group witnesses by the three distinct indices $l,j,t$ with $c_t=-h$. Fix a set $A$ of size $m$ containing $t$ but not $l,j$, possible in both parity cases, and fix any corresponding facet of §2. Freeze $x_r$ for $r\in A\setminus\{t\}$, writing this tuple as $z$. Let $H(z)$ be the supremum of $h$ of witnesses excluding some $x\in S$ with these frozen coordinates, or zero if none. These functions can be taken measurable: strict violation is a countable union of closed violations with margin at least $1/k$, and the feasible coefficient and point sets are bounded and closed when the positive height is also bounded below. Any excluded point in this group satisfies $x_l\le H(z)$, $x_j\le H(z)/\eta$. Integrating in simplex coordinates omitting $x_t$ gives a relative volume bound
$$
 C\int H(z)^2/\eta\,dz. \tag{7}
$$

On the chosen facet use the simplex chart (3) (in odd dimension with one $B$ coordinate zero). Choose $u_{*,r}=x_r/16$ for the frozen indices and $u_{*,t}\in[1/2,5/8]$, distributing the rest freely on the available $B$ coordinates. The induced facet measure on these tuples dominates a fixed positive multiple of $dz$: the residual mass is bounded below and the linear coordinate changes have constant Jacobian. This includes a single remaining $B$ coordinate, and empty frozen tuples use unit mass. In odd dimension every other allowed representation can only *decrease* the $A$ coordinates by a common amount at most $1/16$, since $m\ge2$. Thus in either parity $u_t\ge7/16$. A witnessing inequality satisfies $\sum_{c_r>0}c_r x_r\le h$, so every such $u$ satisfies $c\cdot u\le h/16-7h/16$. At $w=0$, (5) and $c\cdot X\ge0$ now give $1-\rho=\ell\ge c_n' H(z)$ for some $c_n'>0$. By (6), $\int H(z)\,dz=O(d)$. As $H\le\epsilon$, (7) is $o(d)$, proving the claim after the finitely many groups.

For index $i$ define on the nonnegative orthant of the other $n$ coordinates
$$
 Q_i(x)=\sup\big(\{0\}\cup\{-\sum_{j\ne i}c_j x_j:c_i=1,\ c\text{ a non-steep cutting inequality}\}\big).
$$
These functions are nonnegative, convex, homogeneous of degree one, $\eta$-Lipschitz for $|\cdot|_1$, and $Q_i(\mathbf1)=0$ by the facet barycenter condition. For every $X\in D$, $X_i\ge Q_i(X_{\widehat i})$. We sometimes drop the hat for vectors zero at $i$.

Let $Z$ have $n$ independent standard exponential coordinates and put $q_i=Q_i/d$. Uniform $x\in S$ violates the $i$th regular condition with probability
$$
 \mathbb E_y[1-(1+Q_i(y))^{-n}]\le n\mathbb E_y Q_i(y)=\mathbb E Q_i(Z),
$$
using $y=x_{\widehat i}/(1-x_i)$ uniform on the opposite facet and independent of $x_i$, of density $n(1-x_i)^{n-1}$. The last equality uses independent exponential normalization (sum independent of normalized vector, of mean $n$). Hence
$$
 \sum_i F_i\ge 1-o(1),\qquad F_i=\mathbb E q_i(Z). \tag{8}
$$

On the other hand (4), (5) and the Lipschitz bounds imply
$$
 \frac{1-\rho}{d}\ge
 \min_{(u,v)\text{ in }(3)}
 \left[
 \sum_{i\notin A}(1-s_i)q_i(u)+
 \sum_{i\notin B}(1+s_i)q_i(v)
 + (|u|_1-|v|_1)s\cdot w
 \right] - e(y), \tag{9}
$$
where $\mathbb E |e(y)|=o_w(1)$. Indeed the total error is bounded by $C_w(\eta+d)(|1-\rho|+C_w d)/d$.

## 4. Exponential spacings; even dimension

For a function $q=q_i$ and $Z$ as above use a uniform permutation of its $n$ coordinates; let $S_j$ consist of the first $j$ and $v_j=1_{S_j}/j$. With independent standard exponentials $E_j$, independent of the permutation,
$$
 Z\ \stackrel{\rm law}=\ \sum_{j=1}^n E_j v_j.
$$
This follows by sorting in decreasing order: the gap after position $j$ has rate $j$, independently, including the last gap to zero, by the joint density. Put $Q^{(j)}=\mathbb E q(v_j)$, adding subscript $i$ as needed. These numbers are nonincreasing by Jensen since $\mathbb E(v_j\mid S_{j+1})=v_{j+1}$, and $Q^{(n)}=0$.

Suppose $n=2m$. Use $w=0$ in (9). Multiplying the facet expectation by $n$ is equivalent, by homogeneity, to taking the $n$ simplex coordinates before normalization as independent exponentials. For each $i$ the average coefficient $(1-s_i)$ is one and conditional on any nonzero coefficient the $A$ set is uniform of size $m$ among the other $n$ indices. Similarly for the second sum. Thus (6), (9) give
$$
 2\sum_i L_i\le1+o(1),\qquad L_i=\mathbb E q_i\Big(\sum_{j\le m} E_j v_j\Big).
$$
Conditioning on $S_m$ gives $L_i\ge m Q_i^{(m)}$. By subadditivity,
$$
 F_i\le L_i+\sum_{m<j<n}Q_i^{(j)}
 \le (2-1/m)L_i.
$$
This contradicts (8). This includes $n=2$: then $m=1$, the frozen tuple in §3 is empty, and the last spacing sum is empty.

## 5. Odd dimension: optimizing on the flat fiber

Now $n=2m-1$, $m\ge2$. With a uniform ordered partition $A,B$ of $[N]$ into halves, form $U_0,V_0$ independently on $A,B$: each has a uniformly chosen zero coordinate in its group, with independent standard exponentials on the remaining $m-1$ positions and zero off the group. Independently take a standard exponential $E$. Set
$$
 U=U_0+\theta E\,1_A/m,\qquad V=V_0+(1-\theta)E\,1_B/m,\qquad 0\le\theta\le1.
$$
After dividing by the sum of all $n$ exponentials this gives exactly the fiber of a uniform point of the indicated facet. Indeed $\theta=1$ gives independent exponentials on $A$ by the memoryless minimum decomposition, and omits a uniform $B$ coordinate. All choices of $\theta$ have the same projection. Thus again the factor $n$ in (6) is absorbed by working before normalization, since the fiber minimum is homogeneous.

For fixed $w$ let $\theta$ minimize the expression in the square brackets of (9) with $U,V$ in place of $u,v$. Take the midpoint of the interval of minimizers, a measurable choice by continuity and one-dimensional minimization, equivariant under interchanging the two groups and replacing $\theta$ by $1-\theta$. Define
$$
 L_i(w)=\mathbb E[q_i(U)\mid i\in B],\qquad
 R_i(w)=\mathbb E[\theta E q_i(1_A/m)\mid i\in B].
$$
Since $\Pr(i\in B)=1/2$, (6), (9) give
$$
 2\sum_i L_i(w)+\mathbb E[(|U|_1-|V|_1)s\cdot w]\le1+o_w(1). \tag{10}
$$

Conditional on $i\in B$, $A$ is uniform among $m$-sets of the $n$ other coordinates. In the notation of §4 we may realize $S_m=A$, $U_0=\sum_{j<m} E_j v_j$, $E_m=E$, by sorting in $A$, and complete the remaining permutation and exponentials independently. Then $U=U_0+\theta E_m v_m$. Jensen conditional on $A$, and nonnegativity, give
$$
 D_i(w):=L_i(w)-(m-1)Q_i^{(m)}-R_i(w)\ \ge0.
$$
Use subadditivity on $Z=U+(1-\theta)E_m v_m+\sum_{j>m}E_jv_j$ to obtain
$$
 F_i\le L_i(w)+Q_i^{(m)}-R_i(w)+\sum_{m<j<n}Q_i^{(j)} .
$$
Consequently
$$
 2L_i(w)-F_i\ge
 D_i(w)+2R_i(w)+\sum_{m<j<n}(Q_i^{(m)}-Q_i^{(j)}). \tag{11}
$$
The terms on the right are nonnegative; no independence of $\theta$ from the spacings is used.

Taking $w=0$ in (10), we see from (8) and (11) that all terms on the right of (11) tend to zero. All $Q_i^{(m)}$ are bounded, and some $i$ has $Q_i^{(m)}$ bounded away from zero on a subsequence since $L_i(0)=(m-1)Q_i^{(m)}+o(1)$ and $\sum_i 2 L_i(0)\to1$. Fix such an $i$. Pass to a subsequence on which the values
$$
 a_A=q_i(1_A/m),\qquad A\subset[N]\setminus\{i\},\quad |A|=m
$$
all converge; write $\alpha_A$ for their limits. Some $\alpha_A>0$.

## 6. Propagation of positive values

We prove for $m\ge3$ that there exists $l\ne i$ with
$$
 \alpha_A>0\quad\text{for every }A\text{ containing }l\text{ and avoiding }i. \tag{12}
$$
For a set $C$ of size $m$ or $m+1$ among the indices other than $i$, put $v_C=1_C/|C|$. Choose a linear function $b_C$ on the corresponding coordinate space supporting $q_i$ from below with equality at $v_C$. Such a function exists by the defining supremum of linear functions, taking a closure if needed. In statements about $w=0$ we condition on a fixed $A$ avoiding $i$ and write $\mathbb E_A$ for expectation there.

For $C=A$, or $C$ of size $m+1$ containing $A$, we have
$$
 q_i(v_A)-b_C(v_A)\to0. \tag{13}
$$
For the larger $C$ this follows because these nonnegative errors average to $Q_i^{(m)}-Q_i^{(m+1)}\to0$ by (11) and averaging over the $m$-subsets in $C$. Here $m+1<n$ as $m\ge3$. In particular all the values at these barycenters are bounded. The conditional Jensen errors in $D_i(0)$ individually tend to zero; $\mathbb E_A U=(m-1+\mathbb E_A\theta E)v_A$. Hence
$$
 \mathbb E_A[q_i(U)-b_C(U)]\to0,\qquad
 \mathbb E_A q_i(U)=(m-1)\alpha_A+o(1), \tag{14}
$$
where the second relation also uses $R_i(0)\to0$.

The coefficients of $b_C$ on $A$ are bounded. Otherwise divide such a restricted vector by its norm and take a nonzero limit. Its coefficient sum is zero by (13), so some coefficient is positive. The limiting form applied to $U_0$ is then bounded below by a positive number on an event of fixed positive probability: take the corresponding exponential large, the others small, with the omitted coordinate elsewhere. Taking $E$ small ensures the same for $U$ regardless of $\theta$. This contradicts the bounded expectation in (14) since $q_i(U)\ge\max(0,b_C(U))$. We may now assume all coefficient vectors converge, taking a further subsequence.

If $\alpha_A>0$, $\mathbb E_A\theta E\to0$ by $R_i(0)\to0$. Thus $U$ may be replaced by $U_0$ when evaluating these bounded linear forms in $L^1$. By (14) all the limiting restrictions $b_C|_A$ agree: their pairwise differences vanish almost surely on $U_0$, whose support spans the coordinate space. The common limiting form is nonnegative on the support of $U_0$ by (14) and $q_i\ge0$. In particular its coefficients are nonnegative, and their mean is $\alpha_A$ by (13). Choose an index $l$ of a positive coefficient.

If $A'$ is obtained by exchanging one element other than $l$, use $C=A\cup A'$. Its limiting form still has a positive coefficient at $l$ on $A'$. As in the preceding boundedness argument, this forces $\liminf\mathbb E_{A'}q_i(U)>0$, independently of the chosen $\theta$. Thus $\alpha_{A'}>0$ by (14), and its common form has the same positive coefficient at $l$. All $m$-subsets containing $l$ and avoiding $i$ are connected by these exchanges. This proves (12).

## 7. Choosing the center

For $m\ge3$ take $w=\tau(e_i-e_l)$ with $\tau>0$ small and fixed. Then $s\cdot w=-2\tau$ on the event $\mathcal A=\{i\in B,\ l\in A\}$, is its opposite on the reversed event, and is zero otherwise. For $n=3$ ($m=2$), bypass §6: simply take one $A_*$ with $\alpha_{A_*}>0$, let $\mathcal A=\{A=A_*\}$, and put $w=-(2\tau/N)s_*$ for its sign vector. The same conclusion holds since the three sign vectors up to reversal in dimension $N=4$ are pairwise orthogonal.

For some $\alpha>0$ we have $q_i(v_A)\ge\alpha$ on $\mathcal A$ eventually. For the **new** minimizing $\theta$ of §5 write $P=\Pr(\mathcal A)>0$ and $J=\mathbb E[\theta E\mathbf1_{\mathcal A}]$. Then $R_i(w)\ge2\alpha J$. Also
$$
 \mathbb E[(|U|_1-|V|_1)s\cdot w]=4\tau(P-2J),
$$
since the two group contributions are equal under reversal, the unshifted masses have equal means conditional on each partition, and their difference gains $(2\theta-1)E$. Equations (8), (10) and (11) imply
$$
 1+o_w(1)\ \ge\ 1-o(1)+4\alpha J+4\tau(P-2J).
$$
Choosing $0<\tau<\alpha/2$ yields a contradiction. This completes the proof of (1).
