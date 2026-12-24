# A sharp modulus threshold for images of Euclidean subsets in higher-dimensional and metric targets

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r469.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

Let $d\ge2$ be an integer and $0<s<d$. Let $\omega$ be continuous near $0$, positive for positive arguments, with $\omega(0)=0$ and $\omega(t)/t$ nondecreasing for small $t>0$. In particular it is strictly increasing there. We use “modulus $O(\omega)$” for the estimate
$$
d_Y(f(x),f(y))\le C\omega(|x-y|)
$$
at all sufficiently small distances on the domain of $f$. The domain can be an arbitrary subset of $\mathbb R^d$, not assumed open. No subadditivity of $\omega$ is imposed.

**Theorem.** The following threshold is exact:
$$
\int_{0+}\frac{dt}{\omega(t)^{s/d}}=\infty.
\tag{1}
$$

* If (1) holds and $Y$ is a doubling metric space, every map of modulus $O(\omega)$ from any $A\subset\mathbb R^d$ to $Y$ satisfies $\mathcal H^s(f(A))=0$.
* If (1) fails, **every** compact Ahlfors $s$-regular metric space $Y$ is the image of a compact $A\subset\mathbb R^d$ under a map of modulus $O(\omega)$.

Here doubling means that every ball is covered by a uniformly bounded number of balls of half its radius. By Ahlfors $s$-regularity we mean the existence of a probability measure $\nu$ with $\nu(B(y,r))\asymp r^s$ uniformly for $y\in Y$ and $0<r\le\operatorname{diam}Y$, taking $Y$ nonempty. The singleton case in the second clause is immediate.

In particular, for $1\le m<d$, condition (1) with $s=m$ is necessary and sufficient for **all** such maps into $\mathbb R^m$ to have Lebesgue-null image. If the integral converges one can map onto the entire unit cube. For
$$
\omega(t)=t^{d/m}(\log(1/t))^\beta
$$
near zero the null-image range is exactly $\beta\le d/m$. More generally for every $0<s\le m$, $s<d$, (1) gives the corresponding exact $\mathcal H^s$ threshold for $\mathbb R^m$: in the nonintegral case take the product of a $\lfloor s\rfloor$-cube and a two-branch Cantor set of ratio $2^{-1/(s-\lfloor s\rfloor)}$, with equal branch masses. At each small scale such a Cantor ball meets boundedly many cylinders of comparable diameter and contains a full cylinder of comparable diameter. This proves the required regularity; it also gives positive $\mathcal H^s$ by the ball-mass upper bound.

**Context and credit.** I. Altaf and M. Csörnyei, [*On the modulus of continuity of functions whose image has positive measure, and metric embeddings into* $\mathbb R^d$ *without shrinking*, 2025, Problems 1, 3 and 4, Theorem 2](https://arxiv.org/pdf/2504.06488#page=3), give exactly the scalar $s=1$, $Y=\mathbb R$ criterion under convexity of $\omega$ and monotonic decrease of $\omega(t)/t^d$, correcting an earlier assertion of Choquet. They also give a general framework with bounded-growth assumptions and a perimeter argument. Their [§2.2, p.7, after (5)](https://arxiv.org/pdf/2504.06488#page=7) explicitly distinguishes their zero-dimensional boundary condition from the vector-valued case. We do not claim their scalar threshold as new or a solution of their unrestricted Problem 4. The point here is to remove the target-boundary obstruction, allow arbitrary doubling targets and all exponents $s<d$, and require neither an upper doubling estimate on $\omega$ nor convexity. The proof uses Euclidean isoperimetry too, but counts interfaces between adjacent Whitney cubes with a random cut **in the target**, paying for each source layer only a bounded number of times in total. For the construction, proportional source boxes replace equal binary splits.

## 1. A quantitative neighborhood estimate

Write $\mathcal H^s_\infty$ for Hausdorff content using sums of $s$-powers of diameters, with no scale restriction. For the first assertion we can absorb the constant in the modulus into $\omega$. Fix a nonempty compact $K\subset\mathbb R^d$, a map $f:K\to Y$ satisfying the modulus bound with constant one, and let
$$
M(K)=\mathcal H^s_\infty(f(K)).
$$
The estimates below also apply with any compact subset of $K$ as domain. Put $r_i=2^{-i}$, $C_d=100\sqrt d$, and for indices sufficiently large that all comparisons are in the modulus range, write
$$
W_i=\omega(C_d r_i),\qquad
b_i=r_i W_i^{-s/d},\qquad V_i(K)=|\{x:\operatorname{dist}(x,K)\le C_d r_i\}|.
$$
Volume is $d$-dimensional Lebesgue measure. We will prove
$$
V_j(K)\ \ge\ c\,M(K)\left(\sum_{i=j}^N b_i\right)^d
\qquad (N\ge j)
\tag{2}
$$
with $c>0$ depending only on $d,s$ and the doubling constant of $Y$.

First, by covering $K$ by the dyadic cubes of side $r_i$ meeting it, each with image on $K$ of diameter $\le W_i$, we have
$$
V_j(K)\ge V_i(K)\ge M(K)b_i^d\qquad(i\ge j).
\tag{3}
$$
Also one can select indices $J\subset[j,N]$ such that
$$
\sum_{i=j}^N b_i\le C_s'\sum_{i\in J}b_i,\qquad
\sum_{\substack{i\in J\\i\le\ell}}\frac{r_i}{W_i}
\le 2\,\frac{r_\ell}{W_\ell}\quad (j\le\ell\le N).
\tag{4}
$$
Indeed the ratios $r_i/W_i$ are nondecreasing. Select $j$, then each time the first subsequent index where the last selected ratio has at least doubled. Up to the next selection,
$b_i=r_i^{1-s/d}(r_i/W_i)^{s/d}$ decays from the selected value with a geometric envelope of ratio $2^{-(1-s/d)}$. This proves (4), with $C_s'$ also depending on $d$.

## 2. Paying for boundaries across all scales

Use dyadic cubes maximal among those of side $r_\ell\ge r_N$ satisfying
$$
\operatorname{dist}(Q,K)\ge4\sqrt d\,r_\ell
\quad\text{or}\quad \ell=N.
$$
Allow all coarser dyadic levels. These cubes cover the space with disjoint interiors (the condition fails for sufficiently large ancestors of any given cube). Ignore common faces when assigning points. Since a parent fails the distance test, every point of $Q$ lies within $10\sqrt d\,r_\ell$ of $K$. Two cubes meeting even at their boundaries have side lengths within a factor two: compare the lower bound at a common point from the larger cube, unless terminal, with the upper bound from the smaller and use dyadic sizes. Give each cube a label $y_Q=f(x_Q)$ where $x_Q\in K$ is a point nearest to $Q$. Thus adjacent labels differ by at most $W_\ell$ when the larger cube has side $r_\ell$.

Write $B_\ell$ for the sum of the volumes of these cubes of side $r_\ell$, and $U_i$ for the union of the closed cubes of levels $\ell\ge i$. For $j\le i\le N$ the union is finite, contains the $r_i$-neighborhood of $K$ and is contained in the $C_d r_i$-neighborhood. In particular
$$
\sum_{\ell=j}^N B_\ell\le V_j(K).
\tag{5}
$$

At level $i$ choose a maximal $W_i$-separated net $Z_i$ in $f(K)$, which is finite by compactness. For $z\in Z_i$ put
$$
K_z=\{x\in K:d_Y(f(x),z)\le W_i\},\qquad M_z=M(K_z).
$$
These sets cover $K$; in particular $\sum_z M_z\ge M(K)$ and $M_z\le(2W_i)^s$. Take $T$ uniformly in $[3,4]$ and form
$$
E_{i,z}=\bigcup_{\substack{Q\subset U_i\\ d_Y(y_Q,z)\le TW_i}}Q ,
$$
using only the selected maximal dyadic cubes of levels $\ell\ge i$. Overlaps among different $E_{i,z}$ are allowed. The $r_i$-neighborhood of $K_z$ is contained in $E_{i,z}$: the cube of any such point is at level at least $i$, and its representative in $K$ is within $C_d r_i$ of the nearby point in $K_z$, so its label is within $2W_i$ of $z$. Thus, for fixed integer $L$ with $C_d2^{-L}\le1$,
$$
|E_{i,z}|\ge V_{i+L}(K_z).
\tag{6}
$$

Let $P$ denote boundary area, counting the exposed faces of finite unions of cubes. We claim
$$
\mathbb E\sum_{z\in Z_i} P(E_{i,z})
\le C\sum_{\ell=i}^N \frac{B_\ell}{r_\ell}\,\frac{W_\ell}{W_i}.
\tag{7}
$$
Exterior faces of $U_i$ can come only from cubes of level $i$, by the adjacent-size comparison. Each is counted at most boundedly often because only net points within $4W_i$ of its label can contribute, and $Y$ is doubling. For an interior interface, write $r_\ell$ for the larger side. Separation of its labels by the threshold for a given $z$ has probability at most $W_\ell/W_i$ by the reverse triangle inequality. Only boundedly many net points are relevant for either label. Charge the area to the larger cube, breaking ties arbitrarily; its interfaces total at most its surface area. This proves (7). Multiplying by $r_i$ and summing over the selected scales gives by (4) and (5)
$$
\sum_{i\in J} r_i\,\mathbb E\sum_{z\in Z_i} P(E_{i,z})\le C V_j(K).
\tag{8}
$$
No dependence on a count of target cubes meeting a boundary occurs.

## 3. Closing the induction

Prove (2) by induction on $N-j$, simultaneously for all compact domains, starting with (3). Write $S_i=\sum_{\ell=i}^N b_\ell$ (zero for $i>N$). For $i+L\le N$, (6), the induction hypothesis, and Euclidean isoperimetry $P(E)\gtrsim |E|^{(d-1)/d}$ imply
$$
\begin{aligned}
\sum_z P(E_{i,z})
&\ge c_1 c^{(d-1)/d} S_{i+L}^{d-1}
       \sum_z M_z^{(d-1)/d}\\
&\ge c_2 c^{(d-1)/d} S_{i+L}^{d-1}
       W_i^{-s/d} M(K).
\end{aligned}
$$
For $i+L>N$ the last lower bound holds trivially. Applying (8) gives
$$
V_j(K)\ge c_3 c^{(d-1)/d} M(K)\sum_{i\in J} b_i S_{i+L}^{d-1}.
\tag{9}
$$
All $c_a$ here are independent of the induction constant $c$.

Set $B=\sum_{i\in J} b_i\ge S_j/C_s'$. If $\max_{j\le i\le N} b_i\ge B/(4L)$, (3) gives (2) with a sufficiently small fixed $c$. Otherwise take the initial selected indices up to and including the first at which their cumulative mass reaches $B/2$. At each such $i$, $S_{i+L}\ge B/4$, since the selected mass before $i$ is less than $B/2$ and at most $L$ subsequent terms starting at $i$ are removed. Thus the sum in (9) is at least $(B/2)(B/4)^{d-1}$. Choosing $c$ small enough that the fixed multiple of $c^{(d-1)/d}$ dominates $c$ proves (2).

By monotonicity of $\omega$, $\sum_{i\ge j} b_i$ diverges exactly under (1). Letting $N$ tend to infinity in (2) then forces $M(K)=0$, hence $\mathcal H^s(f(K))=0$ (covers of sufficiently small total cost automatically have small diameters). For arbitrary domains, restrict to bounded pieces and extend each restriction by uniform continuity to its compact closure, in the completion of $Y$ if needed. That completion is still doubling, by approximating centers and using a bounded number of successive halvings. Countable subadditivity proves the first assertion.

## 4. Realizing arbitrary compact regular targets

Assume the integral in (1) is finite. Let $Y$ be compact and Ahlfors $s$-regular with positive diameter, normalized to one by rescaling. Put $\delta=1/16$. Choose finite maximal $\delta^n$-separated nets for $n\ge1$ and use one root at level zero. Give each point of level $n+1$ a nearest parent at level $n$. For any node $v$ of level $n$, every infinite path through it has a limit in the closed $2\delta^n$-ball about $v$, by summing the step lengths. Every $y\in Y$ is the limit of a path: take net points approaching $y$ at successive finer levels and pass to a diagonal subsequence of ancestor chains.

We need consistent masses $p_v$ on this finite-branching tree, with $p_{\rm root}=1$, each parent mass equal to the sum of its child masses and
$$
c_0\delta^{ns}\le p_v\le C_0\delta^{ns}.
\tag{10}
$$
Assign each point of $Y$ to the lexicographically first path with that limit, using fixed sibling orders. The assignment to a node is Borel because the possible limits through each node form a compact set, and a point is assigned to the first such node at its level. For $n\ge1$, any point within $\delta^n/4$ of $v$ can only be the limit of paths passing through $v$: their nodes of level $n+1$ are within $2\delta^{n+1}$ of that point, so $v$ is the unique nearest parent by separation. Taking the $\nu$-masses of the assignments gives (10). In particular every child takes at least a fixed fraction $\eta>0$ of its parent mass.

First partition the unit $d$-cube into nested axis-parallel boxes $D_v$ of volumes $p_v$, with disjoint interiors at each level. Slice each parent into its children perpendicular to a longest side in proportion to their masses. The shortest side of every box is at least $\eta$ times its longest: the unchanged sides already have the required lower bound relative to the previous longest, and so does the new side. Thus all side lengths at level $n$ are comparable to $\delta^{ns/d}$.

Choose a small fixed $a>0$ in the range of the modulus and let
$$
u_n=\omega^{-1}(a\delta^n),\qquad
R_n=\sum_{k\ge n} u_k\,\delta^{-ks/d}.
$$
These sums are finite: the integral over $[u_{k+1},u_k]$ dominates $(u_k-u_{k+1})(a\delta^k)^{-s/d}$, and interchanging the sums in $u_k=\sum_{\ell\ge k}(u_\ell-u_{\ell+1})$ gives only a geometric factor. In particular $R_n\downarrow0$.

Now realize the root as a box congruent to $R_0D_{\rm root}$. Inside a realized level-$n$ parent, a translate of $R_n D_v$, perform the same proportional split, then shrink each child about its own center by $R_{n+1}/R_n$. Each realized child is a translate of $R_{n+1}$ times its ideal box. Distinct siblings are separated by at least
$$
c_4(R_n-R_{n+1})\delta^{(n+1)s/d}\ge c_5 u_n ,
$$
by the minimum side bound. A **single fixed dilation** of this whole construction makes the separation at least $u_n$ at all levels, avoiding any doubling assumption on $\omega$.

The intersection of the nested unions of realized boxes is compact. Its points correspond bijectively to infinite paths by separation and vanishing diameters. Map each point to the limit of its path in $Y$; this is onto. For points first separating after level $n$, their images are within $4\delta^n$ and their source distance is at least $u_n$, so at small distances the desired modulus holds with constant $4/a$. This proves the second assertion.
