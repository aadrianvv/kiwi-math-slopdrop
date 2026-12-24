# The sharp interior-sublattice asymmetry bound for all lattice polytopes

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r308.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

This general-polytope proof uses the analytic [simplex theorem](SIMPLEX.md), stated explicitly below, and the two exact verifiers described in the checklist.

Let $\ell\ge1$ be an integer, and write
$$
T_0=\ell,\qquad t_i=T_{i-1}+1,\qquad T_i=T_{i-1}t_i.
$$
For a full-dimensional polytope $P\subset\mathbb R^d$ with vertices in $\mathbb Z^d$, put $I_\ell(P)=\operatorname{int}P\cap\ell\mathbb Z^d$. Write $\mathrm{ca}(x,P)$ for the maximum, over all lines through $x$, of the ratio of the longer to the shorter of the two chord lengths from $x$.

**Theorem.** Let $d\ge1$. Then
$$
\boxed{\displaystyle
\sup_{P:\ I_\ell(P)\ne\varnothing}\ \min_{x\in I_\ell(P)}\mathrm{ca}(x,P)
=\frac{t_d^2-1}{\ell}-1.}
$$
This holds **uniformly in the sublattice parameter $\ell$**. No restriction is imposed on the number, configuration or affine dimension of the interior sublattice points.

The question is the second suggestion following equation (6) in [O. Pikhurko, *Lattice points in lattice polytopes*, Mathematika 48 (2001), pp. 15–16](https://opikhurko.warwick.ac.uk/E/Pikhurko01m.pdf#page=2), asking whether the same examples give sharpness for the general-polytope bound (1) as well as for the simplex constant (4). The companion handles simplices in every dimension, which includes the already known one-dimensional case. The general upper bound here uses two explicitly bounded finite checks.

Write
$$
N=d+1,\quad n=d-1,\quad L=T_{d-1},\quad B=L(L+2)=t_d^2-1,\quad r=1/L.
$$
For $d\ge2$ write $T=T_{d-2}$, so $L=T(T+1)$. The simplex theorem used from the companion is that every lattice $d$-simplex with an interior $\ell\mathbb Z^d$-point has one whose barycentric coordinates are all at least $\ell/B$. Pikhurko's simplex $\operatorname{conv}(t_1e_1,\ldots,t_d e_d,-e_d)$ gives equality. Indeed, the first $d-1$ coordinates of an interior sublattice point have to be $\ell$; then the last coordinate can be only $0$ or $\ell$. The last two barycentric weights are $\ell/B$ and $(L+1)\ell/B$ in opposite orders.

For $x\in P$ we say that $x$ sees $w\in P$ with weight $a<1$ if $x-aw\in(1-a)P$. Seeing every $w\in P$ with weight $\ell/B$ is precisely $\mathrm{ca}(x,P)\le B/\ell-1$, by reflecting and scaling $P$ about $x$. We prove this uniformly for one $x$. We do **not** assume there is a simplex on vertices of $P$ containing a sublattice point in its full-dimensional interior.

**Proof and replay checklist.**

* Dimension one follows from the simplex result. The plane is treated analytically in §7; the only small polygons needed there are checked explicitly.
* For $d\ge3$, §§1–2 are geometric and analytic. Section 3 controls the boundary coefficients analytically for $d\ge8$ or $\ell\ge13$. For $3\le d\le7,\ 1\le\ell\le12$, [pikhurko-saturation.py](pikhurko-saturation.py) covers the real parameter boxes for all 300 choices of dimension, sublattice and saturated coordinate. This is interval exclusion, **not** a sampling of integer grid points.
* Sections 4–5 handle wide facets analytically except for $d=3,\ell=1$. In that case §6 and [pikhurko-wide.py](pikhurko-wide.py) exhaust potential height/residue templates and, for each survivor, all hypothetical vertices that could spoil a certified center.
* Run both scripts with Python 3 (standard library only). Neither checker assumes a bound on the number of vertices. Their stopping conditions raise errors for unresolved cases; the proof of coverage, including rounding directions, is given below.

For $\ell=1$ and exactly one interior point the sharper restricted bound is known from [Averkov–Krümpelmann–Nill, Theorems 2.1 and 2.6](https://arxiv.org/pdf/1309.7967v3#page=6). For the previous general bound at $\ell=1$ see [Beck–Schymura, Theorem 2](https://arxiv.org/pdf/2301.12182#page=3). The extremal example and the two questions are Pikhurko's. This theorem does not address maximum volume for a prescribed number of interior points.

## 1. An extremal layer

Throughout §§1–6, $d\ge3$.

Choose $y$ as the centroid of a maximum-volume simplex in $P$. For every $w\in P$, $(Ny-w)/(N-1)$ belongs to that simplex, since every barycentric coordinate of $w$ is at most one by the determinant replacement formula. In particular for every affine functional $f\ge0$ on $P$,
$$
                       f(w)\le N f(y).
\tag{1}
$$
Maximize $h$ such that
$$
                    P_h=\ell h\, y+(1-\ell h)P
$$
contains an $\ell\mathbb Z^d$-point, with $0\le\ell h\le1$. This maximum exists and is positive by compactness, finiteness of the lattice points, and the assumed interior point. If $h\ge N/B$, any such point works, since $y$ sees every $w$ with weight $1/N$. Henceforth
$$
                            0<h<N/B .
\tag{2}
$$
There is no sublattice point in $\operatorname{int}P_h$, as a strict interior point would persist on slightly increasing $h$. Choose a vertex $x$ of $\operatorname{conv}(P_h\cap\ell\mathbb Z^d)$. The corresponding boundary point of $P$ can be written as a positive convex combination of affinely independent vertices in a facet, giving
$$
 x/\ell=h y+\sum_{i=1}^m b_i v_i,\qquad
 b_1\ge\cdots\ge b_m>0,\quad \sum b_i=1/\ell-h,\quad m\le d.
\tag{3}
$$

For each nonempty subset $J\subseteq[m]$,
$$
 \prod_{j\in J}b_j\le1-\ell\sum_{j\in J} b_j.
\tag{4}
$$
In fact the linear map $z\mapsto(z_j-\ell q b_j)_{j\in J}$, where $q=\sum_{j\in J}z_j$, has the right-hand determinant. If (4) fails, Minkowski's convex body theorem on its image lattice supplies a nonzero integer vector $z$ with $|z_j-\ell q b_j|<b_j$. Since every $b_j<1$, $q\ne0$; take $q>0$ by sign reversal. Then
$$
 x'=(1+\ell q)x-\ell\sum_{j\in J} z_jv_j\in\ell\mathbb Z^d
$$
has in (3) strictly positive vertex weights and a strictly larger coefficient of $y$, contradicting maximality.

Put $a_i=1/t_i$. We use $\sum_{i=1}^j a_i=1/\ell-1/T_j$ and $\prod_{i=1}^j a_i=\ell/T_j$. Every initial sum of the $b_i$ is at most the corresponding sum of the $a_i$. At a first violation, decrease the last entry of the offending prefix to make the sums equal. It stays positive, and the new prefix is majorized by the corresponding $a$-prefix. Thus its product is at least $\ell/T_j$ by concavity of $\log$, contradicting (4) for the original prefix. In particular $h\ge1/T_m$, so (2) forces $m=d$ and $h\ge1/T_d$. The $v_i$ now span a facet $F$, and their convex combination with all weights positive is in $\operatorname{relint}F$.

Define
$$
 P_*=\ell^{-1}\prod_{i=1}^d b_i.
$$
The list $(a_1,\ldots,a_n,r-h)$ majorizes $(b_1,\ldots,b_d)$ and is decreasing. Consequently
$$
 b_d\ge r-h,\qquad
 P_*\ge r(r-h),\qquad B P_*>1-(N-2)/L\ge2/3,\qquad B b_d>1 .
\tag{5}
$$
Indeed $B r(r-h)=1+(2-Bh)/L$ and $B(r-h)>L+2-N$. Here $L\ge 3(N-2)$ by the recursion.

## 2. A moving direction in the determinant inequality

Use barycentric coordinates relative to the **real** simplex $y,v_1,\ldots,v_d$:
$$
 w=t(w)y+\sum_i c_i(w)v_i,\qquad \sum_i c_i(w)=1-t(w).
$$
Here $t(w)$ is the height above $F$ divided by that of $y$, so $0\le t(w)\le N$ on $P$ by (1). When $t=t(w)>0$, put
$$
 \gamma_i=\frac{h c_i(w)}t,\qquad b_i'=b_i-\gamma_i.
$$
Then $x/\ell=(h/t)w+\sum b_i'v_i$. Whenever the $b_i'$ are all nonnegative, every nonempty $J\subseteq[d]$ satisfies
$$
              \prod_{j\in J} b_j\ \le\ 1-\ell\sum_{j\in J} b'_j .
\tag{6}
$$
The box on the left is **unchanged**. To see this, replace $b_j$ by $b'_j$ only in the linear map in the proof of (4). The determinant is at least $\ell h/t>0$. If it is too small, the same $x'$ as before satisfies
$$
 x'/\ell-h y=
 \ell q(h/t)w+\sum_i (b_i+\ell q b_i'-z_i)v_i,
\tag{7}
$$
where $z_i=0$ outside $J$. Every displayed vertex coefficient is strictly positive, by the box condition on $J$ and nonnegativity of $b_i'$ off $J$. As $w$ has positive height and the $v_i$ span the facet, this places $x'$ in $\operatorname{int}P_h$, a contradiction.

A second consequence of (7) needs **no sign condition** on $b_i'$. For every such shift $\gamma$ and positive integer $q$, put $m=1+\ell q$. Then
$$
 \sum_{j=1}^d \left\lfloor m b_j-(m-1)\gamma_j\right\rfloor^* \le q-1,
 \qquad \lfloor u\rfloor^*=\lceil u\rceil-1 .
\tag{7a}
$$
Otherwise we could choose integers $z_j$ of sum $q$ strictly below the respective arguments, making every vertex coefficient positive in (7). No positivity of the $z_j$ is required.

We shall also need a volume inequality. For every $v\in P$ of positive height let $V(v)=|\det(v_1-v,\ldots,v_d-v)|$, the normalized simplex volume. Then
$$
                    V(v)\prod_{i=1}^d b_i\le1 .
\tag{8}
$$
Indeed, if not, the lattice of vectors $u$ with $\sum_i u_i(v_i-v)\in\mathbb Z^d$ has determinant $1/V(v)$, so there is a nonzero such $u$ with $|u_i|<b_i$ for all $i$. Choose its sign so $\sum u_i\le0$. If strict, $x+\ell\sum_i u_i(v_i-v)$ is in $\operatorname{int}P_h$, since the shifted weights $b_i+u_i$ are positive and that of $v$ is $-\sum u_i>0$. If equality, the two opposite shifts are distinct sublattice points of $P_h$ with midpoint $x$, contradicting the choice of $x$ as a vertex.

Choose a vertex $v$ where $t_*=t(v)=\max_{w\in P}t(w)$. Note $1\le t_*\le N$.

## 3. A saturation lemma

Put $M=\max_{w\in P,i}c_i(w)/b_i$. We claim
$$
             M>B\qquad\Longrightarrow\qquad M<t_*/h.
\tag{9}
$$
Suppose instead $M>B$ and $hM\ge t_*$. For $\rho=1/(hM)$ and every $w\in P$ form
$$
 \widehat w=\frac{\rho w+(1-\rho t(w))y}{1+\rho(1-t(w))}\in P .
$$
This has positive height and shift vector $c(w)/M$, coordinatewise at most $b$ by definition. Choose $w,i$ attaining $M$, write $g=c(w)/M$, $\sigma=\sum_jg_j=(1-t(w))/M$. Thus $g_i=b_i$. Applying the same construction at $(Ny-w)/d$ gives the shift $-g/d$, again coordinatewise at most $b$. All shifts $\theta g$ for $-1/d\le\theta\le1$ are available, by continuous interpolation along the corresponding segments from $y$, and are coordinatewise at most $b$.

Set
$$
 R_j=1/\ell-\sum_{k\le j}b_k,\qquad P_j=\ell^{-1}\prod_{k\le j} b_k,\qquad
 \Delta_j=R_j-1/T_j,\qquad s_j=R_j-P_j ,
$$
so $s_0=0$. Necessary conditions for the assumed saturation are
$$
\begin{gathered}
  -d/B\le\sigma\le1/B,\qquad -db_j\le g_j\le b_j,\\
  1-(N-2)/L < B P_* \le (N+1)b_i,\qquad
  b_i\le \frac{d}{d(\ell+1)+\ell},\qquad
  b_i\le d s_i+s_{i-1}.
\end{gathered}
\tag{10}
$$
Indeed, applying (6) at $g$ on the complement of $i$ gives $P_*/b_i\le h+\sigma<(N+1)/B$. On the singleton $i$ at $-g/d$ one gets the stated coordinate cap. On each prefix of length $j$, the shifts $g,-g/d$ give $-s_j\le\sum_{k\le j}g_k\le d s_j$; taking the difference for $i$ proves the final bound.

### 3.1. Analytic exclusion for $d\ge8$

Write $J_0=\lfloor d/2\rfloor-1\ge3$. We claim
$$
       d s_i+s_{i-1}< b_i\quad(1\le i\le J_0),
       \qquad
       R_{J_0}<0.49/N .
\tag{10a}
$$

Here is a quantitative comparison. For $j\le J_0$, except for $j=\ell=1$, set $\eta=1/N$ if $j=1$ and $\eta=2/N$ otherwise. We show $\Delta_j<\eta/T_j$. Suppose the reverse. Form the comparison list $a_1,\ldots,a_{j-1},a_j-\eta/T_j$, and let $R,P$ be its remaining sum and its product divided by $\ell$. Thus, with $A=T_{j-1}\ge2$,
$$
                   R=(1+\eta)/T_j,\qquad P=(1-\eta/A)/T_j.
$$
Append $R/(1+P)$, so the new remaining sum and product divided by $\ell$ are both $RP/(1+P)$. Continue by the same rule until length $d$. This list is decreasing: the first new term is at most $R<(A-\eta)/T_j$, the preceding term; the next residual is $P$ times that term with $P<1$, and the subsequent residuals decrease. Every prefix sum of the $b_i$ is bounded above by the corresponding comparison sum. This holds up to $j$ by hypothesis and majorization above, and at every later first violation the same truncation and product argument as for (4) applies because the comparison product divided by $\ell$ equals its residual at that index.

The ratio of the residual at $j+1$ to $1/T_{j+1}$ is
$$
 (1+\eta)(1-\eta/A)\,
 \frac{1+1/T_j}{1+(1-\eta/A)/T_j}\ \ge\ 1+c/N,
$$
where one may take $c=0.44,0.77,1.55$ for $j=1$, $j=2$, $j\ge3$ respectively, by the first two factors alone ($N\ge9$, and $A\ge6$ when $j\ge3$). Each subsequent update $u\mapsto u^2/(1+u)$ raises this ratio at least to the power $p=1.96$ for $j=1,2$ or $p=1.99$ for $j\ge3$. Indeed its logarithmic derivative is $2-u/(1+u)$, with $u\le(1+\eta)/T_j^2$, and $T_j$ is at least $6$ or $42$, respectively. Therefore
$$
       \log(hT_d)\ge p^{d-j-1}\,\frac{c}{N+c}>\log N.
$$
To check the last inequality, use the exponents $d-2,d-3,d/2$, respectively, as lower bounds. At $d=8$ the three lower bounds exceed $2.64,2.27,2.30$, all greater than $\log9<2.2$. Each increases by a factor greater than $1.2$ per dimension thereafter, whereas $\log N$ increases by a factor less than $1.1$. This contradicts (2). In particular $R_{J_0}<0.49/N$ since $T_{J_0}\ge3N$ (check $d=8,9$ and then increase by two).

For these same indices, $(a_1,\ldots,a_{j-1},a_j-\Delta_j)$ majorizes the $b$-prefix. Thus $s_j\le (1+1/A)\Delta_j$, and also $b_j\ge a_j-\Delta_j$. For $i=1,\ell\ge2$ this gives, with $A=\ell$,
$$
       A d s_i\le d/(NA)<1/2<(A-1/N)/(A+1)\le A b_i .
$$
For $i\ge2$, except $i=2,\ell=1$, we have $A=T_{i-1}\ge6$ and $T_{i-2}\ge2$. Hence
$$
       A(d s_i+s_{i-1})\le 2d/(NA)+3/N
       \le 2/3<(A-2/N)/(A+1)\le A b_i .
$$
It remains to check $i=1,2$ when $\ell=1$. Then $b_1\le1/2$ and $b_2\le1/3$: otherwise the multiplier $3$ in (3), subtracting one on each of the first two entries, strictly improves $h$. Also $b_3\le1/7$. Otherwise the multiplier $7$ subtracting $(3,2,1)$ works, since $0\le a_i-b_i\le \Delta_2<2/(6N)<1/21$ for $i=1,2$. Hence $0\le\Delta_i\le\Delta_3<2/(42N)$ for $i=1,2$. In particular $s_1=2\Delta_1$ and $s_2\le2\Delta_2$, so $d s_i+s_{i-1}<4/42<b_i$. This proves (10a).

Finally $T\ge100N$ here (check $d=8$ and use successive doubling), so (10) gives $b_i>0.99/(N+1)>0.49/N$. Thus $i\le J_0$ since every later coordinate is at most $R_{J_0}$. Now (10a) contradicts (10).

### 3.2. Exact finite exclusion for $3\le d\le7$

For $\ell\ge13$ we already have $b_i\le1/(\ell+1)< (2/3)/(N+1)$, impossible by (10). For $\ell\le12$ we use the attached interval verifier. We give its exclusion rules in detail.

**Available shifts.** In addition to $-1/d\le\theta\le1$, we can use (7a) at $\theta g$ whenever
$$
  \theta>0,\quad\theta(1/B-\sigma)\le h,\qquad\text{or}\qquad
  \theta<0,\quad(-\theta)(d/B+\sigma)\le h .
$$
Indeed the segment from $y$ to $w$ realizes all positive multiples up to $hM/t(w)=h/(1/M-\sigma)$, and the segment to $(Ny-w)/d$ realizes negative multiples up to magnitude $hM/(N-t(w))=h/(d/M+\sigma)$. Zero denominators mean every finite multiple is realized. The displayed tests are conservative since $M>B$; these extra shifts require no nonnegativity in (7a).

**Initial intervals.** Use closed intervals for the $2d$ coordinates of $b,g$. Initially $0\le b_j\le1/(\ell+1)$ and $-1\le g_j\le1/(\ell+1)$: the lower bound follows from $g_j\ge -d/B-1/\ell+h+b_j$ and $h+b_j\ge r\ge d/B$. The bounds (10) further restrict $b_i$. At all times impose decreasing order of $b$, $b_i=g_i$, the coordinate and sum bounds in (10), and
$$
          1/\ell-N/B\le\sum b_j\le1/\ell-1/T_d.
$$
For a sum bound, subtract the other variables' upper bounds from the lower sum limit and conversely. For the last inequality in (10) compute upper bounds on $s_i,s_{i-1}$ by inserting lower endpoints for all $b_j$.

**Product exclusion.** Given current upper bounds $u_j$ for $b_j$, start with $R=P=1/\ell$. For $j=1,\ldots,d-1$ append $z_j=\min(u_j,R/(1+P))$ and update $R\leftarrow R-z_j,\ P\leftarrow Pz_j$. Each partial sum of the $z$-list dominates the corresponding sum of the $b$-list. At a first violation when the cap $u_j$ was used this is immediate from $b_j\le u_j$. Otherwise the updated $R=P$, and truncating the last entry of the offending $b$-prefix as in §1 contradicts (4). The comparison prefix need not be sorted: sorting it can only increase its initial sums. Thus $z_j\le0$ is impossible. Appending $R-h$ at the end gives a majorizer with equal total sum, so
$$
                   P_*\ \ge\ P(R-h)\ \ge\ P(R-N/B).
$$
If $R-h$ is nonpositive the product estimate is trivial; otherwise apply log concavity to the sorted comparison. Consequently we reject if $BP(R-N/B)>(N+1)u_i$. We also test that rejection with one upper bound provisionally decreased; when it succeeds the rejected upper bound becomes a valid lower bound. Nine bisections are tried for each of the first $\min(4,d-1)$ coordinates; failed exclusions merely forgo a tightening.

**Jump exclusion.** For each listed rational $\theta$ known available on the whole box, use (7a) for $1\le q\le16$. For $\theta$ outside $[-1/d,1]$ the tests above use a lower bound for $h$ from both (2)–(5) and $1/\ell-\sum b_j$, and worst endpoints for $\sigma$. Write $f_j=m b_j-(m-1)\theta g_j$. Take the strict floor of a lower bound for each $f_j$, calling the result $F_j$. In the original interval $-1/d\le\theta\le1$ one may replace $F_j$ by $\max(0,F_j)$ since $f_j\ge b_j>0$. Reject if $\sum F_j\ge q$. Otherwise (7a) implies
$$
                     f_j\le q-\sum_{k\ne j}F_k .
$$
Use this linear bound to update the upper endpoint of $b_j$ and the appropriate endpoint of $g_j$.

**Coverage and replay.** Endpoints are rounded outward to multiples of $2^{-30}$ by integer floor or ceiling; product comparisons and slacks use exact rational numbers. The strict floor of $a/b$ for integers $a,b$ with $b>0$ is $(a-1)$ floor-divided by $b$, also for negative $a$. Empty boxes are discarded. After at most seven rounds of tightening, if a box remains, bisect a weighted longest side into two closed, overlapping-at-the-cut subboxes and verify both. A nonexcluded terminal box is an error, not success. Running [pikhurko-saturation.py](pikhurko-saturation.py) gives the following visited-node counts for $\ell=1$, in order of saturated coordinate:

    d=3  [89, 63, 47]
    d=4  [125, 47, 81, 23]
    d=5  [75, 73, 47, 21, 1]
    d=6  [1, 85, 49, 23, 1, 1]
    d=7  [1, 1, 1, 1, 1, 1, 1]

Every $\ell=2,\ldots,12$ case terminates at the root for every coordinate. This proves (9).

### 3.3. Consequences

If $t_*\le Bh$, (9) implies $M\le B$. For every $w\in P$ the expression
$$
 x/\ell-w/B=(h-t(w)/B)y+\sum_i(b_i-c_i(w)/B)v_i
$$
has nonnegative coefficients. This proves the theorem in this case. When $t_*>Bh$, (9) gives the strict inequality $M<t_*/h$, whether or not $M>B$.

## 4. Wide facets: determinant rigidity and coordinate control

Assume $t_*>Bh$. Let $f$ be the primitive integral affine height of the lattice facet $F$, positive off $F$ in $P$. Set $H=f(v)$ and $k=f(x)$. The latter is a positive integer even when $\ell>1$. As $k=\ell h f(y)$ and $H=t_*f(y)$, (8) and (5) imply
$$
 \frac{kB}{\ell}< H\le V(v)\le\frac{1}{\ell P_*}
          <\frac{B}{\ell(1-(N-2)/L)}\le\frac{3B}{2\ell}.
\tag{11}
$$
In the middle we used that $V(v)$ is $H$ times the positive integer normalized volume of the base simplex in its facet lattice. Thus $k=1$, $V(v)=H$, the base simplex is unimodular in that lattice, and $P_*<1/B$. In particular $t_*=\ell H h$. By §3.3
$$
                    c_i(w)<\ell H b_i\qquad (w\in P,\ 1\le i\le d).
\tag{11a}
$$
The simplex $S=\operatorname{conv}(v,v_1,\ldots,v_d)$ therefore contains $x$ in its full-dimensional interior: its barycentric coordinates there are $1/H$ and $\ell b_i-c_i(v)/H$. This is a consequence of saturation exclusion, not an assumption about a triangulation.

For the rest of §§4–5 assume $T\ge6$. This excludes only $(d,\ell)=(3,1)$, deferred to §6. Either $T=6,\ N\le5$ or $T\ge12,\ N\le T/3$, by the recursion. In particular $N-1\le2T/3$ and $(N-2)/L\le1/14$.

We prove
$$
                        b_i\le a_i\qquad (1\le i\le d).
\tag{12}
$$
Write $\Delta=b_d-(r-h)\ge0$. If $\Delta\ge2h$, the decreasing list
$$
            a_1,\ldots,a_{n-1},a_n-2h,r+h
$$
majorizes the $b_i$. Its product divided by $\ell$ is $r^2(1-2(T+1)h)(1+Lh)>r^2$, contradicting $P_*<1/B$. Indeed $2/T+2(T+1)h<1$. Hence $\Delta<2h$. In particular $b_d<r+h$, so $(T+1)b_d<(1+N/L)/T<1/5$. The decreasing list
$$
                  C=(a_1,\ldots,a_{n-1},a_n-\Delta)
$$
majorizes the first $n$ entries. Indeed their sums agree and all previous prefix inequalities were proved in §1. We get
$$
 \frac1B>P_*\ge r(1-(T+1)\Delta)b_d
       =r\left[r-h+\Delta\big(1-(T+1)b_d\big)\right].
$$
Consequently $h>2/B$ and $\Delta<5(N-2)/(4B)$. Furthermore
$$
 \frac{\prod_{i\le n} b_i}{\prod_{i\le n} C_i}
 \le\frac{P_*}{r(r-h)(1-(T+1)\Delta)}
 <\frac1{(1-(N-2)/L)(1-(T+1)\Delta)}
 <1+\frac2{3T}.
\tag{13}
$$
For the last inequality, the sum $(N-2)/L+(T+1)\Delta$ is less than $2/(3T+2)$: for $T=6$ use $N\le5$ directly; otherwise bound it by $1/(3(T+1))+5/(12(L+2))$.

For $i\le n$ proceed in increasing order. If $b_i>a_i$, multiply the list in (3) by $t_i$, subtract $(t_i-1)/t_j$ from each earlier vertex coefficient and $1$ from the current one. The subtractions are integers of sum $(t_i-1)/\ell$. This produces a sublattice point with coefficient $t_i h>h$ of $y$ in the scaled representation, impossible if all vertex coefficients stay positive. Thus $i\ge2$, and a previous coordinate satisfies $a_j+t_i(b_j-a_j)\le0$. Put $A=t_{i-1}$, $D=t_i=A(A-1)+1$. By induction on $i$,
$$
            \sum_{j<i}(a_j-b_j)\ge1/(AD).
$$
If $A=2$ then $i=2,\ell=1$, and $b_2>1/3$ is impossible since $b_1\ge b_2$ makes the multiplier $3$ work. For $A\ge3$ transfer $\alpha=1/(AD)$ from $C_{i-1}$ to $C_i$. The new list still majorizes the first $n$ entries: only prefix $i-1$ loses mass, and $C_{i-1}-C_i\ge(A-1)^2/(AD)\ge2\alpha$. The relative product gain is at least
$$
 \frac{\alpha(C_{i-1}-C_i-\alpha)}{C_{i-1} C_i}
 \ \ge\ \frac{(A-1)^2-1}{AD}\ \ge\ \frac1{3A}\ \ge\ \frac2{3T},
$$
where $T\ge A(A-1)$. This contradicts (13), proving (12) through $n$.

The sum of these first $n$ deficits is $\Delta$. If $b_d>a_d$, the jump with $t_d=L+1$ works, since every previous entry after the jump is at least $1/(T+1)-(L+1)\Delta>0$; indeed
$$
                (L+1)(T+1)\Delta<5(N-2)/(4T)<1 .
$$
This proves (12) entirely. In particular
$$
 E_i:=a_i-b_i\ge0,\qquad
                  E:=\sum_i E_i=h-1/T_d<(N-1)/B .
\tag{14}
$$

## 5. Controlling all other vertices and rounding

For $i\le n$ use the multiplier $m_i=1+L/t_i$, and for $i=d$ use $m_d=L+1$. Then $m_i/t_i$ is integral: for $i\le n$, $L/t_i=T_{i-1}\prod_{i<j\le n}t_j\equiv-1\pmod{t_i}$. For a fixed $i$ choose integers $z_i=m_i/t_i$ and $z_j=(m_i-1)/t_j$ for $j\le n$, $j\ne i$; also set $z_d=0$ if $i\ne d$. They sum to $(m_i-1)/\ell$, by the formula for $\sum_{j\le n}1/t_j$.

Put $\kappa_i=m_i/(m_i-1)$ and $\kappa=1+1/T$, so $\kappa_i\le\kappa$.

For $w\in P$ write $\tau=t(w)/t_*$. Its barycentric coordinates relative to $S$ are $\tau$ and $C_j(w)=c_j(w)-\tau c_j(v)$ (the previous comparison list is no longer needed). Use either of the shifts
$$
           g^0=\frac{c(v)}{\ell H},\qquad
           g^w=g^0+\frac{C(w)}{\ell H}.
$$
The first comes from $v$ and the second from $(w+(1-\tau)v)/(2-\tau)$, a positive-height point in $P$. For either shift $g$, every $\theta g$, $0\le\theta\le1$, is also a shift by continuous interpolation from $y$. Both have coordinate sum at most $2/(\ell H)-h<0$, using $h>2/B$ and (11).

We claim
$$
                         \kappa_j E_j+g_j\ge0\qquad(1\le j\le d).
\tag{15}
$$
Otherwise, follow $D_j(\theta)=\kappa_j E_j+\theta g_j$ to the first crossing into negative values, say at $i$. At the crossing itself, all $D_j\ge0$ and $\sum D_j\le\kappa E$, even if the crossing occurs at zero. Use (7) for this shift and $q=(m_i-1)/\ell$ with the integers $z_j$ just specified. The coefficients of the $v_j$ in (7) are
$$
                 m_i b_j-z_j-(m_i-1)\theta g_j .
$$
The coefficient at $i$ is $-(m_i-1)D_i(\theta)$. For any other $j$, the loss from $m_i a_j-z_j$ is
$$
 (m_i-1) D_j(\theta)+[m_i-(m_i-1)\kappa_j]E_j
      \le ((m_i-1)\kappa+1) E
$$
at the crossing. For $j\le n$ the initial value is $a_j\ge1/(T+1)$, greater than the loss since
$$
          (L\kappa+1)(N-1)/B<1/(T+1),
$$
equivalently $(N-1)(1+T/(L+2))<T$. For $j=d$ the initial value is $m_i/(L+1)$, also greater than the loss since $\kappa(N-1)/B<1/(L+1)$. Thus just past the crossing all coefficients are positive, contrary to (7a). This proves (15).

Using (15) first for $g^0$ and then for $g^w$ gives
$$
 \delta_j:=\ell H(\kappa_j E_j+g^0_j)\ge0,\qquad C_j(w)\ge-\delta_j .
$$
By (11) and (14),
$$
 \sum_j\delta_j\le1-\frac{\ell H}{T_d}+\frac{\ell H E}{T}
         <\frac{14}{13}\frac{N-1}{T}\le\frac{28}{39}<\frac67 .
$$
Here $\ell H>B>T_d$. Consequently every barycentric coordinate of every $w\in P$ relative to $S$ is less than $13/7$.

By §4, $x\in I_\ell(S)$. The companion simplex theorem gives $x_*\in I_\ell(S)$ with every **ordinary** barycentric coordinate at least $\ell/B$. As $x_*$ is integral and $V(v)=H$, these coordinates are multiples of $1/H$. From (11),
$$
                       1<\ell H/B<14/13 .
$$
Each coordinate is therefore at least $2/H>(13/7)\ell/B$. Subtracting $\ell w/B$ leaves all barycentric coefficients nonnegative for every $w\in P$, so $x_*$ sees every such $w$ with weight $\ell/B$. This closes the wide-facet case for $T\ge6$.

## 6. Wide facets in the exceptional case $d=3,\ell=1$

Here $B=48$, and §4 through (11a) still applies. In particular
$$
     49\le H\le71,\qquad
     x=(v+Q_1v_1+Q_2v_2+Q_3v_3)/H,
$$
where $Q_j$ are positive integers summing to $H-1$, by the determinant and strict interior conclusions. Write $n_j=\lceil H b_j\rceil-1$, so $n_j<H b_j\le n_j+1$. The sum of the $b_j$ lies in $(11/12,41/42]$ by (2) and $h\ge1/T_3$. Also $b_1\le1/2$ and $b_2\le1/3$, the latter by the multiplier $3$ if both first entries exceeded $1/3$. Thus $b_1>11/36,\ b_2>5/24,\ b_3>1/12$. The verifier enumerates descending triples $n_j$ using these bounds, together with
$$
             11H/12-3<\sum n_j<41H/42,\qquad
                         n_1 n_2 n_3<H^2 ,
$$
the last by (8). It tries every possible $Q$.

The shift at $v$ is $g_j=b_j-Q_j/H$. All $\theta g$ for $-1/3\le\theta\le1$ are available: the reverse point $(4y-v)/3$ gives a negative multiple of magnitude $t_* /(4-t_*)\ge1/3$ (unbounded along the segment when $t_*=4$). Since $1+q(1-\theta)>0$, (7a) implies the necessary test
$$
  \sum_j\left\lfloor
       \frac{(1+q(1-\theta)) n_j+q\theta Q_j}{H}
                       \right\rfloor\le q-1 .
\tag{16}
$$
This is an **ordinary** floor of a strict lower bound. Testing $\theta=1$ through $q=H$ and the eight further angles in the script through $q=16$ leaves just 11 templates $(H,n,Q)$.

It remains to show that in every such template, for every vertex $w$ of $P$, all its ordinary barycentric coordinates in $S$ are at most $96/H$. Write them as $(m,A_1,A_2,A_3)/H$. Here $m=f(w)$ lies in $[0,H]\cap\mathbb Z$, and
$$
             \sum A_j=H-m,\qquad A_j\equiv m Q_j\pmod H.
$$
Indeed $w-mx-(1-m)v_1$ is an integral vector parallel to the facet, an integral combination of $v_2-v_1,v_3-v_1$ since the base simplex is unimodular. Also $c_j(v)=H b_j-Q_j$, so (11a) and $c_j(w)=A_j/H+(m/H)c_j(v)$ imply
$$
               A_j<(H-m)(n_j+1)+m Q_j .
$$
For each $m$ the verifier takes the largest $U_j$ in each required residue class below this bound. The nonnegative differences $U_j-A_j$ are multiples of $H$ summing to $\sum U_j-H+m$. Enumerating the first two differences within that budget and determining the third is exhaustive, including negative $A_j$.

For $\theta\ge0,\ \theta m\le H$, consider the point proportional to
$\theta w+(1-\theta m/H)v$, dividing by $1+\theta(1-m/H)$. Its shift is $g+\theta A/H^2$. Thus (7a) implies
$$
            \sum_j\left\lfloor
             \frac{n_j+q Q_j-q\theta A_j/H}{H}
                       \right\rfloor\le q-1 .
\tag{17}
$$
Again the lower argument is strict. For every enumerated triple with $\max A_j>96$, [pikhurko-wide.py](pikhurko-wide.py) finds a violation for $1\le q\le H$ and an allowed rational $\theta$ from its finite list. Thus the claimed bound holds. The lists of angles in (16)–(17) need not be exhaustive; a single violation discards a candidate.

Finally, for each of the 11 templates the script finds an integer $2\le k<H$ such that the least residues $k_j=k Q_j\bmod H$ are all at least two and $k+\sum k_j=H$. In the order of its output the successful multipliers are
$$
                         5,5,4,7,5,7,5,7,7,7,7 .
$$
The integral point $k x-\sum_j\lfloor k Q_j/H\rfloor v_j$ has barycentric coordinates $(k,k_1,k_2,k_3)/H$. All are at least $2/H$, so this point sees every vertex with weight $1/48$, and therefore sees the whole polytope. This finishes dimension three and above.

## 7. The plane

Here set $K=B/\ell=(\ell+1)(\ell^2+\ell+2)$. Suppose no interior sublattice point sees the polygon with weight $1/K$. For a facet $e$ let $f_e$ be the primitive integral affine functional vanishing on it and nonnegative on $P$. The desired condition at $x$ is exactly
$$
                       K f_e(x)\ge\max_P f_e\qquad\text{for all }e .
$$
At an interior sublattice point all $f_e(x)$ are positive integers, so some facet has height $H=\max_P f_e>K$. The normalized area $A=2\operatorname{area}(P)$ is an integer at least $H$ by the triangle on that facet and a farthest vertex.

Let $w$ be the lattice width of $P$, the minimum width in a primitive integral direction. We first show $w\ge\ell+2$. Choose integral unimodular coordinates and an integral translation so that the width is in the second coordinate, ranging from $0$ to $w$. The prescribed sublattice may become a coset of $\ell\mathbb Z^2$. Let $D(t)$ denote horizontal section length at ordinate $t$, and choose an interior coset point at height $s$, so $\delta=\min(s,w-s)\ge1$. Concavity gives
$$
                         A\le w^2D(s)/\delta .
$$
Indeed, reflecting if necessary, take $s\le w/2$. A supporting line above $D$ at $s$ has slope at most $D(s)/s$ by nonnegativity at $0$. Integrate the line over $[0,w]$.

Any point of $P$ can occur with weight at least $\delta/w$ in some point of the section at $s$, by interpolation with a point at height $0$ or $w$. Thus a point of that section at distance at least $w D(s)/(K\delta)$ from both endpoints sees all of $P$ with weight $1/K$: it sees every point of the section with weight $w/(K\delta)$, and weights multiply. If the trimmed length were at least $\ell$, it would contain a point of the prescribed coset. Hence
$$
         D(s)(1-2w/(K\delta))<\ell,\qquad
                          K\delta<\ell w^2+2w ,
$$
using $A>K$ when the factor is positive (otherwise the second inequality is immediate). Since $\ell(\ell+1)^2+2(\ell+1)=K$, this forces $w\ge\ell+2$.

Now choose a maximum-area triangle centroid $y$ as in §1. Every point in $(3/K)y+(1-3/K)P$ sees the polygon with weight $1/K$, so this core is free of the prescribed coset. Translate it and scale by $1/\ell$ to obtain a lattice-free convex body of width $u=(1-3/K)w/\ell>1$ and normalized area $A(1-3/K)^2/\ell^2$.

We use [G. Averkov and C. Wagner, *Inequalities for the lattice width of lattice-free convex sets in the plane*, Theorems 2.1–2.2](https://arxiv.org/pdf/1003.4365#page=2): the width bound is Hurkens's theorem, and the area estimate is Averkov–Wagner's. In normalized-area units these imply
$$
            u\le1+2/\sqrt3,\qquad
            A(1-3/K)^2/\ell^2\le u^2/(u-1).
$$
For $1<u\le2$ this is their (2.3) doubled. For $u>2$ their doubled (2.4) is $6u^2/(3u+1-\sqrt{1+6u-3u^2})$, at most $u^2/(u-1)$ because $7-3u>0$ and $(7-3u)^2-(1+6u-3u^2)=12(u-2)^2$. It follows that
$$
               K<A\le\frac{\ell w^2}{w-\ell-3w/K}.
\tag{18}
$$
If $\ell\ge2$, then $K\ge24$ and $w\le(5/2)\ell$. The convex quadratic $\ell w^2+3w-K(w-\ell)$ is negative throughout $[\ell+2,(5/2)\ell]$: its endpoint values are $-\ell^3+\ell+2$ and $\ell(-6\ell^3+13\ell^2-18\ell+18)/4$. This contradicts (18).

We are left with $\ell=1$, $K=8$, $w=3$ by the width bounds. Then (18) gives $9\le H\le A\le10$. If $P$ is a triangle, the simplex theorem applies. Otherwise triangulate using the triangle on the facet of height $H$ and a farthest vertex. The triangle's normalized area is $H$ times the integral edge length of the base. Every additional triangle costs at least one, so necessarily $H=9$, the base has integral length one, and $P$ is a quadrilateral obtained by attaching one unimodular triangle to a nonbase side.

By integral unimodular equivalence take the base to be $(0,0),(1,0)$ and the apex $(m,9)$, with the extra triangle on the side from $(0,0)$ to the apex; a shear gives $0\le m<9$. The fourth vertex $(a,b)$ satisfies $0\le b\le9$ and $mb-9a=1$. Thus $m=1,2,4,5,7,8$ and $b$ is its inverse modulo nine in $\{1,\ldots,8\}$. The first two cases have width at most two horizontally, $m=5$ in direction $(2,-1)$, and $m=8$ in direction $(1,-1)$. For $m=4,7$ use respectively the points $(1,2),(2,2)$. In counterclockwise edge order starting at the base, the pairs (value at the point, maximum over the polygon) of the nonnegative edge determinants are respectively
$$
     (2,9),(6,9),(1,3),(1,7)
      \qquad\text{and}\qquad
     (2,9),(3,9),(3,6),(2,4).
$$
Each satisfies the required factor eight; primitiveness is immaterial for this comparison. This final contradiction proves the theorem. $\square$
