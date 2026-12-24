# The Zaks–Perles–Wills bound and rigidity for lattice simplices

**Priority correction (14 December 2026).** [Liu–Tang–Tao–Zhang posted manuscripts on 20 November 2026](https://github.com/Jinlong-Tang/Zaks-Perles-Wills-Volume-Conjecture/commit/0164bcae0ed695328af3c55733c514e9c6a90724), predating this research branch. Their lattice-simplex manuscript states the same sharp bound and equality classification in dimensions $d\ge4$, and their general-polytope manuscript states the exact bound and rigidity for arbitrary lattice polytopes. This file is retained as an independent comparison draft, **not counted as a novel result**. This notice concerns the overlap of statements, not an external validation of either proof.

Research draft. All volumes denoted by $V$ are normalized: $V=d!\operatorname{vol}$.

Let $s_1=2$, $L_0=1$, $L_i=s_1\cdots s_i$, and $s_{i+1}=L_i+1$.

**Theorem.** For every $d\ge4$, every $d$-dimensional lattice simplex with $k\ge1$ interior lattice points satisfies
$
 V\le (k+1)(s_d-1)^2.
$
Equality holds exactly for the affine unimodular copies of
$
 \operatorname{conv}\big(0,s_1 e_1,\ldots,s_{d-1}e_{d-1},(k+1)(s_d-1)e_d\big).
$

This is the simplex part of [Averkov–Krümpelmann–Nill, Conjecture 1.1](https://arxiv.org/pdf/1710.08646), which traces the example to Zaks, Perles and Wills (1982) and the explicit conjecture to [Balletti–Kasprzyk, Conjecture 1.5](https://arxiv.org/pdf/1612.08918). It does **not** settle the nonsimplicial polytope case. For simplices with $k=1$ the sharp result is due to [Averkov–Krümpelmann–Nill](https://arxiv.org/abs/1309.7967); their general estimate in Theorem 1.2 of the first reference is $k(d+1)(s_d-1)^2$. [Averkov's local optimality result](https://arxiv.org/abs/1803.04852) assumes a facet with exactly one lattice point in its relative interior. Dimension three is separate: see [Liu–Tang–Tao–Zhang](https://arxiv.org/abs/2611.22337) for $k\ge3$ and the earlier classifications they cite for $k=1,2$. There is an exception to uniqueness for $(d,k)=(3,1)$.

The proof uses two refinements of the barycentric box method. First, opposite orderings give the sum of two box volumes with a loss of only one point. Second, if two boxes are both close to filling the interior lattice set, their sides cannot be very different in a common coordinate: one can change the reference point of a large subcollection in one box to produce a disjoint set. The second observation matters even when no individual box pair certifies the bound. The numerical estimates below use terminating decimals as exact rationals.

## 1. Counting with one or two boxes

Write $I$ for the $k$ positive barycentric vectors of lattice points of the simplex. Their coordinate sums are one. On omitting coordinate $j$, the vectors of **all** lattice points form a lattice $\Lambda_j$ of covolume $1/V$ containing $\mathbb Z^d$: use the vertex at $j$ as origin and the other edge vectors as columns. In particular any integral combination of lattice barycentric vectors and the unit vectors whose coordinate sum is one is again a lattice barycentric vector.

For $\beta\in I$ put $P_j(\beta)=\prod_{\ell\ne j}\beta_\ell$. A half-open box with these side lengths in the coordinates other than $j$ has, on average over translation, $VP_j(\beta)$ points of $\Lambda_j$, by integration over a fundamental domain. Complete each such point to coordinate sum one. For **any nonempty subset** of those points choose $p$ minimizing its $j$-th coordinate. Then
$
                    q\longmapsto \beta+q-p
$
injects the subset into $I$: coordinate $j$ does not decrease and every other coordinate changes by strictly less than its width in absolute value. Thus $VP_j(\beta)\le k$, the usual single-box estimate of Pikhurko.

**Pair inequality.** For distinct $j,\ell$,
$
 V\big(P_j(\beta)+P_\ell(\beta)\big)
 =V(\beta_j+\beta_\ell)\prod_{i\ne j,\ell}\beta_i\le k+1.                 \tag{1}
$
Indeed, use the translation-invariant total order comparing first $z_j/\beta_j-z_\ell/\beta_\ell$ and breaking ties lexicographically on the full vector. In the box omitting $j$ take the *least* $p$ in this order. The image $x=\beta+q-p$ has $x_j/\beta_j\ge x_\ell/\beta_\ell>0$, and the other coordinates are positive by the box condition. In the box omitting $\ell$ take the *greatest* $p$ in the same order. The images lie on opposite sides of $\beta$ in the total order and intersect at most at $\beta$. An empty box contributes nothing. This proves the cardinality bound for every pair of translates, hence (1) by averaging.

**Change of reference point.** If $\beta,\gamma\in I$, $i\notin\{j,\ell\}$, and $\gamma_i\ge4\beta_i$, then
$
                 V\big(P_\ell(\gamma)+2P_j(\beta)\big)\le2k.             \tag{2}
$
Use the single-box construction on two translates, with images $B,G$, respectively. If the overlap is nonempty, restrict the second box to the preimages of $B\cap G$. In coordinate $i$ these preimages have range strictly less than $2\beta_i$, since all their images are in $B$ and lie in $(0,2\beta_i)$. Choose a new reference point minimizing coordinate $\ell$ in this restricted set. Its new image lies in $I$ and has coordinate $i$ strictly greater than $\gamma_i-2\beta_i\ge2\beta_i$, so is disjoint from $B$. Hence
$
 |B|+|G|-k\le |B\cap G|\le k-|B|.
$
This holds also for empty overlap. Average over translates. Both strict inequalities use half-open boxes; no boundary count is lost.

## 2. A central point and its two smallest coordinates

Put
$
 n=d-1,\qquad T=L_{n-1},\qquad s=s_n=T+1,\qquad L=L_n=Ts,\qquad
 r=1/L,\qquad a_i=1/s_i .
$
Thus $n\ge3,\ T\ge6$, and $\sum_{i\le j}a_i=1-1/L_j$.
Suppose henceforth that
$
                            V\ge(k+1)L^2.                               \tag{3}
$
In particular each single product is strictly less than $r^2$ and every pair sum in (1) is at most $r^2$.

Choose $\beta\in I$ maximizing its smallest coordinate and order its coordinates as
$
              b_1\ge\cdots\ge b_n\ge u\ge h>0,\qquad R=u+h.
$
Write $\delta_i=b_i-a_i$, $e_j=\sum_{i\le j}\delta_i$, and $e=e_n=r-R$. The pair and generalized product-sum inequalities give
$
 F:=R\prod_{i=1}^n b_i\le r^2,\qquad
       \prod_{i\le j}(b_i-h)\le1-\sum_{i\le j}b_i=1/L_j-e_j
                  \quad(1\le j\le n).                                  \tag{4}
$
For the latter, as in Averkov–Krümpelmann–Nill, a violation gives a nonzero integer vector $(z_i)_{i\le j}$ with
$
                  |z_i-mb_i|<b_i-h,\qquad m=\sum_{i\le j}z_i.
$
Indeed the linear map $z\mapsto(z_i-mb_i)$ has determinant $1-\sum_{i\le j}b_i>0$; apply Minkowski's convex body theorem to the open symmetric box in its image lattice. We have $m\ne0$ since all widths are below one; change signs to make $m>0$. Then $(1+m)\beta-\sum_{i\le j} z_i e_i^{\rm std}$ has coordinate sum one and every coordinate greater than $h$, a contradiction. Here $e_i^{\rm std}$ denotes a unit vector.

We use ordinary majorization: among decreasing positive lists of equal sum, larger initial sums make the product no larger, by concavity of $\log$. The same applies after subtracting a common constant while entries remain positive. If instead all sums of the smallest entries are larger, the product is at least as large, by the increasing concave form of the same inequality.

First,
$
                               e_j\le h.                                 \tag{5}
$
In fact at a first violation $1/L_j>h$, and the sums of the smallest entries of $(b_i)_{i\le j}$ exceed those of $(a_1+h,a_2,\ldots,a_j)$, by the earlier prefix bounds. Thus
$
 \prod_{i\le j}(b_i-h)\ \ge\ {1\over L_j}\left(1-h\sum_{i=2}^j s_i\right)
 \ \ge\ 1/L_j-h
$
since $\sum_{i=2}^j s_i\le L_j$ by induction. This contradicts (4).

We next prove
$
                                  R<1.5r.                                \tag{6}
$
Here are details of the coarse estimate, including the possibility $R>b_n$. Write $z=R/2$, so $z\le1/(n+2)$ and $b_n\ge z$. If $z\ge.75r$, define
$
 z_0={1\over n+2},\qquad z_t={1\over(n-t+3)L_t}\ (1\le t\le n-1),
 \qquad z_n=.75r .
$
These decrease. On $z_{t+1}\le z\le z_t$, $0\le t<n$, take the following comparison list of length $n$ and sum $1-2z$. Its first $t$ entries are $a_1+z,a_2,\ldots,a_t$ if $t>0$; its last $n-t-1$ entries are $z$; fill the remaining entry by the sum. That entry is $1/L_t-(n-t+2)z$ for $t>0$, or $1-(n+1)z$ for $t=0$. The endpoint inequalities make this list decreasing (for the last interval use $3z\ge r$ when comparing to $a_n$). Its prefix sums dominate: up to $t$ use (5), afterwards the lower bound $z$ on the last entries. Hence $F$ is at least $2z$ times its product. This lower bound is log-concave on each interval, so it suffices to check endpoints.

At $z_n$ the ratio of the bound to $r^2$ is at least $1.5(s-2.25)/T>1$. At $z_0$ it is $2 L_n^2/(n+2)^{n+1}>1$ for $n\ge3$ (start at $3$ and use $L_{n+1}>L_n^2$). At $z_t$ with $1\le t<n$, putting $m=n-t$, the ratio is at least
$
                    {2 L_n^2\over (m+3)^{m+1}L_t^{m+2}} .
$
For $m=1$ this is $s^2/(8T)>1$; for $m=2$ it is at least $2(L_t+1)^4/5^3>1$. For $m\ge3$, $L_n\ge L_t^{2^m}$ gives the lower bound $2^{\,2^{m+1}-m-1}/(m+3)^{m+1}>1$, already true at $3$ and increasing. This proves (6).

## 3. Bounds on individual deviations

Write
$
        D=\sum_i(\delta_i)_+,\qquad N=\sum_i(-\delta_i)_+,\qquad e=D-N.
$
We will show, under (3),
$
 h\le .52r,\qquad N\le1.17D,\qquad
                 \delta_i\le {h\over 1+L/s_i}\quad(1\le i\le n).          \tag{7}
$
All the jumps used below are integer multiples $m\beta$ corrected by integer vectors to restore coordinate sum one. If all entries other than one exceed $h$, the remaining entry must be at most $h$, by our choice of $\beta$. For $j\le t$, the integer $1+L_t/s_j$ is zero modulo $s_j$ and one modulo each $s_i$ with $i\le t,\ i\ne j$; this follows from $L_{j-1}=s_j-1$ and $s_i\equiv1\bmod s_j$ for $i>j$.

### 3.1. Dimensions at least five

Here $n\ge4,\ T\ge42$. The list
$
                       c=(a_1+h,a_2,\ldots,a_{n-1},a_n+e-h)
$
is decreasing, positive even after subtracting $h$ by (6), and majorizes $b$ by (5). For $e<0$, put $w=-e/r\in(0,.5)$. Then
$
  1\ge F/r^2\ge(1+w)(1-s(h+rw)),\qquad
                  w(T-1-w)\le (1+w)h/r .
$
Using $h/r\le(1+w)/2$ gives $w\le1.5^2/(2\cdot40.5)<.028$, and a second substitution gives $w<.014$. Hence $h\le.51r$ and $-e\le1.05h/T$. For $e\ge0$, (4) and the product of $c_i-h$ give
$
 e\le r h\left(2s+\sum_{i=2}^{n-1}s_i\right)\le 2.24h/T;
$
here $\sum_{i=2}^{n-1}s_i\le.24s$ follows by induction from $10\le.24\cdot43$. Consequently
$
  { \prod b_i\over \prod c_i}
     \le {1\over(1-2.24\cdot.51/T)(1-1.025\cdot.51/T)}
     <1+\min\{1/24,\,2/T\} .                                                          \tag{8}
$

For the first numerical comparison in (8) substitute $T=42$. For the second, the denominator is at least $1-1.666/T$ and $1.666/(1-1.666/42)<2$.

First prove $\delta_i\le h/s_i$ successively in increasing order. For $m=s_i$ a candidate jump has earlier entries $a_j+m\delta_j$, current entry $m\delta_i$, and later entries (including both tails) multiplied by $m$. Indeed the subtracted integers sum to $(s_i-1)(1-1/L_{i-1})+1=s_i-1$. If any earlier entry were $\le h$, for $A=s_{i-1}, C=s_i$ we would have
$
  h-e_{i-1}\ge (1/A-h)/C\ge .99/(AC),
$
since all positive earlier deviations sum to at most $h$ by induction and $Ah\le.51s_{n-1}/L<.01$. We can then transfer $\alpha=1/12$ for $i=2$, or $\alpha=.99/(AC)$ for $i\ge3$, from $c_{i-1}$ to $c_i$ and still have a decreasing list majorizing $b$: only the prefix at $i-1$ shrinks, and $c_{i-1}-c_i\ge (A-1)^2/(AC)\ge2\alpha$. The product ratio of the new list to $c$ is at least
$
                 (1-A\alpha)(1+C\alpha).
$
For $i=2$ this is $1+1/24$. For $A\ge3$ the gain over one is $.99((A-1)^2-.99)/(AC)$, using $C=A(A-1)+1$. When $A=3$ this exceeds $1/24$. For $A\ge7$ it exceeds $2/[A(A-1)]\ge2/T$, since $.99((A-1)^2-.99)(A-1)>.96(A-1)^3>2A^2\ge2C$ and $T\ge L_{i-1}=A(A-1)$. These cases exhaust the Sylvester terms and contradict (8). Thus the earlier entries all exceed $h$, proving the claim by the jump (also for $i=1$, with no earlier entries).

Now $D\le h,\ N\le1.025h$. If $N>D$, then by (4)
$
                 1\ge (1-sN)(1+L(N-D)).
$
Indeed $\prod(1+s_i\delta_i)\ge1-sN$. Thus $N-D\le N/[T(1-sN)]<.025N$ and in all cases $N\le1.03D$.

For each $i<n$ take first the multiplier $m=1+T/s_i$. A candidate has entries $a_j+m\delta_j$ for $j<n,\ j\ne i$, entry $m\delta_i$ at $i$, and all remaining entries multiplied by $m$. These corrections restore the sum, since the base prefix of length $n-1$ sums to $1-1/T$ and $a_i=(m-1)/T$. The unchanged-base entries exceed $h$ since
$
                    mN\le(1+T/2)1.025\cdot .51r<.3/s .
$
Hence $\delta_i\le h/(1+T/s_i)$.

Finally descend in $i=n-1,\ldots,1$ with $m=1+L/s_i$, now correcting the whole prefix of length $n$ and multiplying the two tails by $m$. At $i=n$ this bound was already obtained with $m=s$. To check the other entries note that $\sum_{j\le t}s_j\le (12/7)s_t$ by induction, with the largest ratio at $t=3$. For $j<n,\ j\ne i$ we have
$
 s_j mN\le
  1.03\cdot.51\cdot.501\,s_{n-1}
             \left({12s_{n-1}\over7T}+{1\over s}\right)<.58
$
since $m\le.501L,\ s_{n-1}^2/T\le7/6,\ s_{n-1}/s\le7/43$. If $\delta_n\ge0$ the last entry of the prefix is safe. Otherwise the descent and the preceding multipliers give
$
 s mN\le 1.03\cdot.51\cdot1.004
     \left({s\over T}{\sum_{j\le i}s_j\over s_i}
                  +{\sum_{i<j<n}s_j\over T s_i}\right)<.98.
$
Indeed $m\le1.004L/s_i$; for $i=1$ the bracket is at most $43/42+1/7$, and for $i\ge2$ it is at most $(43/42)(12/7)+2/21$. As $s h\le.51/42<.02$, all the required entries exceed $h$. This proves (7) for $n\ge4$.

### 3.2. Dimension four

Now $n=3,\ (s_1,s_2,s_3)=(2,3,7),\ L=42$. From (4), $e_1\le h/2$ and $e_2\le2h/3$: otherwise comparison with $(1/2+h/2,1/3+h/6)$ gives
$
 (b_1-h)(b_2-h)\ge(1/2-h/2)(1/3-5h/6)\ge 1/6-7h/12,
$
contradicting (4). The list
$
             (1/2+h/2,\ 1/3+h/6,\ 1/6-2h/3-R)
$
therefore majorizes $b$ and is positive by (6). In particular
$
                   1\ge F/r^2\ge 294R(1/6-4R/3).
$
The right side exceeds one at $R=1.1r$ and increases up to $1.5r$; hence $R<1.1r<.0262,\ h<.0131$. If $e<0$, with $w=-e/r$ as before the comparison gives $w(T-1-w)\le (1+w)(2h/3r)$, so in all cases $e\ge-.15h$.

We claim $b_1>.431,\ b_2>.288$. By (4),
$
                         \prod_{i=1}^3 b_i(b_i-h)\le r^2 .
$
If $b_1\le .34$, use the comparison list with first two entries $(.34,.34)$ and last entry $1-R$ minus their sum. It majorizes $b$. Even replacing $R,h$ by $.0262,.0131$, the displayed product for the list exceeds $r^2$. Thus $b_1>.34$. The multiplier 3 with entries $3b_1-1,\ 3\delta_2,\ 3b_3,\ 3u,\ 3h$ gives $\delta_2\le h/3$, so $b_2<.34$. For $b_1\le.431$ or $b_2\le.288$ use the same test with first entries $(.431,.34)$ or $(.507,.288)$, respectively, since $b_1\le1/2+h/2<.507$. To make the three tests explicit, for $p,q$ in the order just used,
$
 1764\,p q v(p-.0131)(q-.0131)(v-.0131)
             > 1.79,\ 1.35,\ 1.03\quad\text{respectively},\qquad
 v=1-.0262-p-q.
$
All comparisons are decreasing lists with positive entries after subtracting $h$.

The multiplier 7 now gives $\delta_3\le h/7$, since $7b_1-3>h,\ 7b_2-2>h$. The multiplier 4 gives $\delta_1\le h/4$, since $4b_2-1>h$ (use entries $4\delta_1,4b_2-1,4b_3,4u,4h$). Consequently
$
              D\le(1/4+1/3+1/7)h,\qquad N\le D+.15h<.88h.
$
If $N>D$, (4) gives $1\ge(1+2D)(1-7N)(1+42(N-D))$. Since $1-7N>.91$, this implies
$
              42\cdot.91(N-D)\le7N-2\cdot.91D,
$
hence $N\le1.17D$, also true when $N\le D$.

Take the full-prefix multiplier $15=1+42/3$ at index 2. The other prefix entries are $1/2+15\delta_1$ and $1/7+15\delta_3$; the first exceeds $h$ by $N<.88h$. If $\delta_3<0$, then $D\le(7/12)h$ and
$
 h\le {r\over 2-.17(7/12)},\qquad
          h+15N\le {r(1+15\cdot1.17(7/12))\over 2-.17(7/12)}<1/7.
$
Here $2h\le R=r+N-D$. Thus $\delta_2\le h/15$. With multiplier $22=1+42/2$ at index 1, the second entry exceeds $h$ by $h+22N<(1+22\cdot.88)\cdot .0131<1/3$. If $\delta_3<0$, use $D\le(1/4+1/15)h$, so $h+22N\le(1+22\cdot1.17(1/4+1/15))\cdot.0131<1/7$. This proves $\delta_1\le h/22$. Now $D\le(1/22+1/15+1/7)h<.255h$, giving
$
                    h\le r/(2-.17\cdot.255)<.52r .
$
This completes (7).

## 4. A second point with incompatible box widths

Suppose $D>0$. Choose the largest $i$ with $\delta_i>0$ and set $A=L/s_i=a_i/r\ge T$. By (7),
$
 {D\over h}\le\sum_{j\le i}{1\over 1+L/s_j}
          \le {12\over 7A},\qquad {D\over h}<.26 .
$
For the last inequality use $A\ge42$ if $n\ge4$, and the explicit sum $1/22+1/15+1/7$ otherwise. Thus
$
 N/h\le2.01/A,\qquad N/h<.31,\qquad |e|/h<.26.                            \tag{9}
$
Choose $m=A+1+tL$ with $t\ge0$ the least integer such that $X=mh/r\ge1/2$. Then
$
                   1/2\le X\le.52(A+1)\le .61A .
$
Indeed for $t=0$ use (7); otherwise $h/r<1/(2(A+1))$, and $X<1/2+L/(2(A+1))\le(A+1)/2$ since $s_i\le A+1$.

Consider the following lattice barycentric vector $\gamma$:
$
 \gamma_j=a_j+m\delta_j\quad(j\le n,\ j\ne i),\qquad
 \gamma_i=m\delta_i,\qquad \gamma_{n+1}=mu-t,\qquad
 \gamma_{n+2}=mh .
$
The congruences in Section 3 show it differs from $m\beta$ by integers. Its sum is one since $(m-1)r=a_i+t$. Put $Z=(mu-t)/r=A+1-X-me/r$. Then $Z\ge A+1-1.26X>0$ by (9), and
$
        \sum_{j\ne i,\ j\le n}s_jm(-\delta_j)_+
                     \le {2.01X\over AT}<1 .
$
Thus $\gamma\in I$, and omitting coordinate $i$ gives
$
  1>{P_i(\gamma)\over r^2}
       \ge {X\over A}(A+1-1.26X)\left(1-{2.01X\over AT}\right)
       =:f(X).                                                           \tag{10}
$
The function $f$ is log-concave on the interval in question. At $1/2$ it exceeds $1/2$, since $(1+.37/A)(1-1.005/(AT))>1$. At $1.3$ and $.61A$ it exceeds one: lower bounds respectively are
$
 1.3(1-.638/6)(1-2.613/36)>1,\qquad
 .61(1+.2314\cdot6)(1-1.2261/6)>1 .
$
It follows from (10) that $X<1.3$ and $P_i(\gamma)>.5r^2$.

Now $h/r\le X/(A+1)<1.3/7$ and $u/r=1-(h+e)/r$ lies between $1-1.26\cdot1.3/7$ and one. Consequently
$
 {P_{n+2}(\beta)\over r^2}
   \ge (1-sN)\,{u\over r}
   \ge (1-.31\cdot1.3/42)(1-1.26\cdot1.3/7)>.75 .
$
But $\gamma_{n+1}/r=Z\ge A+1-1.26X>4$, so $\gamma_{n+1}>4u$. Applying (2) in this common coordinate yields
$
             2k\ \ge\ V(P_i(\gamma)+2P_{n+2}(\beta))
                      \ >\ 2Vr^2\ \ge\ 2(k+1),
$
a contradiction. Hence $D=0$. By (7) also $N=0$; all $b_i=a_i$, and $R=r$. This forces equality in (1) for the two tail coordinates, and $V=(k+1)L^2$.

## 5. Equality determines the lattice

Continue with $\beta=(a_1,\ldots,a_n,u,h)$. Equality in (1) implies that for each of the two tail omissions the number of lattice points in the corresponding translated half-open box is constant almost everywhere: the sum of the two counts is at most $k+1$ for independent translates and has that average. For boxes with the convention $(0,b]$ in every coordinate, constancy holds at **every** translate. Indeed a sufficiently small positive shift in every coordinate preserves the count at a given translate, by discreteness.

More is true. In the proof of (1) the two images must cover $I$ and intersect exactly at $\beta$. The image on the upper side of $\beta$ is therefore the entire part of $I$ on that side, and likewise on the lower side. These are fixed sets because the order is fixed. Passing back through the map $q\mapsto\beta+q-p$, we conclude:

*For either tail omission, the lattice points in every translated half-open box form a translate of one fixed finite set.*

Here is an elementary consequence for any such lattice and box. If the finite set has $M\ge2$ distinct levels in one coordinate, the lattice contains a pure step of length $b/M$ on that axis, where $b$ is the corresponding width. To see this, hold the transverse intervals fixed and list in increasing order all the levels of points in the resulting infinite strip. This list is locally finite, unbounded in both directions, and every interval $(t,t+b]$ contains exactly $M$ consecutive levels. Thus the level $M$ places after any given level is exactly $b$ higher (compare just before and at that level). Consecutive windows of $M$ levels are translates of the fixed finite set. The displacement from one window to the next is always the same: the first layer of the next window is the second layer of the current window, and the translating vector between those two layers is uniquely determined by the fixed pattern, since a nonempty finite set has no nonzero translational symmetry. This displacement belongs to the lattice. Iterating, its transverse component must vanish since the transverse intervals stay bounded. Its axial component is $b/M$, as claimed.

If any head coordinate has multiple levels in one of our two patterns, we obtain a pure step $p\le a_i/2$ on that head axis in the corresponding projection. Subtracting the step from $\beta$ decreases $a_i$ by $p$ and increases the omitted tail by $p$. This is an interior point, and its pair sum in (1) divided by $r^2$ is
$
                        (1-p/a_i)(1+p/r)>1
$
since $p<a_i-r$. This is impossible. Thus all head entries in both images are constant, necessarily $a_i$ because both contain $\beta$. In particular all of $I$ has these heads.

For $k=1$, the equality characterization already follows from [Averkov–Krümpelmann–Nill, Theorem 2.2](https://arxiv.org/abs/1309.7967). For $k\ge2$ at least one of the two patterns has more than one point. Use this projection, with remaining tail $z$ and lattice $\Lambda$. The step conclusion gives a pure vertical step $p=z_\beta/M\le r$, where $z_\beta$ is the remaining tail of $\beta$. In particular $(a_1,\ldots,a_n,0)\in\Lambda$. The $s_i$ are pairwise coprime, so integer multiples and the integer grid give
$
                       \left(\prod_i a_i\mathbb Z\right)\times\{0\}
                             \ \subseteq\ \Lambda
$
by the Chinese remainder theorem. No further head residues are possible: reduce any such point using this grid to have heads in $(0,a_i]$, at least one strictly smaller than $a_i$, and use the vertical step to arrange $z\in(0,p]$. The sum of the retained coordinates is then strictly below one, giving an interior point with nonstandard heads. It follows that $\Lambda$ is the product of the displayed head grid with its pure vertical lattice. Covolume $1/V$ makes that last spacing $1/((k+1)L)$. The barycentric coordinate change followed by scaling by the reciprocal spacings maps the ambient lattice bijectively to $\mathbb Z^d$, and sends the simplex to the one stated in the theorem.

Conversely, in that simplex every interior lattice point has its first $n$ coordinates equal to one, since increasing any one of them uses at least $1/s_n>r$ of the barycentric budget left over after those ones. Its last coordinate can be any of $1,\ldots,k$. Its normalized volume is the product of its intercepts, $(k+1)L^2$, as required.
