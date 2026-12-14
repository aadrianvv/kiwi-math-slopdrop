# Pikhurko's barycentric constant for every dimension and sublattice

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r308.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

This proof is analytic. See the [general-polytope theorem](PROOF.md) for the additional geometric argument and the two finite checks it requires.

Let $d,\ell\ge1$ be integers. For a full-dimensional lattice simplex $S\subset\mathbb R^d$, set $I_\ell(S)=\operatorname{int}S\cap\ell\mathbb Z^d$ and let $m_S(w)$ be the smallest barycentric coordinate of $w$ in $S$. Define
$$
 \beta(d,\ell)=\inf_{S:\ I_\ell(S)\ne\varnothing}\ \max_{w\in I_\ell(S)}m_S(w).
$$
Here the vertices of $S$ are in $\mathbb Z^d$, not necessarily in $\ell\mathbb Z^d$. There is no restriction on the positive number of interior sublattice points.

Put $T_0=\ell,\ t_i=T_{i-1}+1,\ T_i=T_{i-1}t_i$; thus $t_{i+1}=t_i^2-t_i+1$.

**Theorem.** For all $d,\ell\ge1$,
$$
                 \boxed{\displaystyle \beta(d,\ell)={\ell\over t_d^2-1}} .
$$
Equivalently the sharp uniform upper bound for the minimum coefficient of asymmetry about an interior $\ell\mathbb Z^d$-point of a lattice **simplex** is $(t_d^2-1)/\ell-1$. Indeed for a simplex the coefficient at $w$, the maximum over lines through $w$ of the ratio of opposite chord lengths from $w$, is $1/m_S(w)-1$: reflecting a scaled copy about $w$ stays in $S$ precisely when each resulting vertex has nonnegative barycentric coordinates.

This is the candidate suggested by [O. Pikhurko, *Lattice points in lattice polytopes*, Mathematika 48 (2001), pp. 15–16, equations (3)–(6)](https://opikhurko.warwick.ac.uk/E/Pikhurko01m.pdf). Dimension one is already in that paper. For $\ell=1$, compare [Averkov–Krümpelmann–Nill, Theorem 1.4(a)](https://arxiv.org/pdf/1710.08646), which guarantees a smallest coordinate of at least $1/[(d+1)(t_{d+1}-1)]$. The proof below uses their product-sum method together with positive and negative integer jumps.

For the ordinary lattice the shifted product–sum inequalities and a related Sylvester multiplier also occur in the [volume manuscript of Liu–Tang–Tao–Zhang](https://github.com/Jinlong-Tang/Zaks-Perles-Wills-Volume-Conjecture/blob/0164bcae0ed695328af3c55733c514e9c6a90724/ZPW-LatticeSimplex13.tex#L629-L642), including [a head estimate under an additional product hypothesis](https://github.com/Jinlong-Tang/Zaks-Perles-Wills-Volume-Conjecture/blob/0164bcae0ed695328af3c55733c514e9c6a90724/ZPW-LatticeSimplex13.tex#L1440-L1458). We claim neither of those ingredients as new. The point below is the uniform threshold for arbitrary $\ell$ and arbitrary positive interior count, using in particular the inverse-period jump.

## 1. Scaling and jumps

Set
$$
 n=d-1,\qquad L=T_n=t_d-1,\qquad B=L(L+2),\qquad
 r=1/L,\quad h_*=1/B,\quad a_i=1/t_i.
$$
We have $\sum_{i\le j}a_i=1/\ell-1/T_j$ and $\prod_{i\le j}a_i=\ell/T_j$.
Choose $w\in I_\ell(S)$ maximizing the smallest barycentric coordinate. Divide all its coordinates in the barycentric system by $\ell$ and order this scaled list as
$$
                  b_1\ge\cdots\ge b_n\ge u\ge h>0 .
$$
Its sum is $1/\ell$. Write $\delta_i=b_i-a_i,\ e_j=\sum_{i\le j}\delta_i,\ e=e_n$, with $e=0$ for $n=0$. Then $u=r-e-h$. We must prove $h\ge h_*$; assume throughout the lower-bound proof that $h<h_*$. In particular
$$
                       h<r(r-2h).                                      \tag{1}
$$

An admissible **jump** is multiplication of the scaled list by any integer $m$, followed by adding an integer vector to restore the sum $1/\ell$. Such a list cannot have every entry strictly larger than $h$. Indeed, writing the vertices as $v_i$, the new point would be $mw+\ell\sum z_i v_i$ for integers $z_i$, an interior sublattice point with strictly better minimum. This argument also applies when $m<0$.

For every prefix of the list $c=(b_1,\ldots,b_n,u)$ we have
$$
              \prod_{i=1}^j(c_i-h)\le1-\ell\sum_{i=1}^j c_i .           \tag{2}
$$
To see this, the linear map $z\mapsto(z_i-\ell c_i\sum z_j)_i$ on this prefix has determinant $1-\ell\sum_{i=1}^j c_i>0$. If (2) fails, Minkowski's convex body theorem on its image lattice supplies a nonzero integer vector $z$ satisfying $|z_i-\ell c_i q|<c_i-h$ for every prefix entry, where $q=\sum z_i$. Since $c_i-h<1$, $q\ne0$; change signs to take $q>0$. Multiplication by $1+\ell q$ and subtraction of $z$ on the prefix contradict the jump observation. In particular
$$
                   \prod_{i=1}^n(b_i-h)\,(u-h)\le\ell h.                \tag{3}
$$

For use below, the elementary divisibilities are
$$
 t_j\equiv1\pmod{t_i}\quad(i<j),\qquad
 1+L/t_i\equiv0\pmod{t_i},\quad
 1+L/t_i\equiv1\pmod{t_j}\quad(j\le n,\ j\ne i).
$$
Indeed $L/t_i=T_{i-1}\prod_{i<j\le n}t_j$ and $T_{i-1}=t_i-1$.

## 2. The head estimate

We isolate the estimate needed for the final argument.

**Lemma.** Under $h<h_*$, if $n\ge1$, the head entries satisfy
$$
 \delta_i\le h/t_i,\qquad
 a_i+(L+1)\delta_i>h\qquad(1\le i\le n).                                \tag{4}
$$

**Proof for $n\ge2,\ T:=T_{n-1}\ge6$.** Here $s:=t_n=T+1,\ L=Ts\ge42$. Write $x=h/r<1/(L+2)\le1/44$. We use majorization in the following elementary forms: for decreasing positive lists of equal sum, larger initial sums make the product no larger; if all sums of the smallest entries are larger, the product is at least as large. These follow from concavity and increasing concavity, respectively, of $\log$.

First $e_j\le h$ for all $j\le n$. At a first violation we have $1/T_j>h$, and all sums of the smallest entries of $(b_i)_{i\le j}$ exceed those of $(a_1+h,a_2,\ldots,a_j)$. After subtracting $h$, comparison gives
$$
       \prod_{i\le j}(b_i-h)
         \ge {\ell\over T_j}\left(1-h\sum_{i=2}^j t_i\right)
         \ge \ell(1/T_j-h),
$$
since $\sum_{i=2}^j t_i\le T_j$ by induction. This contradicts (2).

Next we show $e>-.8h$. All terminating decimals in the proof stand for exact rationals. Otherwise $u-h=r-e-2h\ge r-1.2h$, and the list
$$
              (a_1,a_2-h,\ldots,a_{n-1}-h,\ a_n-2.8h,\ r-1.2h)
$$
majorizes $(b_1-h,\ldots,b_n-h,u-h)$: the two sums agree, the prefixes through $n-1$ use $e_j\le h$, and the last comparison uses $u-h\ge r-1.2h$. The comparison list is positive and decreasing since $a_n=Tr,\ T\ge6$. Thus the left side of (3) is at least
$$
 \ell r^2\big(1-(T+2.8s)h\big)(1-1.2x)
 \ \ge\ \ell r^2(1-3.8x/T)(1-1.2x)
 \ >\ \ell r^2(1-2x)>\ell h ,
$$
using $\sum_{i=2}^{n-1}t_i\le T$, $3.8/T+1.2<2$, and (1). This is impossible.

Now
$$
             C=(a_1,a_2-h,\ldots,a_{n-1}-h,\ a_n+e-2h)
$$
majorizes the positive list $(b_i-h)_{i\le n}$. Its product is at least $\ell r(1-3.8x/T)$ by the same calculation. Since $u-h\ge r-3h$, (1) and (3) yield
$$
 {\prod_{i\le n}(b_i-h)\over\prod_{i\le n} C_i}
   <{1-2x\over(1-3x)(1-3.8x/T)}
   < 1+{1\over4T}.                                                       \tag{5}
$$
For the last inequality the excess over one is at most
$$
 x\,{1/(1-3/44)+3.8/6\over 1-3.8/(6\cdot44)}
       <1.74x<1/(4T),
$$
since $L=T(T+1)$ and $T\ge6$.

We prove $\delta_i\le h/t_i$ successively in increasing order. The multiplier $m=t_i$ gives the jump with earlier entries $a_j+m\delta_j$, current entry $m\delta_i$, and later entries simply multiplied by $m$. Indeed the subtracted integers sum to $(m-1)(1/\ell-1/T_{i-1})+1=(m-1)/\ell$. If an earlier entry were $\le h$, write $A=t_{i-1}$ and $D=t_i=A(A-1)+1$. Then
$$
                  h-e_{i-1}\ge(1/A-h)/D\ge .99/(AD).
$$
Here the earlier positive deviations sum to at most $h$ by induction, and $Ah\le Th<.01$. We could therefore transfer $\alpha=1/12$ if $A=2$, or $\alpha=.99/(AD)$ if $A\ge3$, from $C_{i-1}$ to $C_i$ and still have a decreasing list majorizing $(b_j-h)_{j\le n}$. Only the prefix at $i-1$ shrinks, and
$$
          C_{i-1}-C_i\ge (A-1)^2/(AD)\ge2\alpha .
$$
The transfer increases the product by the relative amount
$$
 {\alpha(C_{i-1}-C_i-\alpha)\over C_{i-1}C_i}
 \ \ge\
 \begin{cases}
  1/24,&A=2,\\[2pt]
  .99((A-1)^2-.99)/(AD),&A\ge3 .
 \end{cases}
$$
Here $C_{i-1}C_i\le1/(AD)$. The second quantity exceeds $1/[4A(A-1)]$ because $.99((A-1)^2-.99)(A-1)>D/4$ for $A\ge3$. Since $T\ge A(A-1)$ and $T\ge6$, either case contradicts (5). Thus every earlier entry of the jump exceeds $h$, forcing $m\delta_i\le h$, as claimed. This also starts the induction when $i=1$.

Consequently $\sum_i(\delta_i)_+\le h$ and $\sum_i(-\delta_i)_+<1.8h$. Thus $a_i+(L+1)\delta_i\ge Tr-1.8(L+1)h>h$. This finishes (4) in this range.

**Proof for $n=2,\ell=1$.** Here $L=6,\ h<1/48$, and (3) reads
$(b_1-h)(b_2-h)(u-h)\le h$. By (2), $b_1\le(1+h)/2$.
We claim first $b_1>(1+h)/3$. Otherwise $u\ge(1-5h)/3$ and
$$
             (b_1-h)(b_2-h)(u-h)\ge((1-8h)/3)^3>1/48.
$$
Thus the multiplier 3 with entries $3b_1-1,\ 3\delta_2,\ 3u,\ 3h$ forces $\delta_2\le h/3$, so $b_2\le(1+h)/3$. Also $\delta_1\le h/2$.

If $7b_1-3\le h$ or $7b_2-2\le h$, respectively, there are upper bounds $(p,q)$ for $(b_1,b_2)$ given by
$$
 \left({3+1/48\over7},{1+1/48\over3}\right)
   \quad\text{or}\quad
 \left({1+1/48\over2},{2+1/48\over7}\right).
$$
The list $(p,q,1-h-p-q)$ is decreasing and majorizes $(b_1,b_2,u)$ in either case. After subtracting $h$ the comparison product is at least
$$
             (p-1/48)(q-1/48)(1-2/48-p-q)>1/48 .
$$
Indeed multiplying the last expression before the inequality by 48 gives more than $1.17$ and $1.002$, respectively, by direct substitution. This contradicts (3). Thus $7b_1-3>h,\ 7b_2-2>h$, exactly the remaining assertions of (4). This covers the only $n\ge2$ case with $T<6$.

**Proof for $n=1$.** Here $s=t_1=\ell+1,\ L=\ell s,\ a_1=\ell r,\ \delta_1=e$. The multiplier $s$ with first entry $s b_1-1$ gives $e\le h/s$. We need only consider $e=-E<0$. Ordering gives $2E\le a_1-r+h$. If $\ell=1$ this gives $E\le h/2$, so $a_1-3E>h$ since $h<1/8$. Otherwise (1) and (3) imply
$$
  (a_1-E-h)(r+E-2h)\le\ell h<a_1(r-2h),
$$
hence $E(a_1-r+h-E)<h(r-2h)$. Thus $E<2h/(\ell-1)$. For $\ell=2$, $a_1=1/3>15h$ and $L=6$; for $\ell\ge3$, $E<h$ and $a_1=\ell r>(L+2)h$. Both give $a_1-(L+1)E>h$. This finishes the lemma. $\square$

## 3. Crossing the candidate threshold

Use $m=L+1$. The jump has head entries $a_i+(L+1)\delta_i$, and last two entries
$$
                  (L+1)u-1=r-(L+1)(e+h),\qquad (L+1)h .
$$
Indeed each $t_i$ divides $L$ and $\sum a_i=1/\ell-r$. By (4) and the jump principle the penultimate entry is at most $h$. Thus
$$
                    e\ge {L+2\over L+1}(h_*-h)>h_*-h>0.                 \tag{6}
$$
For $n=0$ the same jump with no heads contradicts $e=0$, settling dimension one. In all other cases (4) now implies
$$
                  \sum_i(-\delta_i)_+<\sum_i(\delta_i)_+\le h .
$$

For each $i\le n$, put $m_i=1+L/t_i+L$. The congruences in Section 1 give the jump
$$
        a_j+m_i\delta_j\ (j\ne i,\ j\le n),\qquad m_i\delta_i,\qquad
        m_i u-1=a_i+r-m_i(e+h),\qquad m_i h ,
$$
where the displayed $m_i\delta_i$ occupies position $i$. These entries sum to $1/\ell$ since $(m_i-1)r=a_i+1$. We claim
$$
                               \delta_i\le h/m_i .                     \tag{7}
$$
For $n\ge2,\ T=T_{n-1}\ge6$, we have $m_i\le1+1.5L$, $a_j\ge Tr$, and $0<e\le h$. Thus $a_j-m_i h>h$ and $a_i+r-2m_i h>h$, using $(L+2)h<r$. For $n=2,\ell=1$, $m_i\le10,\ a_j\ge1/3$, so $a_j-10h>h,\ a_i+r-20h>h$. For $n=1$, there is no other head, $m_1=s^2$ with $s=\ell+1$, and $e\le h/s$; the penultimate entry is at least $s r-s(s+1)h>h$ since
$s(L+2)-s(s+1)-1=s(s-1)^2-1>0$. These checks leave only entry $i$ able to be at most $h$, giving (7).

Finally the reference list
$$
                c_*=(a_1,\ldots,a_n,(L+1)h_*,h_*)
$$
has sum $1/\ell$ and $Bc_*$ is integral. Thus the **inverse-period jump**
$$
                   c'=c_*+(1-B)\big((b_1,\ldots,b_n,u,h)-c_*\big)       \tag{8}
$$
is admissible. Its last coordinate is $h_*+(B-1)(h_*-h)>h$. Its penultimate coordinate is $(L+1)h_*+(B-1)(e-(h_*-h))>h$ by (6). Each head is at least
$$
                  a_i-(B-1)h/m_i>a_i-1/m_i>h .
$$
Indeed for $n\ge2$ we have $a_i\ge2r,\ m_i>L$. For $n=1$, $a_1-1/m_1=(s-1)/s^2>1/B$ for $s\ge2$. This is the forbidden strict improvement of every entry and proves the lower bound.

For a concrete illustration of the negative multiplier, take $d=2,\ell=1$ and the triangle with ordered vertices $0,100e_1,100e_2$. The point $(37,12)$ has list $(.51,.37,.12)$. Here $B=8,\ c_*=(1/2,3/8,1/8)$, so (8) sends this list to
$$
                   -7(.51,.37,.12)+(4,3,1)=(.43,.41,.16),
$$
the point $(41,16)$. It illustrates the improvement, not an assertion that the starting point maximizes the minimum.

## 4. Sharpness

Use Pikhurko's example
$$
 S=\operatorname{conv}(t_1 e_1,\ldots,t_d e_d,-e_d).
$$
For an interior point of $\ell\mathbb Z^d$, the first $d-1$ coordinates are positive multiples of $\ell$. They must equal $\ell$: after reserving those values only $\ell/L$ of ordinary barycentric weight remains, and any increase uses at least that much. The last coordinate lies strictly between $-\ell/L$ and $(L+1)\ell/L$, so the only possibilities are $0,\ell$, and both occur. Their final two scaled barycentric coordinates are $h_*,(L+1)h_*$ in opposite orders, with heads $a_i$. Both have ordinary minimum $\ell h_*$, proving sharpness. $\square$
