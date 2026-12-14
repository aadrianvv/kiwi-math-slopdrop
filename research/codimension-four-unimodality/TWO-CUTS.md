# Two generic cuts: SI through initial degree seven and quadratic eventual unimodality

Research draft, pending independent review. This is a standalone argument. In particular it uses no induction on a linear polar at a shifted index.

Let $S=K[X_0,X_1,X_2,X_3]$ in characteristic zero and $A=S/I$ be a standard graded Artinian Gorenstein algebra, allowing linear relations. Write $a_j=\dim A_j$, $e$ for the socle degree and $m=\min\{j:I_j\ne0\}$. Put $g_0=1$, $g_i=a_i-a_{i-1}$ for $1\le i\le\lfloor e/2\rfloor$. The $a$-vector is symmetric; it is an SI-sequence if this $g$-vector is an O-sequence (a Hilbert function, truncated here at the given last degree).

**Theorem.**
1. If $m\le7$, the $a$-vector is an SI-sequence.
2. For arbitrary $m$, the $a$-vector is unimodal if $e\ge m(m+3)/2-3$.

These are partial answers, not a proof of either property in unrestricted codimension four. See [Migliore, Nagel and Zanello, p. 2 and Theorems 3.3, 4.1](https://arxiv.org/pdf/math/0703901#page=2) for the questions and the bounds: SI for $a_4\le33$, and unimodality if $a_s\le 2s^2+1$ at some positive $s$ with $s+1<e/2$. [Seo and Srinivasan, Theorem 1.1](https://arxiv.org/pdf/1011.2732#page=2) obtain unimodality for $m\le4$. The method here retains the hyperplane and common-divisor strategy but uses a second, moving divisibility filtration. The relevant dimension bound is on a divisor **with its multiplicities**, even when the only equation in the initial degree is nonreduced.

## 1. General cuts and numerical conventions

Extend the field to its algebraic closure; this does not change any of the graded dimensions. Let $b$ be the Hilbert function of $A/LA$ for a general linear form $L$ and $f$ that after a second general linear form. In other words we restrict the ideal first to a plane and then to a line in projective three-space. For a fixed first-half index $i\ge1$ put $D=e-i$. Gorenstein duality transposes multiplication by $L$ between degrees $i-1,i$ to that between degrees $D,D+1$. Thus
$$
 q:=b_{D+1}=\dim\ker(L:A_{i-1}\to A_i),\qquad
 g_i=b_i-q.
 \tag{1}
$$
If $i+1$ is still in the first half then
$$
 d:=g_{i+1}-g_i=(b_{i+1}-b_i)+(b_{D+1}-b_D)=:\alpha+\beta.
 \tag{2}
$$
Always $b_{j+1}-b_j\le f_{j+1}$.

Write
$$
 T_r(i)=ri-\frac{r(r-3)}2
       =\binom{i+2}2-\binom{i-r+2}2\quad(0\le r\le i+1).
$$
This is the first difference at degree $i$ of the Hilbert function of a hypersurface of degree $r$ in four variables, for $1\le r\le i$. We use the classical Macaulay growth theorem: if a positive integer $n$ has degree-$i$ binomial expansion $\sum_{\nu=p}^i\binom{n_\nu}\nu$, $n_i>\cdots>n_p\ge p$, its allowed next value is at most $n^{\langle i\rangle}=\sum_{\nu=p}^i\binom{n_\nu+1}{\nu+1}$, with $0^{\langle i\rangle}=0$. These growth conditions and the initial $1$ are sufficient as well, for nonnegative integral vectors.

For $0\le n<\binom{i+2}2$, the permitted increase is the largest $r\in[0,i]$ with $n\ge T_r(i)$: the first $r$ binomial terms have upper index one greater than the lower, and the remaining terms are ones. At $n=\binom{i+2}2$ the permitted increase is $i+2$. Hence $g_i\ge T_d(i)$ suffices for the SI step when $1\le d\le i$. Also
$$
 T_r(i)+T_p(i-r)=T_{r+p}(i).
 \tag{3}
$$

Suppose $i\ge m$ and $I_i$ has no nonconstant common factor. Then $f_i\le m-1$, and from $i$ onwards the positive values of $f$ decrease strictly, then stay zero. Indeed, a general line misses the common zero set of $I_i$, of dimension at most one. Its binary restrictions in each degree $j\ge i$ therefore have no common factor. They contain the multiples of a fixed nonzero degree-$m$ restriction, and if they consisted exactly of these multiples they would have a common factor. This gives $f_i\le m-1$.

For completeness, a nonzero space $V$ of binary degree-$j$ forms has $\dim(xV+yV)\ge\dim V+1$, with equality only for all the multiples in that degree of a single form. For the inequality use the fact that multiplication by $y/x$ preserves no nonzero finite-dimensional subspace in the rational function field. In case of equality the common intersection $xV\cap yV$ identifies, after division by $xy$, with a space $B$ of dimension $\dim V-1$ in degree $j-1$, with $xB+yB\subset V$. If $\dim V>1$ this last inclusion is equality by the inequality just proved, so the assertion follows by induction from the one-dimensional case. Thus if the binary quotient is positive, the dimension of the restricted ideal grows by at least two, as claimed.

## 2. The two-cut estimate

Fix $0\ne F\in I_m$, an index $i\ge m$ with $I_i$ having no common factor, and suppose $t=f_i>0$. We will find a divisor $P$ of $F$ of degree $r$, with $j=r-t\ge1$, such that for $R=S/(P)$,
$$
 T=\operatorname{im}(I_i\to R_i),\qquad
 u=\dim\operatorname{im}(T\to(R/LR)_i)
$$
satisfy
$$
 \boxed{\quad u\le\binom{j+1}2,\qquad
 \dim T-u\le\binom{j+1}3,\qquad
 \dim T\le\binom{j+2}3.\quad}
 \tag{4}
$$

Here are the choice of $P$ and the lifting argument in detail. Work at the generic plane and generic line, or equivalently on sufficiently general flags. By Bertini irreducibility, the plane sections of the distinct irreducible factors of $F$ are integral and distinct. A general line cuts each of these curves transversely in distinct points and misses their pairwise intersections. Use affine coordinates $x,y$ on the plane, the line being $x=c$, where $c$ is an indeterminate over the plane field $K_0$ (which can include the parameters of the plane and affine chart). Choose the point at infinity of these lines off $F$. Then the dehomogenized restriction $p(x,y)$ of $F$ is monic in $y$ after scaling, with $y$-degree $m$, and the irreducible factors of $p(c,y)$ over $K_0(c)$ correspond exactly to the irreducible factors of $F$, by Gauss's lemma. Multiplicities are preserved.

In $E=K_0(c)[y]/(p(c,y))$ let $W$ be the span of the restricted $I_i$. It has dimension $m-t$: on the line in degree $i$, the multiples of $F$ are already in the restricted ideal, and restricting further modulo $F$ has target of dimension $m$ (use $i\ge m$). It contains a unit: the restricted system is basepoint-free, so some member avoids the finitely many points cut out by $F$. Quotient $E$ by the largest ideal contained in $W$, namely the sum of all such ideals. This gives a quotient by a monic divisor of $p(c,y)$, hence the restriction of a fixed divisor $P\mid F$ by the factor correspondence above. Its degree $r$ is positive since $t>0$. The image $W'$ has dimension $j=r-t$, is nonzero because it contains a unit, and contains no nonzero ideal. Equivalently no nonzero subspace in $W'$ is invariant under multiplication by $y$.

We explain the differentiation rule used twice below. In a homogeneous coordinate ring $B$ let $V\subset B_n$ be fixed. For a general linear form $H$ which is a nonzerodivisor, set
$$
 V_a=\{v\in B_{n-a}:H^av\in V\},\qquad U_a=V_a\bmod H.
$$
Use zero spaces outside the degree range as needed. Then
$$
 \dim V=\sum_{a=0}^n\dim U_a,\qquad B_1 U_a\subset U_{a-1}\quad(a\ge1).
 \tag{5}
$$
Indeed the kernel at $V_a$ is $HV_{a+1}$. At a general $H$, a solution $v$ extends rationally and regularly nearby to a varying solution, by solving constant-rank linear equations. Differentiating $H^av\in V$ in the direction $M$ gives $H^{a-1}(aMv+H\dot v)\in V$. Reduce the parenthesis modulo $H$ and use characteristic zero. This works in a linear chart on the space of cuts since the missing scaling direction contributes zero modulo $H$.

Apply (5) first to $T$ in $R$ with $H=L$. Write $U_a$ for these plane spaces, and $W_a$ for their restrictions to the generic line modulo $P$, dehomogenized as above. We have $W_0=W'$ and $(1,y)W_a\subset W_{a-1}$ for $a\ge1$, where parentheses denote the span of both products. Thus $\dim W_a\le\max(j-a,0)$: each nonzero subspace enlarges strictly on adjoining its $y$-multiple. Apply (5) again, on the plane curve $P=0$, to each $U_a$, with the moving line as cut. Its successive line spaces start with $W_a$ and satisfy the same strict enlargement rule. The homogeneous line spaces embed into the affine algebra also in degrees below $r$, because the point at infinity is off $P$. Therefore
$$
 \dim U_a\le\binom{j-a+1}2 \quad(0\le a<j),\qquad U_a=0\quad(a\ge j).
$$
All the cut forms used are nonzerodivisors on the respective hypersurface rings, even with repetitions. The line is general in the full space of lines (the affine chart/direction was general), so the differentiation rule allows changes of direction as well as $c$. Its constant-rank conditions and those for the plane can be imposed for all finitely many divisors of $F$ and all the finitely many spaces in question before selecting $P$. Thus the estimates are valid for the selected divisor. Summing now proves (4).

## 3. A numerical hyperplane bound

For later use, at any degree $k$ we have
$$
 (k+3)b_k\le3a_k.
 \tag{6}
$$
Indeed apply (5) to $V=I_k$, $B=S$ and $H=L$. The codimensions of the spaces $U_{k-l}$ in the ternary degree-$l$ forms, read for $l=0,\ldots,k$, give a truncated Hilbert function $z_l$ since the spaces comprise a truncated ideal. We have $\sum z_l=a_k$ and $z_k=b_k$. In three variables $z_l/\binom{l+2}2$ is nonincreasing: pass to initial monomials, then delete a uniformly random letter from a uniformly random monomial of degree $l+1$. The result is uniform in degree $l$ (sum the three possible multiplicity weights) and a divisor of a standard monomial is standard. Summation gives (6).

Two small sharpenings also follow from the same $z_l$ and Macaulay growth:
$$
 \begin{array}{c|c|c}
 k&b_k& a_k\ \text{at least}\\\hline
 k\ge10&\ge13&85\\
 k\ge11&\ge19&134 .
 \end{array}
 \tag{7}
$$
In the first case the final eleven entries must be at least $(1,3,5,6,7,8,9,10,11,12,13)$; in the second the final twelve at least $(1,3,5,7,9,11,13,15,16,17,18,19)$. More explicitly, at $k=10,11$ respectively these follow by applying Macaulay's rule backwards, taking each time the smallest predecessor that permits the indicated next value. At larger $k$ the predecessor of a fixed value cannot get smaller: for a fixed ternary count the permitted increase in §1 is nonincreasing as the degree grows, including the transition from a full degree. The entry $1$ at degree zero likewise can only require at least one at any later degree. This proves (7).

## 4. Common factors and the estimate for a step

We prove the unimodality claims by induction on $m$ (jointly for $m\le7$ and for the stated socle range), then SI for $m\le7$ by the same induction. For either argument consider an index $i\ge1$, with $i+1\le\lfloor e/2\rfloor$ when testing Macaulay growth. If $i<m$ the degree-$i$ difference has the full ternary value and the assertions are immediate.

If $I_i$ has a nonconstant common factor, choose an irreducible one $P$ of degree $r$; necessarily $P\mid F$ since $F S_{i-m}\subset I_i$. Through degree $i$ the quotient $S/(I,P)$ agrees with $S/(P)$, hence contributes $T_r(i)$ to $g_i$, and at most $T_r(i+1)$ to $g_{i+1}$. For the agreement in smaller degrees just multiply by a monomial coprime to $P$. The residual term in the multiplication exact sequence is the shift by $r$ of $S/(I:P)$. It is zero when $P\in I$; otherwise it is Gorenstein of socle degree $e-r$, by precomposing the socle pairing with multiplication by $P$, and its ideal contains $F/P$ of positive degree $m-r$. Thus induction applies at $i-r$ (and $i+1-r$ as needed), since the socle threshold is preserved:
$$
 m(m+3)/2-r\ \ge\ (m-r)(m-r+3)/2 .
$$
If the residual is nonzero then $i\ge m>r$. In particular $g_i\ge T_r(i)$ in the unimodality argument. For the SI argument the residual's Macaulay step adds to the hypersurface step by (3). To spell this out, if the residual difference is not full and its allowed increase is $p$, then its current value is at least $T_p(i-r)$ in that degree, and the total increase is at most $r+p$. A full residual makes $g_i$ full, and adds at most $i-r+2$ to the increase. If the residual is zero use just the hypersurface step. This settles the common-factor case.

We may therefore assume $I_i$ has no common factor. In either a dip $g_i<0$ or a positive increase $d$ in (2), we have $f_i\ge2$. Indeed if $f_i\le1$, all $f_{k}$ for $k>i$ vanish, so $b$ never increases after $i$. This excludes a dip by (1) and a positive increase by (2).

Choose $P,r,j,T,u$ as in (4). We use the following bounds:
$$
 \begin{aligned}
 g_i&\ge T_r(i)-\dim T\ge T_r(i)-\binom{j+2}3,\\
 T_r(i)-\binom{j+1}2&\le b_i\le T_m(i)-u,\\
 q&\le T_{m-r}(i-r)+\binom{j+1}3 .
 \end{aligned}
 \tag{8}
$$
For the first bound use the same multiplication exact sequence with this $P$, which need not be irreducible. If $P\notin I$ then $r<m$, and induction on the initial degree gives a nonnegative residual increment as above. The quotient by $P$ contributes at least $T_r(i)-\dim T$. For the second line, reduction on the plane modulo $P$ gives a quotient of dimension $T_r(i)-u$, while modulo $F$ the projected ideal has dimension at least $u$. Subtract the first line's bound using $\dim T$ from $b_i\le T_m(i)-u$, and use (1), (3), (4) to obtain the last line.

## 5. Unimodality

In a dip $j=r-f_i\le r-2$, so (8) gives
$$
 T_r(i)<\binom r3,\qquad r\le i<(r^2-7)/6.
 \tag{9}
$$
In particular $r\ge8$, hence no dip is possible for $m\le7$.

Now $q>b_i\ge T_r(i)-\binom{r-1}2=r(i-r+3)-1$. Apply (6) at $k=D+1$; $a_{D+1}=a_{i-1}$, and the single equation $F$ gives $a_{i-1}\le m\binom{i+1}2$ by summing at most $m$ consecutive ternary dimensions. Thus
$$
 e+4\le i+\frac{3m}{2r}\frac{i(i+1)}{i-r+3}\le \frac{m(m+3)}2.
 \tag{10}
$$
For the second inequality, divide by $m$ and increase the first term $i/m$ to $i/r$. It suffices to bound the result by $(r+3)/2$. After multiplying by $r$, the function $i+\frac32 i(i+1)/(i-r+3)$ is convex on $[r,(r^2-7)/6]$, since the rational term has positive remainder $(r-3)(r-2)$ after division. At $i=r$ it equals $r(r+3)/2$, and at the right endpoint the bound minus the function is
$$
 \frac{(r-7)(r+1)(r^2-19)}{12(r^2-6r+11)}\ge0 .
$$
This proves (10), impossible for $e\ge m(m+3)/2-3$.

## 6. SI through seven

Suppose $m\le7$. We have just proved nonnegativity of all first-half differences. It remains to test Macaulay growth, including $g_1\le3$ which is immediate. Consider a positive $d$ from (2) with no common factor at $i$. Put $t=f_i=r-j\ge2$. Since $D\ge i+2$, strict decrease of positive binary values gives
$$
 \alpha\le t-1,\qquad \beta\le\max(0,t-3).
 \tag{11}
$$

If $\beta>0$, then $t\ge4$ and $q=b_{D+1}\ge D+2$: a value $b_D\le D$ cannot grow by Macaulay's rule. If $r\ge6$, we have $m-r\le1$ and $j\le3$, so (8) gives $q\le i-r+1+4<D+2$, impossible. Hence $r=5,j=1,t=4$, and (11) gives $d\le4$. By (8), $g_i\ge T_5(i)-1\ge T_d(i)$.

If $\beta\le0$, then $d\le r-j-1$. For $1\le j\le4$ we have
$$
 T_r(i)-T_d(i)
 =(r-d)(i-r)+\frac{(r-d)(r-d+3)}2
 \ \ge\ \frac{(j+1)(j+4)}2\ \ge\ \binom{j+2}3.
$$
Again (8) suffices. The only remaining case has $j=5,r=m=7,t=2,d=1$. Failure would require $g_i\le i$; by (8) this implies $7i-49\le i$, so $i=7$ or $8$. Also
$$
 q=b_i-g_i\ge 7i-14-15-i=6i-29.
$$
At $i=7$ this is at least $13$ in degree $D+1\ge10$ while $a_{D+1}=a_6\le84$. At $i=8$ it is at least $19$ in degree $D+1\ge11$ while $a_{D+1}=a_7\le120$. Both contradict (7), finishing the proof.

The SI argument uses $m\le7$ essentially in the last two case splits. Neither the quadratic unimodality criterion nor the two-cut estimate alone asserts SI for larger initial degree.
