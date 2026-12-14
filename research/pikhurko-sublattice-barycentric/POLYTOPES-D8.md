# The sharp interior-sublattice asymmetry bound for general polytopes in high dimension

Research draft. This is the general-polytope companion to [Pikhurko's barycentric constant for every dimension and sublattice](PROOF.md); the only assertion used from that manuscript is stated explicitly below.

Let $\ell\ge1$ be an integer, and write
$$
T_0=\ell,\qquad t_i=T_{i-1}+1,\qquad T_i=T_{i-1}t_i.
$$
For a full-dimensional polytope $P\subset\mathbb R^d$ with vertices in $\mathbb Z^d$, put $I_\ell(P)=\operatorname{int}P\cap\ell\mathbb Z^d$. Write $\mathrm{ca}(x,P)$ for the maximum, over all lines through $x$, of the ratio of the longer to the shorter of the two chord lengths from $x$.

**Theorem.** Suppose $d\ge8$. Then
$$
\boxed{\displaystyle
\sup_{P:\ I_\ell(P)\ne\varnothing}\ 
\min_{x\in I_\ell(P)}\mathrm{ca}(x,P)
=\frac{t_d^2-1}{\ell}-1.}
$$
This holds **uniformly in the sublattice parameter $\ell$**. The dimension cutoff is not claimed to be optimal. No restriction is imposed on the number, configuration or affine dimension of the interior sublattice points.

The question is the second suggestion following equation (6) in [O. Pikhurko, *Lattice points in lattice polytopes*, Mathematika 48 (2001), pp. 15–16](https://opikhurko.warwick.ac.uk/E/Pikhurko01m.pdf#page=2), asking whether the same examples give sharpness for the general-polytope bound (1) as well as for the simplex constant (4). The argument below does not settle the remaining general-polytope cases in dimensions $2$ through $7$. Dimension one is immediate; the companion handles simplices in every dimension.

Write
$$
N=d+1,\quad n=d-1,\quad T=T_{d-2},\quad L=T(T+1),\quad B=L(L+2)=t_d^2-1,\quad r=1/L.
$$
The simplex theorem used from the companion is that every lattice $d$-simplex with an interior $\ell\mathbb Z^d$-point has one whose barycentric coordinates are all at least $\ell/B$. Pikhurko's simplex $\operatorname{conv}(t_1e_1,\ldots,t_d e_d,-e_d)$ gives equality. Indeed, the first $d-1$ coordinates of an interior sublattice point have to be $\ell$; then the last coordinate can be only $0$ or $\ell$. The last two barycentric weights are $\ell/B$ and $(L+1)\ell/B$ in opposite orders.

For $x\in P$ we say that $x$ sees $w\in P$ with weight $a<1$ if $x-aw\in(1-a)P$. Seeing every $w\in P$ with weight $\ell/B$ is precisely $\mathrm{ca}(x,P)\le B/\ell-1$, by reflecting and scaling $P$ about $x$. We prove this uniformly for one $x$. We do **not** assume there is a simplex on vertices of $P$ containing a sublattice point in its full-dimensional interior.

## 1. An extremal layer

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
 P_*\ge r(r-h),\qquad B P_*>0.99,\qquad B b_d>1 .
\tag{5}
$$
Here and below crude numerical bounds use $T\ge100N$ (use $T_6\ge1806$ and successive doubling) and (2).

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

We shall also need a volume inequality. For every $v\in P$ of positive height let $V(v)=|\det(v_1-v,\ldots,v_d-v)|$, the normalized simplex volume. Then
$$
                    V(v)\prod_{i=1}^d b_i\le1 .
\tag{8}
$$
Indeed, if not, the lattice of vectors $u$ with $\sum_i u_i(v_i-v)\in\mathbb Z^d$ has determinant $1/V(v)$, so there is a nonzero such $u$ with $|u_i|<b_i$ for all $i$. Choose its sign so $\sum u_i\le0$. If strict, $x+\ell\sum_i u_i(v_i-v)$ is in $\operatorname{int}P_h$, since the shifted weights $b_i+u_i$ are positive and that of $v$ is $-\sum u_i>0$. If equality, the two opposite shifts are distinct sublattice points of $P_h$ with midpoint $x$, contradicting the choice of $x$ as a vertex.

Choose a vertex $v$ where $t_*=t(v)=\max_{w\in P}t(w)$. We split according as $t_*\le Bh$ or not.

## 3. The case $t_*\le Bh$

We first quantify how small the slacks in the early prefix inequalities are. Write $J_0=\lfloor d/2\rfloor-1\ge3$, and put
$$
 R_j=1/\ell-\sum_{i\le j}b_i,\qquad P_j=\ell^{-1}\prod_{i\le j} b_i,\qquad
 \Delta_j=R_j-1/T_j,\qquad s_j=R_j-P_j,
$$
with $s_0=0$. We claim
$$
       d s_i+s_{i-1}< b_i\quad(1\le i\le J_0),
       \qquad
       R_{J_0}<0.49/N .
\tag{9}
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
It remains to check $i=1,2$ when $\ell=1$. Then $b_1\le1/2$ and $b_2\le1/3$: otherwise the multiplier $3$ in (3), subtracting one on each of the first two entries, strictly improves $h$. Also $b_3\le1/7$. Otherwise the multiplier $7$ subtracting $(3,2,1)$ works, since $0\le a_i-b_i\le \Delta_2<2/(6N)<1/21$ for $i=1,2$. Hence $0\le\Delta_i\le\Delta_3<2/(42N)$ for $i=1,2$. In particular $s_1=2\Delta_1$ and $s_2\le2\Delta_2$, so $d s_i+s_{i-1}<4/42<b_i$. This proves (9).

We show
$$
                         c_i(w)\le B b_i \qquad(w\in P,\ 1\le i\le d).
\tag{10}
$$
Otherwise let $M=\max_{w,i} c_i(w)/b_i>B$, $\rho=1/(hM)$. Then $\rho t_*\le Bh/(hM)<1$. For every $w\in P$ replace it in (6) by
$$
 \widehat w=\frac{\rho w+(1-\rho t(w))y}{1+\rho(1-t(w))}\in P.
$$
Its height ratio is $\widehat t=1/(1+\rho(1-t(w)))>1/2$, since $Bh\ge B/T_d>1$. Its corresponding shift is precisely
$$
              \widehat\gamma_i(w)=h\rho c_i(w)=c_i(w)/M\le b_i .
$$
Thus the nonnegativity required in (6) holds simultaneously for all $w$, with equality $\widehat\gamma_i(w)=b_i$ somewhere.

At such an equality, (6) on the complement of $i$ gives
$$
 \ell P_*/b_i\le \ell h/\widehat t,\qquad
 b_i\ge\widehat t P_*/h >0.49/N
$$
by (2), (5). In particular $i\le J_0$, since every later $b_i$ is at most $R_{J_0}<0.49/N$.
But for $j\le J_0$, using (6) on the prefix gives
$$
     A_j(w):=\sum_{i\le j}\widehat\gamma_i(w)\ge P_j-R_j=-s_j .
$$
The functions $A_j$ are affine and vanish at $y$. Applying this inequality at $(Ny-w)/(N-1)$ yields $A_j(w)\le d s_j$. With $A_0=0$ this gives $\widehat\gamma_i(w)\le d s_i+s_{i-1}<b_i$ by (9), a contradiction. This proves (10).

Since $t(w)\le Bh$, the expression
$$
 x/\ell-w/B=(h-t(w)/B)y+\sum_i(b_i-c_i(w)/B)v_i
$$
has nonnegative coefficients. This proves the theorem in this case.

## 4. The case $t_*>Bh$: near equality and head control

Let $f$ be the primitive integral affine height of the lattice facet $F$, positive off $F$ in $P$, and set $H=f(v)$. The number $f(x)$ is a positive integer even when $\ell>1$. As $f(x)=\ell h f(y)$ and $H=t_* f(y)$, (8) and (5) imply
$$
       \frac B\ell < H\le V(v)\le\frac{1}{\ell P_*}
                       <\frac{100B}{99\ell}.
\tag{11}
$$
In the middle we used that $V(v)$ is $H$ times the positive integer normalized volume of the base simplex in its facet lattice. In particular $V(v)=H$, and $P_*<1/B$.

We prove
$$
                        b_i\le a_i\qquad (1\le i\le d).
\tag{12}
$$
Write $\Delta=b_d-(r-h)\ge0$. If $\Delta\ge2h$, the decreasing list
$$
            a_1,\ldots,a_{n-1},a_n-2h,r+h
$$
majorizes the $b_i$. Its product divided by $\ell$ is $r^2(1-2(T+1)h)(1+Lh)>r^2$, contradicting $P_*<1/B$. Indeed $2/T+2(T+1)h<1$. Hence $\Delta<2h$. The list $C=(a_1,\ldots,a_{n-1},a_n-\Delta)$ majorizes the first $n$ entries, and
$$
 \frac{\prod_{i\le n} b_i}{\prod_{i\le n} C_i}
 \le\frac{P_*}{r^2(1-Lh)(1-2(T+1)h)}
 <1+4N/L .
\tag{13}
$$

For $i\le n$ proceed in increasing order. If $b_i>a_i$, multiply the list in (3) by $t_i$, subtract $(t_i-1)/t_j$ from each earlier vertex coefficient and $1$ from the current one. The subtractions are integers of sum $(t_i-1)/\ell$. This produces a sublattice point with coefficient $t_i h>h$ of $y$ in the scaled representation, impossible if all vertex coefficients stay positive. Thus $i\ge2$, and a previous coordinate satisfies $a_j+t_i(b_j-a_j)\le0$. Put $A=t_{i-1}$, $D=t_i=A(A-1)+1$. By induction on $i$,
$$
            \sum_{j<i}(a_j-b_j)\ge1/(AD).
$$
Transfer $\alpha=1/(4AD)$ from $C_{i-1}$ to $C_i$. The new list still majorizes the first $n$ entries: only prefix $i-1$ loses mass, and $C_{i-1}-C_i\ge(A-1)^2/(AD)\ge2\alpha$. The relative product gain is at least
$$
 \frac{\alpha(C_{i-1}-C_i-\alpha)}{C_{i-1} C_i}
 \ \ge\ \frac{(A-1)^2-1/4}{4AD}\ \ge\ \frac{1}{16A}
 \ >\ \frac{4N}{L},
$$
where $A\le T$. This contradicts (13). Thus (12) holds through $n$.

The sum of these first $n$ deficits is $\Delta<2h$. If $b_d>a_d$, the same jump with $t_d=L+1$ works, since every previous entry after the jump is at least
$$
                      1/(T+1)-2(L+1)h>0.
$$
This proves (12) entirely. In particular
$$
 E_i:=a_i-b_i\ge0,\qquad
                  \sum_i E_i=h-1/T_d\le h .
\tag{14}
$$

## 5. Controlling all other vertices and rounding

For $i\le n$ use the multiplier $m_i=1+L/t_i$, and for $i=d$ use $m_d=L+1$. Then $m_i/t_i$ is integral: for $i\le n$, $L/t_i=T_{i-1}\prod_{i<j\le n}t_j\equiv-1\pmod{t_i}$. For a fixed $i$ choose integers $z_i=m_i/t_i$ and $z_j=(m_i-1)/t_j$ for $j\le n$, $j\ne i$; also set $z_d=0$ if $i\ne d$. They sum to $(m_i-1)/\ell$, by the formula for $\sum_{j\le n}1/t_j$.

Take any $w\in P$, $t=t(w)$, and put
$$
 \epsilon=1/10,\qquad s=\max(t,\epsilon),\qquad
                    g_j=h c_j(w)/s .
$$
This is the shift vector $\gamma$ for the point $(w+(s-t)y)/(1+s-t)$ of positive height. Every vector $\theta g$ for $0\le\theta\le1$ is also a shift vector of some point of $P$ of positive height: along the segment from $y$ to that point the normalized ratio traverses the whole interval continuously. Also $\sum_j\theta g_j=\theta h(1-t)/s\le10h$.

We claim
$$
                       g_i\ge-\frac{m_i}{m_i-1} E_i
                          \quad (1\le i\le d).
\tag{15}
$$
If not, move along $\theta g$ from zero to just beyond the first crossing of one of these bounds, say at index $i$. Denote the resulting shift vector by $\gamma$. It has $\gamma_i<-m_iE_i/(m_i-1)$ and $\sum_j\max(0,-\gamma_j)\le 3h$, since at the crossing the latter sum is at most $2\sum E_j\le2h$. This remains valid if the first crossing is at zero. Thus $|\gamma_j|\le13h$ for every $j$.

Use (7) for this shift and $q=(m_i-1)/\ell$ with the just specified $z_j$. This time no determinant argument is needed: the coefficients of the $v_j$ in (7) are
$$
                 m_i b_j-z_j-(m_i-1)\gamma_j .
$$
At $i$ this is strictly positive by the crossing. At every other $j\le n$ it is at least $1/(T+1)-14(L+1)h>0$. If $i\ne d$, the last coefficient is at least $m_i(r-h)-13(m_i-1)h>0$. The coefficient of the positive-height point in (7) is positive. We have again constructed a sublattice point in $\operatorname{int}P_h$, a contradiction proving (15).

Set $\kappa=1+1/T$, so $m_i/(m_i-1)\le\kappa$. For the simplex $S=\operatorname{conv}(v,v_1,\ldots,v_d)$ the barycentric coordinates of any $w\in P$ are $t/t_*$ and $c_i^S(w)=c_i(w)-(t/t_*)c_i(v)$. By (15),
$$
 c_i(w)\ge-\kappa(t+\epsilon)E_i/h,\qquad
 c_i(v)\ge-\kappa t_*E_i/h .
$$
The second bound uses $t_*\ge1$. Consequently
$$
 c_i^S(w)\ge-\delta_i,\qquad
             \delta_i:=\kappa(t_*+\epsilon)E_i/h+c_i(v)\ge0.
$$
Indeed, the bound before replacing $t$ by $t_*$ is $-\kappa\epsilon E_i/h$ minus $t/t_*$ times the nonnegative quantity $\kappa t_* E_i/h+c_i(v)$. Now (14) yields
$$
 \sum_i\delta_i
 =\kappa(t_*+\epsilon)\left(1-\frac{1}{hT_d}\right)+1-t_*
 <(\kappa-1)t_*+\kappa\epsilon<1/4,
$$
since $t_*>Bh>T_d h$ and $t_*\le N$. Thus every barycentric coordinate of every $w\in P$ relative to $S$ is less than $5/4$.

We must still verify that $S$ has an interior sublattice point before using the simplex theorem. The coefficients of $x/\ell$ relative to $S$ are $h/t_*$ and $b_i-h c_i(v)/t_*$. By (15) at $v$ and (14), the sum of the negative parts of the shifts $h c_i(v)/t_*$ is at most $\kappa h$. Their total sum $h(1-t_*)/t_*$ is nonpositive. Hence each shift is at most $\kappa h<r-h\le b_i$. This proves $x\in I_\ell(S)$.

By the companion simplex theorem, some $x_*\in I_\ell(S)$ has every **ordinary** barycentric coordinate at least $\ell/B$. As $x_*$ is integral and $V(v)=H$, these coordinates are multiples of $1/H$. From (11),
$$
                       1<\ell H/B<100/99 .
$$
Each coordinate is therefore at least $2/H>(5/4)\ell/B$. Subtracting $\ell w/B$ leaves all barycentric coefficients nonnegative for every $w\in P$, so $x_*$ sees every such $w$ with weight $\ell/B$. This finishes the proof. $\square$
