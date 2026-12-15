# Inclusion monotonicity of the mean area of a random polygon at every sample size

**Theorem.** For planar convex bodies $K\subseteq L$ and all $n\ge3$,
$$
 \mathbb E |P_n(L)|-\mathbb E |P_n(K)|\ \ge\ c\,(|L|-|K|),
 \tag{1}
$$
where $P_n(A)$ is the convex hull of $n$ independent uniform points of $A$, $|\cdot|$ is ordinary area, and $c>0$ is an absolute constant.

This is an all-sample-size planar result for the inclusion question in [Beermann and Reitzner, §2](https://arxiv.org/pdf/1706.08342#page=1). The triangle case and the comparison via insertion of a fixed boundary point are due to [Rademacher, Theorem 1 and Lemmas 12–13](https://arxiv.org/pdf/1008.3944#page=8). His quantitative triangle comparison is used below. For general dimensions and large sample sizes see [the separate inclusion result](PROOF.md). Here the other input is a planar cap inequality, followed by a comparison of the even moments of two chord integrals. No higher powers of area are asserted.

## 1. The two insertion gains

Normalize $|K|=1$. Write $P_m=P_m(K)$, $V_m=\mathbb E|P_m|$, and for $m\ge2$ let
$$
 G_m(x)=\mathbb E(|[P_m,x]|-|P_m|),\qquad \overline G_m=V_{m+1}-V_m.
$$
Brackets denote convex hull. A bar denotes averaging the point $x$ uniformly in $K$. First suppose $K$ has smooth boundary of strictly positive curvature.

For $u=(\cos\theta,\sin\theta)$, $0<w<1$, let $t=t(\theta,w)$ give area $w$ to the cap $\{y\in K:u\cdot y\le t\}$, and let $\ell=\ell(\theta,w)$ be its chord length. Integrals in $\theta$ are around the full circle. Define
$$
 q(w)=\frac16\int \ell^2\,d\theta,\qquad
 I_x(w)=\frac18\int \ell^3(t-u\cdot x)_+\,d\theta .
$$
Then
$$
 V_m=1-m\int_0^1 (1-w)^{m-1}q(w)\,dw,\qquad
 G_m(x)=\frac{m(m-1)}3\int_0^1(1-w)^{m-2} I_x(w)\,dw .
 \tag{2}
$$

Indeed, parameterize a pair of points by its line $u\cdot y=t$ and their coordinates $s_1,s_2$ along the line. The absolute Jacobian is $|s_1-s_2|$ by direct differentiation. Integrating over all oriented lines counts both sides, as needed when summing over the empty side of an edge. For the expected edge count of $P_{m+1}$, there are $\binom{m+1}2$ choices, the empty-side probability is $(1-w)^{m-1}$, and the chord integral of $|s_1-s_2|$ is $\ell^3/3$. Use $dt=dw/\ell$ and divide by $m+1$ to get $1-V_m$ by Efron's identity. For $G_m(x)$, the triangles from $x$ over the visible edges tile the gained area. The additional triangle factor is $(t-u\cdot x)_+|s_1-s_2|/2$, and the chord integral of $|s_1-s_2|^2$ is $\ell^4/6$, giving (2). For $m=2$ the triangle comes from the single segment, with only the orientation facing $x$ contributing.

The function $q$ is symmetric about $1/2$, vanishes at the endpoints, and is concave: for fixed $\theta$, the chord length is concave as a function of height, and $d(\ell^2)/dw=2\,d\ell/dt$. Also $\int_0^1 q=1$ by (2) for $V_2=0$ and symmetry. Integration by parts in (2) gives
$$
 \overline G_m=\int_0^1 s(1-s)^m q'(s)\,ds,\qquad
 \overline I(w)=3\int_0^w(w-s)s q'(s)\,ds.
 \tag{3}
$$
For the second equality, inserting its right side into (2) and reversing integration gives the first formula for every $m\ge2$. Equality follows by uniqueness of moments on the compact interval. All functions are integrable, in particular $q'$ by concavity and continuity at the endpoints.

Another useful symmetry is
$$
 J(w):=I_x(w)-\overline I(w)=J(1-w).
 \tag{4}
$$
Indeed $I_x(w)-I_x(1-w)=\frac18\int\ell^3(t-u\cdot x)\,d\theta$ by reversing normals. The coefficient of $x$ vanishes. To check this, differentiate the vector first moment of the cap in $\theta$ at fixed $w$. With $e=u'$ and $M$ the chord midpoint, the area constraint gives $t'=e\cdot M$, so the derivative of the vector moment is
$$
 \int_{\rm chord} y(t'-e\cdot y)\,ds=-e\ell^3/12.
$$
Both differentiation formulas follow by integrating the normal velocity $t'-e\cdot y$ on the moving chord; its endpoint errors have order $O((d\theta)^2)$ by transversality. Periodicity gives $\int e\ell^3\,d\theta=0$, hence also $\int u\ell^3\,d\theta=0$.

## 2. A lower bound at a boundary point

Take $x\in\partial K$ and translate it to zero. For $0<w<1$, put $v=1-w$. We show
$$
 I_x(w)\ \ge\ L(w):=2wv\left(1-\sqrt{v/w}\,\arcsin\sqrt w\right).
 \tag{5}
$$

For fixed $w$ consider the open arc of orientations for which $t>0$. There is just one such arc: the line through zero cuts a cap of area below $w$ precisely on it. As the line turns from the supporting line at zero to its reversal over a half-turn, that area increases strictly from zero to one, by the nested angular sectors in the supporting half-plane; it decreases on the remaining half-turn.

Write the chord endpoints as $A,B$ with $B-A=\ell e$ and $e=u'$. They are encountered in order $0,A,B$ counterclockwise about the boundary of $K$. Let $a$ be the area between the arc from $0$ to $A$ and the segment $[0,A]$, and $c$ the analogous area from $B$ to $0$. Then
$$
 T=\tfrac12\det(A,B)=t\ell/2>0,\qquad w=a+c+T.
$$
At the beginning of the orientation arc $A=0$, $a=0$, $c=w$; at its end $B=0$, $a=w$, $c=0$. For clarity, differentiating the endpoint height equations at fixed $w$ gives $u\cdot A'=\ell/2$, $u\cdot B'=-\ell/2$. Thus both points move counterclockwise, since at $A$ the boundary passes from the cap into its complement, and conversely at $B$. In the open arc, $a'=\det(A,A')/2>0$ and $c'=-\det(B,B')/2<0$, by strict convexity.

Use the coordinates $y=XA+YB$ at the current orientation. The tangents at $A$ and $B$ give supporting inequalities
$$
 X-pY\le1,\qquad Y-q_*X\le1.
$$
Indeed their directions are $(p,1)$ and $(1,q_*)$, respectively, since neither tangent passes through zero. Write $g=1+p$, $h=1+q_*$. Both are positive since each opposite endpoint satisfies the other's inequality strictly. In these coordinates $A'=(p,1)a'/T$, $B'=(1,q_*)c'/T$. The height functional is $t(X+Y)$; consequently
$$
 g\,da=-h\,dc=\frac{\ell^2}{4}\,d\theta=:d\lambda.
 \tag{6}
$$

We need two geometric inequalities:
$$
 \frac1g+\frac1h\le 1+\frac T v,\qquad T^2\ge 4acv.
 \tag{7}
$$
For the first, on the complementary cap write $r=X+Y-1\ge0$. The two supports give $Y\ge r/g$, $X\ge r/h$. If $b=1/g+1/h-1>0$, the allowed $X$-length at $r$ is at most $(1-br)_+$, so $v\le 2T\int_0^{1/b}(1-br)\,dr=T/b$. For $b\le0$ there is nothing to prove.

For the second, the supporting half-plane at zero has form $X+\eta Y\ge0$ for some $\eta>0$. In the region $Y\le0$ of area $a$ we thus have $-\eta Y\le X\le1+pY$. If $p+\eta>0$, integration gives $a\le T/(p+\eta)$. It follows, including when $p+\eta\le0$, that
$$
 g\le 1+T/a-\eta,\qquad h\le1+T/c-1/\eta
$$
with the second inequality obtained by exchanging the two endpoints. Substitute in the first inequality of (7):
$$
 \frac{a}{T+a-\eta a}+\frac{c}{T+c-c/\eta}\le 1+\frac T v .
$$
All denominators are positive. Clearing them and using $v+T+a+c=1$ gives
$$
 T+2ac\ge(1-a)\eta a+(1-c)c/\eta\ge2\sqrt{a(1-a)c(1-c)}.
$$
Squaring gives the second inequality in (7).

Now let $z=a-c$, increasing from $-w$ to $w$. By (6) and (7), $dz\le(1+T/v)d\lambda$, while
$$
 T^2\ge v\big((w-T)^2-z^2\big),\qquad
 T+v\ge \sqrt{v(1-z^2/w)}.
$$
Therefore
$$
 I_x(w)=\int T\,d\lambda
 \ \ge\ \int_{-w}^w \frac{vT}{v+T}\,dz
 \ \ge\ \int_{-w}^w v\left(1-\frac{\sqrt v}{\sqrt{1-z^2/w}}\right)dz ,
$$
which proves (5).

## 3. Even moments

For even $j\ge0$ write
$$
 J_j=\int_0^{1/2}(1-2w)^j J(w)\,dw,\qquad
 D_j=\int_0^{1/2}(1-2w)^j w^2\,dw=\frac1{4(j+1)(j+2)(j+3)}.
$$
We claim
$$
 J_0>1/200,\qquad J_2>-1/4000,\qquad
 J_j\ge \tfrac{11}{360} D_j\quad(j\ge4,\ j\text{ even}).
 \tag{8}
$$

For the first bound use (2), (4) and Rademacher's triangle comparison: the triangle with $x$ fixed has mean area at least $8/(9\pi^2)$ [by Lemma 13](https://arxiv.org/pdf/1008.3944#page=9), while three uniform points give at most $1/12$ by Blaschke. Hence
$$
 J_0=\tfrac34(G_2(x)-\overline G_2)
 \ge\tfrac34(8/(9\pi^2)-1/12)>1/200
$$
(using, for example, $\pi<3.142$).

For $j\ge2$ normalize the weight $w^2(1-2w)^j$ on $(0,1/2)$ to a probability law and denote its variable by $W_j$. Thus $2W_j$ has beta parameters $3,j+1$. By (5),
$$
 \frac{I_x(w)}{w^2}\ge 2(1-w)(1/3+2w/15)\quad(0<w\le1/2).
$$
Indeed $B=1-\sqrt{(1-w)/w}\arcsin\sqrt w$ satisfies $2w(1-w)B'=w-B$, giving its Taylor coefficients $b_1=1/3$ and $(2i+1)b_i=2(i-1)b_{i-1}$ for $i\ge2$ on $|w|<1$. The displayed polynomial is decreasing on this interval of integration. The laws $W_j$ decrease stochastically in $j$ (the third uniform order statistic in $j+3$ draws, halved). Taking its expectations at $j=2,4$ gives
$$
 \mathbb E\,\frac{I_x(W_j)}{W_j^2}\ge
 \begin{cases}
  23/42,&j=2,\\
  209/360,&j\ge4.
 \end{cases}
 \tag{9}
$$

For the average term, every symmetric concave density $q$ vanishing at the endpoints is a probability mixture of the tents
$$
 q_t(w)=\frac{\min(w,t,1-w)}{t(1-t)},\qquad 0<t\le1/2.
$$
Indeed on $(0,1/2)$ its nonnegative decreasing right derivative is the tail of a measure on $(0,1/2]$ (include the limiting slope as mass at $1/2$). Integrating that tail gives the unnormalized tents, whose integrals are $t(1-t)$; use symmetry and $\int q=1$. Formula (3) thus makes $\overline I$ on $(0,1/2)$ a mixture of
$$
 U_t(w)=\frac{w^3-(w-t)_+^2(w+2t)}{2t(1-t)}.
$$
Integration, shifting by $t$ in the second term, yields, for $r=1-2t$,
$$
 \mathbb E\frac{U_t(W_j)}{W_j^2}
 = R_j(r):=\frac{3\,[1-r^{j+3}(j+4-(j+3)r)]}{(j+4)(1-r^2)}.
 \tag{10}
$$

For $j>4$, the supremum of (10) is at most the one for $j=4$. Indeed $W_j$ has the law of $b W_4$ for an independent beta variable $b$ of parameters $8,j-4$, by comparing all moments. For fixed $0<b\le1$, if $t/b\le1/2$ then
$$
 \frac{U_t(bw)}{(bw)^2}
 =\frac{1-t/b}{1-t}\,\frac{U_{t/b}(w)}{w^2}\le\frac{U_{t/b}(w)}{w^2}.
$$
Otherwise the left side is $bw/(2t(1-t))\le 2w=U_{1/2}(w)/w^2$.

Here are exact polynomial checks for the two needed bounds:
$$
 R_2(r)\le121/200,\qquad R_4(r)\le11/20\quad(0\le r<1).
$$
For the proposed bound $B_j$ multiply $B_j-R_j$ by $(j+4)(1+r)$. The resulting polynomial is
$$
 P_j(r)=((j+4)B_j-3)(1+r)-3\sum_{i=2}^{j+2}r^i+3(j+3)r^{j+3}.
$$
Split $[0,1]$ at $4/7$ for $j=2$ and $7/10$ for $j=4$. On each subinterval $[l,h]$ the coefficients of $(1+z)^{j+3}P_j((l+hz)/(1+z))$ are all positive. For reproducibility, the smallest coefficients on the left and right intervals respectively are $75093/1680700$ and $75093/1680700$ for $j=2$, and $329833/10000000$ and $329833/10000000$ for $j=4$. The following small exact replay uses only rational arithmetic.

~~~python
from fractions import Fraction as F
from math import comb
for j,B,s in [(2,F(121,200),F(4,7)), (4,F(11,20),F(7,10))]:
    k = j+3
    a = [(j+4)*B-3]*2 + [-3]*(j+1) + [3*k]
    for l,h in [(0,s),(s,1)]:
        c = [F(0)]*(k+1)
        for i,f in enumerate(a):
            for u in range(i+1):
                for v in range(k-i+1):
                    c[u+v] += f*comb(i,u)*l**(i-u)*h**u*comb(k-i,v)
        assert min(c) > 0
        print(j,min(c))
~~~

Combining these upper bounds with (9) gives the last two inequalities in (8), since $D_2=1/240$ and $209/360-11/20=11/360$.

## 4. Positivity and passage to nested bodies

Let $N=m-2$. By (2) and (4),
$$
 G_m(x)-\overline G_m
 =\frac{m(m-1)}3\,2^{1-N}
    \sum_{\substack{0\le j\le N\\j\ {\rm even}}}\binom Nj J_j .
 \tag{11}
$$
By (8), $J_4\ge(11/360)/840>1/30000$. The sum is thus greater than
$$
 \frac{300-15\binom N2+2\binom N4}{60000}>0 .
$$
The numerator has forward difference $-15N+2\binom N3$ and minimum $12$ at $N=9$. In fact the right side of (11) is at least $c_0/(m+1)$ for an absolute $c_0>0$. For large $N$ use all terms $j\ge4$ in (8), each bounded below by $(11/360)D_N$, and note that their binomial coefficients sum to $2^{N-1}-1-\binom N2$. The single possible negative term has magnitude at most $\binom N2/4000$. Use strict positivity for the remaining finitely many $m$.

Scaling back, insertion at any boundary point has expected gain at least $c_0|K|/(m+1)$ greater than insertion of a uniform point. This persists for every convex body and every boundary point by smooth positive-curvature approximation in Hausdorff distance and convergence of corresponding boundary points (one can use radial intersections from a common interior point). For example, smooth the support function by averaging against a smooth approximate identity of rotations and add a disk of radius tending to zero. Expected areas are continuous because uniform laws converge in total variation and the area of a hull is continuous in its points on bounded sets.

Finally fix $n=m+1$ and use the nested path $K_t=(1-t)K+tL$. Uniformly along this path, for sufficiently small positive $h$, a point $x\in K_{t+h}\setminus K_t$ has insertion advantage in $K_t$ at least $c_0|K_t|/(2n)$. Otherwise take a sequence with $h\downarrow0$ and a limit of $(t,x)$; its point is on $\partial K_t$ and the same continuity contradicts the boundary bound. For successive bodies of areas $s\le r$ put $p=(r-s)/r$. Conditioning the sample from the larger body on the number of points in the difference, a single such point increases the conditional mean by the stated advantage, and two or more can lose at most $s$. Thus the expected area difference is at least
$$
 \tfrac12 c_0 p(1-p)^{n-1}s-\binom n2 p^2s.
$$
Sum over partitions with mesh tending to zero. The quadratic errors vanish, and the first terms tend to $c_0(|L|-|K|)/2$, giving (1).
