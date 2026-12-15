# The strong difference-body inclusion fails in every dimension above two

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r494.md). This is not peer review or formal verification.



## 1. Statement and context

Write $DK=K-K$ for the difference body of a convex body in dimension $n$. [Jonasson, *Ann. Probab.* **29** (2001), Theorem 1.2 and Remark, pp. 625–626](https://projecteuclid.org/journals/annals-of-probability/volume-29/issue-2/Optimization-of-Shape-In-Continuum-Percolation/10.1214/aop/1008956687.pdf#page=3) proves in the plane that there is a triangle $T$ of the same area as $K$ with $DK\subseteq DT$, and asks about the higher-dimensional version of his strong difference-body inequality. See also [Schneider, *Simplices*, p. 6](https://home.mathematik.uni-freiburg.de/rschnei/Simplices.pdf#page=6). The other half, finding a centrally symmetric $C$ of the same volume as $K$ with $DC\subseteq DK$, works in all dimensions: scale $DK/2$ down using Brunn–Minkowski.

**Prior asymptotic obstruction.** Failure in sufficiently large dimensions already follows from the [largest-volume-ratio theorem of Galicer–Merzbacher–Pinasco, Theorem 1.1](https://arxiv.org/pdf/1901.00771#page=3). Apply it to $DS$ for a fixed $n$-simplex $S$. For some $K$, every affine copy $A$ of $DS$ containing $K$ satisfies $(|A|/|K|)^{1/n}\ge c\sqrt n$ with an absolute $c>0$. But $DK\subseteq DT$ would give $K\subseteq x+DT$ for $x\in K$, with $|DT|=\binom{2n}{n}|T|$ by Rogers–Shephard. Thus $|T|=|K|$ is impossible for such $K$ and large $n$. This is a consequence of their theorem, not a claim that they discussed the inclusion question.

Here we address **every fixed dimension starting at three**, even locally at a simplex. We obtain explicit counterexamples with just one extra vertex and one extra facet, and compute the sharp first-order excess for this deformation. The result concerns geometric inclusion, **not** a counterexample to a possible simplex extremum for a continuum-percolation threshold. Compare [Roy–Tanemura (2002)](https://doi.org/10.1239/aap/1019160949) on critical intensities, including the three-dimensional regular-polytope comparison.

Use $N=n+1$ coordinates with unit vectors $e_i$, and ordinary $n$-volume on the hyperplane of coordinate sum one. Set
$$
 S=\operatorname{conv}\{e_1,\ldots,e_N\},\qquad
 b=(e_2+e_3)/2,\qquad q=b+d(b-e_1),\qquad K_d=\operatorname{conv}(S,q).
$$

**Theorem.** For every $n\ge3$, define
$$
 R_n(d)=\min\{|T|/|K_d|: T\text{ an }n\text{-simplex},\ DK_d\subseteq DT\}.
$$
Then
$$
 R_n(d)=
 \begin{cases}
  1+d/2+O(d^2),&n=3,\\
  1+d+O_n(d^2),&n\ge4
 \end{cases}
 \qquad(d\downarrow0).
 \tag{1}
$$
In particular, with $\epsilon=1/(100nN)$, one has $R_n(d)>1$ throughout
$$
 0<d\le (\epsilon/4)^n/(2n).
 \tag{2}
$$

Only the facet opposite $e_1$ is visible from $q$ (some other facet planes pass through $q$), so $|K_d|=(1+d)|S|$ by the two pyramid heights. Also $K_d$ is obtained by taking $n-2$ successive pyramids over the quadrilateral with diagonals $[e_1,q]$, $[e_2,e_3]$. Thus it has $n+2$ vertices and $n+2$ facets. Together with the planar theorem and the trivial interval case, (2) gives the exact dimensional cutoff.

## 2. Normalization with an explicit neighborhood

In $H=\{z:\sum_i z_i=0\}$,
$$
 P=DS=\operatorname{conv}\{e_i-e_j:i\ne j\}
   =\{z\in H:\|z\|_1\le2\}
   =\left\{z\in H:\sum_{i\in I} z_i\le1\ \text{for every }I\subseteq[N]\right\}.
 \tag{3}
$$
Indeed the positive and negative parts have the same total mass, and differences of probability vectors are precisely those for which this mass is at most one. An affine map from $T$ to $S$ has linear part $L$ on $H$, so
$$
 R_n(d)=[(1+d)M]^{-1},\qquad
 M=\max_{L:\ L DK_d\subseteq P}|\det_H L|.
 \tag{4}
$$
Conversely every invertible such $L$ gives an admissible $T$ by inverse affine image. The feasible maps are compact since $P\subseteq DK_d$ and $P$ is the unit ball of a norm on $H$. Also $DK_d\subseteq (1+d)P$ by checking the vertex differences, so
$$
 (1+d)^{-n}\le M\le1.
$$

Take an optimizer $L$ and assume (2). Hence $1-M\le nd<(\epsilon/4)^n$. For each root $r=e_i-e_j$, the linear form $z_i-z_j$ has maximum 2 on $P$, uniquely at $r$, and value at most 1 on all other roots. Its cap above $2-\epsilon$ contains, up to a null set, $(1-\epsilon/4)r+(\epsilon/4)P$. Consequently some root $s$ has $Ls$ in that cap, for $LP$ misses less volume than the cap. Each such $Ls$ is within $4\epsilon$ of $r$ in $\ell^1$: write it as a convex combination of roots and use the gap of 1. The neighborhoods are disjoint since distinct roots are at least 2 apart. We get a bijection $s\mapsto r(s)$.

The linear map $U$ sending the basis $e_i-e_N$ ($i<N$) to its matched roots sends **every** root to its matched root. Indeed $Us$ is integral and at distance at most $12\epsilon<1$ from $r(s)$ by expressing $s$ as a difference of at most two basis terms and comparing with $L$. Thus $UP=P$, so $U$ is an $\ell^1$-isometry on $H$ with absolute determinant one. Replacing $L$ by $U^{-1}L$, we have
$$
 \|(L-I)s\|_1\le4\epsilon\quad\text{for every root }s.
$$

Extend $A=L-I$ by zero on the all-ones vector. Its columns sum to zero. Put
$$
 B_{ij}=A_{ij}-A_{ii},\qquad D=-\operatorname{tr} A.
$$
Then $B|_H=A|_H$, $B_{ii}=0$, and every column of $B$ sums to $D$. The singleton test in (3) on $L(e_i-e_j)$ gives $B_{ij}\ge0$. Since $B_{ij}\le4\epsilon$ also, we have
$$
 0\le D\le 4N\epsilon=1/(25n).
$$
All eigenvalues of $B|_H$ have modulus at most $D$ by the column norm, and their sum is $-D$. The power series for $\log(1+z)$, whose remainder after the linear term has modulus at most $|z|^2$ for $|z|\le1/2$, gives
$$
 |-\log M-D|\le nD^2,\qquad
 \frac{24}{25}D\le-\log M\le n\log(1+d).
 \tag{5}
$$
In particular $D=O_n(d)$.

## 3. Lower bound by column constraints

For this step only, average $B$ under simultaneous row and column permutations swapping 2 and 3 and permuting $J=\{4,\ldots,N\}$. These preserve the two bodies, feasibility of $(I+B)|_H$ by convexity, and the common column sum $D$. **No determinant claim about the averaged map is needed.** Write $m=|J|=n-2$. For the averaged matrix use columns
$$
\begin{array}{c|cccc}
 &1&2&3& l\in J\\ \hline
 1&0&u&u&r\\
 2&x&0&v&s\\
 3&x&v&0&s\\
 j\in J&y&w&w&t\,{\bf1}_{j\ne l}
\end{array}
$$
with $t=0$ if $m=1$. All variables are nonnegative and
$$
 D=2x+my=u+v+mw=r+2s+(m-1)t.
$$
Three subset tests in (3), with $L$ now denoting the averaged map, give:
* On $L(e_1-q)$, row 1 gives $(1+d)(1-u)\le1$, so $u\ge d/(1+d)$.
* On $L(q-e_l)$, rows 2 and 3 give $2s\ge d+(1+d)v-2dx\ge d+v-dD$.
* On $L(e_2-e_l)$, rows $\{1,2\}\cup(J\setminus\{l\})$ give $s\ge u-r+(m-1)(w-t)$. Equivalently $D\ge u+s+(m-1)w$, or $v+w\ge s$.

If $m=1$, then $D\ge u+s\ge d/(1+d)+(d-dD)/2$. If $m\ge2$, then
$$
 D\ge u+v+2w\ge u+2s-v\ge d/(1+d)+d-dD.
$$
In the range (2) both bounds give $D\ge 7d/5$ (use $d\le1/100$, $D\le1/25$). By (5), $-\log M>\log(1+d)$, proving the strict assertion. Using $D=O_n(d)$ instead gives the lower bounds in (1) by (4)–(5).

## 4. Matching maps to first order

Write $C_i$ for the columns of a matrix $C$ with diagonal zero and common column sum $D_0$. For $n\ge4$ take
$$
 C_1=C_l=e_2+e_3\quad(l\in J),\qquad
 C_2=e_1+e_3,\qquad C_3=e_1+e_2,\qquad D_0=2.
$$
For $n=3$ use
$$
 C_1=\tfrac34(e_2+e_3),\qquad
 C_2=C_3=e_1+\tfrac12 e_4,\qquad
 C_4=\tfrac12(e_1+e_2+e_3),\qquad D_0=\tfrac32.
$$
In both cases $(I+dC)|_H$ sends $DK_d$ into $(1+O_n(d^2))P$. Here is a verification. Only vertex differences need checking. For a root $e_i-e_j$, the active tests at $d=0$ are subsets containing $i$ but not $j$, so their largest derivative is
$$
 -(C_j)_i+\sum_{k\ne i,j}((C_i)_k-(C_j)_k)_+.
$$
Opposite differences give the same maximum by taking complementary subsets. For the first matrix, columns of types $1,l$ coincide; among indices $1,2,3$ the derivative vector is the negative root; and for $e_i-e_l$ with $i=2,3$ it is $e_1-e_i$. Thus the maxima are nonpositive. For the second matrix the displayed maxima for $(i,j)=(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)$ are respectively $-1/4,-1/4,0,0,0,0$.

For $q-e_j$ with $j=2,3$ all tests are slack at zero. For $j=1$ or $j\in J$, the active subsets contain 2 and 3 but not $j$. The derivative vector is
$$
 b-e_1+(C_2+C_3)/2-C_j.
$$
It vanishes for the first matrix. For the second it is $(0,-1/4,-1/4,1/2)$ at $j=1$ and $(-1/2,0,0,1/2)$ at $j=4$, giving nonpositive sums on all active subsets. This proves the inclusion, since there are finitely many tests and each is a polynomial of degree at most two.

A scalar shrink by $1-O_n(d^2)$ therefore gives an admissible map. Its determinant is $1-D_0d+O_n(d^2)$, because the full trace of $C$ is zero and the induced multiplier on the quotient by $H$ is $D_0$. This proves the matching upper bounds in (1).
