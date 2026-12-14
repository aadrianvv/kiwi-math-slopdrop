# The weak Hilbert basis inequality in dimension three

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

Let $A$ be an arbitrary integer matrix of full column rank three, with rows $a_i$, and let $C=\{v\in\mathbb R^3:Av\ge0\}$. A Hilbert basis element is a nonzero $h\in C\cap\mathbb Z^3$ that is not the sum of two nonzero members of $C\cap\mathbb Z^3$.

**Theorem.** For every such $h$ and every real row $w$,
$$
|wh|\ \le\ \max_{i,j}
\left|\det\begin{pmatrix}a_i\\a_j\\w\end{pmatrix}\right|.
\tag{1}
$$
In particular this proves the ambient dimension-three case of the weak Hilbert basis conjecture of Henk, Kuhlmann and Weismantel [1, §2]. Their statement takes $w=-a^\top$ in the dual cone with integral coordinates, and their $\Delta(a)$ also permits minors not involving $w$. The theorem uses only minors involving $w$. Equivalently, $h$ belongs to the convex hull of all $\pm(a_i\times a_j)$, by the separating hyperplane theorem. The cross products need not lie on cone rays. The stronger conjecture involving normalized generators **in the cone** is false [2, Appendix A], even for a three-dimensional kernel. No conclusion in dimensions above three is claimed.

## 1. Two lattice coordinates

It suffices to treat $wh\ne0$. Divide the row by $wh$, so $wh=1$. The element $h$ is primitive, since otherwise it is a nontrivial positive integer multiple of another lattice point of $C$. Complete $h$ to the last column of a unimodular matrix (by the Euclidean algorithm). Change coordinates by this matrix on the right of $A$ and $w$. This preserves integer decompositions and absolute determinants, and hence we can assume
$$
h=e_3,\qquad a_i=(p_i,s_i),\quad p_i\in\mathbb Z^2,\quad s_i\in\mathbb Z_{\ge0},
\qquad w=(x,1).
$$
Here $p_i,x$ are rows. Put $b_i=p_i-s_i x$. Suppose for a contradiction that (1) fails. Row subtraction gives
$$
|\det(b_i,b_j)|<1\qquad\text{for all }i,j.
\tag{2}
$$

For any nonzero integer column $y\in\mathbb Z^2$ and any $k\in\mathbb Z$, setting $v=(y,-k)$ (in column notation) gives
$$
a_i v=b_i y+s_i(xy-k)\in\mathbb Z.
\tag{3}
$$
If every value in (3) belongs to $[0,s_i]$, then $v$ and $h-v$ are two nonzero integer points of $C$, a contradiction. Call this a split.

The rows $b_i$ span the plane, since the rank of the rows $(b_i,s_i)$ is three. Thus $H(y)=\max_i|b_i y|$ is a norm. For every $0\ne y\in\mathbb Z^2$,
$$
H(y)\ge1.
\tag{4}
$$
Otherwise choose $k=\lfloor xy\rfloor$; the integers in (3) would be strictly between $-1$ and $s_i+1$, giving a split. If some $s_i=0$ and $p_i\ne0$, rotating the integer row $p_i=b_i$ by a quarter turn gives a nonzero integer column $y$ with $H(y)<1$ by (2). We may delete zero rows and now have $s_i\ge1$ throughout. This also handles Hilbert elements on proper faces without changing the ambient lattice.

## 2. A reduced pair

Choose a shortest nonzero integer column $y$ for $H$ and set $m=H(y)$. The minimum exists since bounded norm balls are compact; $y$ is primitive by minimality. By Bézout's identity, choose an integer column $z$ with $|\det[y\ z]|=1$. For a row $b_*$ with $|b_*y|=m$, replace $z$ by $z+ky$ for an integer $k$ so that $|b_*z|\le m/2$. By (2), for all $i$,
$$
|(b_*y)(b_i z)-(b_*z)(b_i y)|<1,\qquad
|b_i z|<1/m+m/2.
$$
It follows that
$$
1\le m\le H(z)<1/m+m/2,\qquad m<\sqrt2,\qquad H(z)<3/2.
\tag{5}
$$
The last inequality uses that $1/m+m/2$ decreases on $[1,\sqrt2]$. Independently reverse signs of $y,z$ as necessary to arrange
$$
\alpha=\{xy\}\in[0,1/2],\qquad\beta=\{xz\}\in[0,1/2].
$$
Define $U_i=-b_i y$, $V_i=-b_i z$. We have
$$
|U_i|,|V_i|<3/2,\qquad |U_i V_j-V_i U_j|<1.
\tag{6}
$$
Also $U_i-s_i\alpha$ and $V_i-s_i\beta$ are integers at most one. Since $s_i\ge1$, the integers $-U_i+s_i\alpha$ are strictly below $s_i+1$ by (6). The same holds for $-V_i+s_i\beta$. The impossibility of a split using $y$ or $z$ with the respective floors therefore forces both sets
$$
I=\{i: U_i=1+s_i\alpha\},\qquad J=\{j: V_j=1+s_j\beta\}
$$
to be nonempty. In particular
$$
\alpha+\beta\le m+H(z)-2
<\tfrac32m+1/m-2\le2\sqrt2-2<5/6,
\tag{7}
$$
using monotonicity of $\tfrac32m+1/m$ for $m\ge1$.

## 3. A common offending row gives a difference split

Suppose first $i\in I\cap J$. Interchange the two coordinates if necessary so that $\alpha\ge\beta$ and put $\delta=\alpha-\beta$. We use (3) with $y-z$ and the difference of the two floors. It is enough to prove
$$
-s_k(1-\delta)\le U_k-V_k\le s_k\delta\qquad\text{for every }k.
\tag{8}
$$

If the right inequality fails, then $D=U_k-V_k\ge1+s_k\delta$ by integrality. Hence $V_k<1/2$, and the integer $V_k-s_k\beta$ is nonpositive. But
$$
U_i V_k-V_i U_k=-(1+s_i\beta)D+s_i\delta V_k
\le -(1+s_i\beta)(1+s_k\delta)+s_i\delta s_k\beta\le-1,
$$
contradicting (6). If the left inequality fails, then $V_k-U_k\ge1+s_k(1-\delta)\ge3/2$, so $V_k>0$. Now
$$
U_i V_k-V_i U_k=(1+s_i\beta)(V_k-U_k)+s_i\delta V_k>1,
$$
another contradiction. Thus (8) gives the forbidden split.

## 4. Separate offending rows give a sum split

We are left with disjoint $I,J$. For any $i\in I$, $j\in J$, (6) implies
$$
V_i U_j>(1+s_i\alpha)(1+s_j\beta)-1\ge s_i s_j\alpha\beta.
$$
Since $i\notin J$ and $j\notin I$, integrality gives $V_i\le s_i\beta$ and $U_j\le s_j\alpha$. They cannot both be positive; their product is positive, so
$$
V_i=-a+s_i\beta<0,\qquad U_j=-b+s_j\alpha<0\qquad (a,b\in\mathbb Z_{\ge1}).
\tag{9}
$$
This applies to every such pair.

We use (3) with $y+z$ and the sum of the floors. We need
$$
-s_k(1-\alpha-\beta)\le U_k+V_k\le s_k(\alpha+\beta)\qquad\text{for every }k.
\tag{10}
$$
The right inequality follows because the integer parts $U_k-s_k\alpha$, $V_k-s_k\beta$ are both nonpositive unless $k\in I\cup J$, in which case a value one is paired with a value at most minus one by (9).

Fix $i\in I,j\in J$. Put $c=1/s_i+1/s_j$. By (9),
$$
\frac{(U_i,V_i)}{s_i}-\frac{(U_j,V_j)}{s_j}
=(P,-Q),\qquad P=1/s_i+b/s_j\ge c,\quad Q=a/s_i+1/s_j\ge c .
$$
Taking determinants against $(U_k,V_k)$ and using (6) gives
$$
|P V_k+Q U_k|<c.
\tag{11}
$$
If the left inequality of (10) fails, then
$$
U_k+V_k\le-1-s_k(1-\alpha-\beta)<-7/6
$$
by integrality and (7). Both entries cannot be nonpositive, by (11). Write them as $-M,t$ in some order, with $t>0$. Then $M-t>7/6$, $M<3/2$ and $t<1/3$. If $V_k=-M$, the determinant against row $i$ has magnitude at least $M-\tfrac32 t$ by (6) and $U_i\ge1$. If $U_k=-M$, use row $j$ and $V_j\ge1$ instead. In either case
$$
M-\tfrac32 t>7/6-\tfrac12 t>1,
$$
contradicting (6). This proves (10), gives the final split, and completes the proof. $\square$

## Scope and sources

1. M. Henk, S. Kuhlmann and R. Weismantel, [*On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases*](https://doi.org/10.1137/21M145416X), SIAM Journal on Discrete Mathematics; [preprint, 2021](https://arxiv.org/abs/2110.02893). See the [notation preceding Lemma 2.3](https://arxiv.org/pdf/2110.02893#page=10) and the [weak conjecture at the end of §2](https://arxiv.org/pdf/2110.02893#page=12). Theorem 1.1 treats the strong form with at most one row beyond the dimension and a restricted class of full minors; those restrictions are not assumed here.
2. S. Kuhlmann and L. Xu, [*Sharp Proximity Bounds for Integer Programs with Few Rows*](https://arxiv.org/pdf/2611.14052#page=17), arXiv:2611.14052 (2026), §1 and Appendix A. Their counterexample to the conformal representation has five variables and two equations, hence a kernel of dimension three. The distinction between variables, equations and kernel dimension is essential: (1) concerns three **ambient coordinates of the cone**, not three equations in an arbitrary number of variables.
