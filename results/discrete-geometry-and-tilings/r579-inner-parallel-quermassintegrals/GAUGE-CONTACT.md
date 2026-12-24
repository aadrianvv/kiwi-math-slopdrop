# Contact-face classification for every relative gauge

This gives a purely geometric form of [the lifted classification](PROOF.md). It uses that proof's static flux identity and known mixed area measure results, but does not depend on the Euclidean contact argument or the pointwise support-derivative argument.

## 1. Statement

Keep $K,E,r,\mathcal R_p$ as in [the lifted classification](PROOF.md), so $0\le p\le n-1$, and translate $E$ so $0\in\operatorname{int}E$. This translation changes each parallel member only by a translation. For **any** inscribed homothet $x+sE\subset K$ with $0<s<r$, take its dual contact body
$$
       A(x,s)=\operatorname{conv}\{q\in\partial E^\circ:
                                     q\cdot x+s=h_K(q)\},
 \tag{1}
$$
where $E^\circ=\{q:h_E(q)\le1\}$. The points in braces are precisely the common supporting directions of $K$ and $x+sE$, normalized by $h_E(q)=1$. An empty contact set imposes no restriction. Faces below include the whole nonempty contact body and need not be exposed.

**Theorem.** For an arbitrary full-dimensional gauge $E$,
$$
 \boxed{\quad K\in\mathcal R_p\quad\Longleftrightarrow\quad
   \text{every face of dimension }1,\ldots,p\text{ of every } A(x,s)
                      \text{ lies in }\partial E^\circ.\quad}
 \tag{2}
$$
The test is vacuous for $p=0$ or $r=0$. If $E$ is regular, $E^\circ$ is strictly convex, so the criterion just prohibits all faces of these dimensions. In particular, for the Euclidean ball the normalized contacts are the unit vectors $q$ for which $x+s q\in\partial K$. No test of the maximal radius $s=r$ is required. This includes the general intermediate classes in [Hernández Cifre–Saorín Gómez, Definition 4.2 and following paragraph](https://arxiv.org/pdf/1910.05367#page=8); the comparison to prior class descriptions is in [the lifted classification](PROOF.md).

## 2. Folding the mixed measures

Suppose $r>0$. Form $M,D,\nu_i,\mathcal U$ as in [the classification proof](PROOF.md). In particular $M=\{(x,s):s\ge0,\ x+sE\subset K\}$, $D=E\times\{0\}$, and $\mathcal U=\{(v,a)\in S^n:v\ne0,\ a>h_E(v)\}$. Set $B=M+D$ and
$$
              \eta=S(M[n-p],B[p];\cdot)
                      =\sum_{i=0}^p\binom pi\nu_i .
$$
By positivity, (2) of LIFTED-CLASSES says
$$
                           K\notin\mathcal R_p
                       \quad\Longleftrightarrow\quad\eta(\mathcal U)>0 .
 \tag{3}
$$
Also $\eta\le S(B;\cdot)$ by the expansion of the ordinary surface area measure of $B$, whose coefficients are $\binom ni$.

For a convex body $C$ write $T(C,u)$ for its touching cone, i.e. the minimal face containing $u$ of a normal cone at a support point in direction $u$. This does not depend on the chosen support point: $v$ belongs to that face exactly when $v,u-\epsilon v$ are both normals there for some $\epsilon>0$, equivalently $h_C(u)=\epsilon h_C(v)+h_C(u-\epsilon v)$. Denote the linear span of the touching cone by $J(C,u)$. These sets depend only on the ray of $u$. The elementary face property used here is that $u$ lies in the relative interior of its minimal face; for a convex cone the minimal face consists of the vectors $v$ in the cone with $u-\epsilon v$ in the cone for some $\epsilon>0$.

We need two implications for $\eta$.

* If $\eta(\mathcal U)>0$, there is a regular boundary point of $B$ with normal $u\in\mathcal U$ for which
$$
                              \dim J(M,u)\le p+1 .
 \tag{4}
$$
In fact [van Handel–Wang, *On Minkowski's monotonicity problem*, Definition 1.7 and Theorem 1.8](https://arxiv.org/pdf/2507.20082#page=4) show that $\eta$ is concentrated on the mixed-exposed directions. Taking the subtuple of the $n-p$ copies of $M$ gives a normal cone at the exposed face of $M$ in direction $u$ with orthogonal complement of dimension at least $n-p$. Its touching cone therefore satisfies (4) in ambient dimension $n+1$. The set of these mixed-exposed directions in $\mathcal U$ has positive ordinary surface area measure of $B$ by $\eta\le S(B;\cdot)$, proving the claim.

* Conversely, if $u\in\mathcal U$ satisfies (4) and
$$
                              J(B,u)=\mathbb R u,
 \tag{5}
$$
then $u\in\operatorname{supp}\eta$ and hence $\eta(\mathcal U)>0$.

For the second implication, choose a subspace $W$ of dimension $n-p+1$ containing $u$ with $W\cap J(M,u)=\mathbb R u$. This is possible by (4), taking $n-p$ independent vectors in a linear complement of $J(M,u)$. In a projection to a subspace $V$ containing $u$, the normal cone at a projected support point is the intersection of the original normal cone with $V$, by the support identity. Thus a decomposition of $u$ as a sum of normals of the projection is also a decomposition using normals of the original body. In particular $u$ is a 0-extreme normal of $\pi_W M$ and, by (5), of every projection $\pi_V B$ with $u\in V$. A 0-extreme normal means precisely that no two linearly independent normals at a common point sum to $u$.

By the ordinary surface area support theorem (e.g. [Hug–Mussnig–Ulivelli, Theorem 3.4](https://arxiv.org/pdf/2401.16371v2#page=16)), $u$ is in the support of the ordinary surface area measure of $\pi_W M$ in $W$. Enlarge $W$ to the full space in $p$ orthogonal one-dimensional steps. At each step, from a space $V$ to $V'=V+\mathbb R b$ with $b$ unit perpendicular to $V$, use [van Handel–Wang, Theorem 1.21(a)](https://arxiv.org/pdf/2507.20082#page=9). The added mixed argument is $\pi_{V'} B$. Its touching cone at $u$ has dimension one, and $b$ is perpendicular to it. The other arguments are the projections to $V'$ of the $n-p$ copies of $M$ and all previously added copies of $B$; their projections to $b^\perp$ within $V'$ are precisely the previous arguments in $V$. The theorem transfers the support inclusion from $V$ to $V'$. After $p$ steps it gives the asserted inclusion in $\operatorname{supp}\eta$. Only the one-dimensional touching-cone case of that theorem is used, not a general mixed-support conjecture.

## 3. The contact geometry

At $(x,s)\in M$ with $0<s<r$ the normal cone of $M$ is
$$
                     \operatorname{pos}\{(q,1):q\in A(x,s)\}.
 \tag{6}
$$
Indeed the relevant inequalities defining $M$ are $q\cdot x+s\le h_K(q)$ for $q\in\partial E^\circ$, with the lower height constraint inactive. Their active normals generate the indicated closed cone, closed by compactness and the last coordinate one. If a normal were outside this cone, a separating vector would pair positively with that normal and nonpositively with all active normals. Subtract a small positive multiple of the vertical unit vector to make the latter inequalities strict. By compactness of $\partial E^\circ$ a short displacement along this vector preserves all the inequalities, a contradiction. With no active directions the point is interior.

For nonempty $A=A(x,s)$, all its extreme points belong to $\partial E^\circ$ by compactness of the defining contact set and Carathéodory's theorem. Also $0\notin A$: for $z+rE\subset K$ we have $q\cdot(x-z)\ge r-s>0$ for every contact direction. If $u$ is the unit direction of $(q,1)$ for $q\in A$, and $F$ is the minimal face of $A$ at $q$, (6) gives
$$
           J(M,u)=\mathbb R(q,1)+(\operatorname{lin}(F-F)\times\{0\}).
 \tag{7}
$$
This follows by slicing the normal cone at height one. Here $u\in\mathcal U$ exactly when $h_E(q)<1$.

If $K\notin\mathcal R_p$, choose the regular support point of $B$ supplied by (4). Write it as $(x,s)+(y,0)$ with $(x,s)\in M$ and $y\in E$. Both summands are support points in direction $u$ of the respective lifted bodies. We have $0<s<r$: at either endpoint a vertical supporting direction of $B$ would contradict regularity at a nonvertical normal. By (6), $u$ has the direction of $(q,1)$ for some $q\in A(x,s)$ with $h_E(q)<1$. This $q$ is not an extreme point of $A$. By (4) and (7) its minimal face has dimension between one and $p$ and intersects the interior of $E^\circ$. This violates the right-hand condition of (2).

## 4. From an offending contact face to positive mixed mass

Conversely suppose a face $F_0$ of $A=A(x,s)$ of dimension between one and $p$ meets $\operatorname{int}E^\circ$. It is compact: a face of a compact convex set is the intersection of that set with the face's affine hull, by extending segments past a relative interior point. Put
$$
               c=\min_{w\in F_0}h_E(w)\in(0,1)
$$
using $0\notin A$ and $0\in\operatorname{int}E$. Choose an extreme point $q$ of the nonempty compact convex set $F_0\cap cE^\circ$ of minimizers. The minimal face $F$ of $A$ at $q$ is contained in $F_0$ and has positive dimension since $h_E(q)<1$. The unit direction $u$ of $(q,1)$ satisfies (4) and lies in $\mathcal U$.

We verify (5). For Minkowski sums,
$$
            J(M+D,u)=J(M,u)\cap J(D,u).
$$
Indeed the normal cone at a sum of support points is the intersection of the two normal cones. A vector $b$ belongs to the span of the minimal face at $u$ exactly when $u\pm\delta b$ belong to the normal cone for some $\delta>0$, so take the smaller of the two permissible $\delta$'s. For $D=E\times\{0\}$ the second space is $J(E,q)\times\mathbb R$. By (7), condition (5) is therefore equivalent to
$$
                     \operatorname{lin}(F-F)\cap J(E,q)=\{0\}.
$$
If there were a nonzero $b$ in this intersection, $q\pm\delta b$ would both lie in $F$ for small $\delta>0$, since $q\in\operatorname{relint}F$. They would also be normals at a common support point of $E$ for $q$, by the span characterization just used. Thus $h_E$ is affine along this short segment, and both endpoints must still minimize $h_E$ on $F_0$. This contradicts the choice of $q$ as an extreme point of the minimizers. The second implication of §2 now proves $K\notin\mathcal R_p$, completing (2). $\square$
