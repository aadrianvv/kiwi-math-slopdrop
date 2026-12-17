# Compression of parallel scalar blocks in Kalai's $3^d$ problem

Count all nonempty faces, including the polytope itself, by $s(P)$. This reduction is **not** the full conjecture. It handles arbitrary linear relations among scalar heights of independent Hanner blocks, reducing the normalized face count to smaller ordinary box sections. In particular, a least-dimensional counterexample cannot have repeated projective directions in the linear Gale matrix of its antipodal vertex pairs, in either polarity.

## 1. Statement

Let $K_i$, $1\le i\le k$, be centrally symmetric polytopes about the origin, $c_i$ nonzero linear forms on their spans, and $A$ a real matrix with $k$ columns. Write
\[
 X=\{(x_i)\in\prod K_i:A(c_1(x_1),\ldots,c_k(x_k))^\top=0\}.
\]
Assume each pair $(K_i,c_i)$ admits a triangle decomposition: a partition of its nonempty faces into triples $(F_1,F_2,F_3)$ such that $\min_{F_j} c_i=-\max_{F_{j+1}}c_i$ cyclically. This is [Wu–Peng, Definition 3.1 and Theorem 3.6](https://hexagonmath.org/pdf/2611.01416v1#page=5); their construction includes every Hanner polytope and every linear form. For cubes alone, the decomposition simply cycles all three coordinate face states together after orienting nonzero coefficients positively.

For $O\subseteq[k]$ let $A_O$ denote the submatrix of those columns and
\[
          P(O,u)=\ker A_O\cap\prod_{i\in O}[-u_i,u_i],\quad u_i>0.
\]
Allow $O=\varnothing$, giving a point. Then
\[
 \boxed{\displaystyle
  \frac{3^{\operatorname{rank}A}s(X)}{\prod_i s(K_i)}
    \ \ge\ \inf_{O,u}\ \frac{s(P(O,u))}{3^{|O|-\operatorname{rank} A_O}} .}       \tag{1}
\]
When the $K_i$ are Hanner polytopes, $s(K_i)=3^{\dim K_i}$ and $\dim X=\sum\dim K_i-\operatorname{rank}A$. The left side is then exactly the face ratio of the target. We use the prior triple construction, not an asserted decomposition into $3^{\operatorname{rank}A}$-orbits. Such linear orbits already encounter a codimension-two obstruction in [Wu–Peng, Remark 6.4](https://hexagonmath.org/pdf/2611.01416v1#page=16).

## 2. Six alternatives and the open-interval comparison

For a face $F$ write $I(F)=c(\operatorname{relint}F)$. For a nondegenerate closed range $[m,M]$ this is the **open** interval $(m,M)$, and for a constant range it is the singleton $\{m\}$. The section meets the interior of the product. Consequently $s(X)$ counts exactly the product faces whose relative interiors it meets. Indeed each such face cuts out a face of the section with relative interior equal to the intersection of the old relative interior with the linear subspace; conversely a relative interior point of a section face has a unique minimal ambient face, and this recovers the section face. Thus a tuple counts precisely when $\prod I(F_i)$ meets $\ker A$.

Choose a uniform triple in each block, a uniform member, and independently decide with probability $1/2$ whether to negate the face. This samples a uniform face even though the negated member need not belong to the selected triple. Condition on the triples. In a given block let $p_1\ge p_2\ge p_3$ be the three lower endpoints reordered. The triple relation and reflection give exactly the six labelled alternatives
\[
                   \operatorname{relint}[p_i,-p_j],\qquad i\ne j.
\]
Here and below repeated intervals count with multiplicity. Necessarily $p_i+p_j\le0$ for all distinct indices.

Fix all other faces. The possible heights in this coordinate compatible with them and the linear equations form either the empty set, a singleton, or an open interval $J$ (possibly unbounded): intersect the product of their relatively open intervals and the whole line with the linear subspace, then project onto the line. Any nonempty intersection is relatively open in the corresponding affine flat, so the stated possibilities are exhaustive.

We may replace the six alternatives by the following simpler six, without increasing the number meeting **any** such $J$.

* **Ordinary.** If $p_1<-p_2$, choose $\max(p_1,0)<u<-p_2$. Use two copies each of $(-u,u),\{-u\},\{u\}$. The two alternatives starting at $p_1$ contain $u$, their negatives contain $-u$, and the two remaining alternatives contain $(-u,u)$.
* **Tied ordinary.** If $p_1=-p_2=u>0$, use the same replacement. Put $b=-p_3\ge u$. If $b=u$ the alternatives are already exactly those three states twice each. Otherwise they are
\[
       \{u\},\ (u,b),\ \{-u\},\ (-b,-u),\ (-u,b),\ (-b,u).
\]
An open interval meeting $(-u,u)$ meets both of the last two; if it contains $u$ it meets both $\{u\}$ and $(u,b)$, and likewise at $-u$. These assignments are disjoint. A singleton inside $(-u,u)$ meets the last two, and a singleton equal to $u$ meets $\{u\}$ and $(-u,b)$, with the opposite argument at $-u$. This endpoint case is why individual interval containment is not claimed.
* **Split.** If $p_1=p_2=0>p_3=-b$, the six alternatives are exactly two copies each of $\{0\},(0,b),(-b,0)$.
* **Zero.** If $p_1=p_2=p_3=0$, all six alternatives equal $\{0\}$.

The coordinatewise comparison applies successively, since all the replacement ranges are again relatively open intervals or singleton sets. Let $O,D,Z$ be the ordinary (including ties), split and zero blocks, respectively.

## 3. Simultaneous lifting of split signs

Ignore multiplicity for the ordinary and split blocks for now, and fix all zero heights. Put
\[
 U=\ker A_{O\cup D}\subseteq\mathbb R^O\times\mathbb R^D,\quad
 L=\ker A_O,\quad V=\pi_D U,\quad
 r=\dim V=\dim U-\dim L .
\]
We claim there are at least $3^r s(P(O,u))$ admissible ordinary/split state tuples. Select $r$ coordinates in $D$ restricting to a coordinate isomorphism $V\to\mathbb R^r$. For each choice of signs $-1,0,1$ in these coordinates take the unique $y\in V$ with those actual values. For sufficiently small $\varepsilon>0$, all components of $\varepsilon y$ lie in the corresponding split ranges given by their signs. These are $3^r$ distinct split patterns. It remains to lift every old ordinary face injectively for each such pattern, not necessarily preserving its precise active inequalities.

Fix $y$ and choose $(z,y)\in U$. The ordinary affine fiber over $\varepsilon y$ is $\varepsilon z+L$. For each face of $P(O,u)$ take a relative interior point $x$. Write $I$ for the signed active coordinate inequalities $\ell_i(x)=u_i$, $\ell_i(X)=\pm X_i$ at this point. On the linear space $L$ consider
\[
          \ell_i(w)\le-\ell_i(z),\quad i\in I.
\]
These inequalities are feasible since $w=-C x$ for $C$ sufficiently large works ($u_i>0$). Choose a feasible $w$ whose active set $I'\subseteq I$ spans on $L$ the same normal space as $I$. This is immediate by quotienting out the common kernel and taking a vertex. Equivalently, if the active normals do not yet span, move along a vector annihilated by them but not by all remaining normals, choosing its sign to hit a further inequality. The first hit strictly increases the active rank. The empty set needs no step.

Now $x+\varepsilon(z+w)$ belongs to the desired fiber, has active set exactly $I'$, and retains strict slack on all the originally inactive inequalities for sufficiently small positive $\varepsilon$. This gives a feasible ordinary face label. That label determines the old face uniquely: in $L$ the equalities indexed by $I'$ define exactly the same affine flat as those indexed by $I$, because both contain $x$ and the restricted normals span the same space. Its intersection with the old box recovers the original face. Thus the lifted labels are distinct. Finitely many choices allow a common sufficiently small positive scale if desired. This proves the claim including $r=0$ or $O=\varnothing$.

## 4. Counting and consequences

Restoring multiplicities yields at least
\[
            2^k 3^{|Z|+r}\,s(P(O,u))
\]
successful labelled tuples out of $6^k$. Since
\[
 |Z|+r+\dim L=k-\operatorname{rank}A_{O\cup D}\ \ge\ k-\operatorname{rank}A ,
\]
their success probability is at least $3^{-\operatorname{rank}A}$ times the infimum in (1), independently of the conditioned triples. Averaging proves (1).

* **Synchronized heights.** If the height constraints have nullity at most one, every smaller box section on the right is an interval or a point. In particular any number of Hanner blocks may be constrained to have the same scalar height, even with arbitrary ties. More generally every subset nullity is at most $k-\operatorname{rank}A$ by zero extension. The result therefore gives the full bound whenever that nullity is at most four by [Sanyal–Werner–Ziegler](https://arxiv.org/abs/0708.3661), or five using [Kitamura's 2026 dimension-five proof candidate](https://github.com/KitaKen1/kalai-three-pow-five) as a separate input. No Lean verification of that input is claimed here.
* **Simple Gale reduction.** Let $P=-P$ be a $d$-polytope with vertices $\pm v_1,\ldots,\pm v_n$. Let $G$ have as rows a basis of linear relations among the $v_i$ (one representative per pair), so $\operatorname{rank}G=n-d$. The polar $P^\circ$ is linearly the cube section $\ker G\cap[-1,1]^n$ by the evaluation map. Polarity preserves the number of nonempty faces, counting the whole polytope on both sides. Any zero column gives an independent interval factor and can be removed. Group the other columns by projective direction: $g_j=\gamma_j a_i$ within each group, $\gamma_j\ne0$. For each group take the cube of its coordinates and height $\sum\gamma_j x_j$. The compressed matrix $A$ consists of one $a_i$ per group. Thus if there are $k$ nonzero directions, all the ordinary instances on the right have dimension at most $k-(n-d)$ (the rank of $A$ is $n-d$ even with zero columns discarded). They are actual sections of smaller boxes; rescaling to cubes preserves the property of having no zero or parallel columns among the defining columns.
* **Minimality.** In particular any strict failure of the face ratio with a repeated direction or a zero column forces a strict failure in a smaller dimension. A counterexample of least dimension has neither kind of column, and the same applies in the other polarity. Equivalently for each polarity no central hyperplane contains all but at most two antipodal vertex pairs: a nonzero linear form vanishing on all the other pairs gives a nonzero element of $\ker G$ supported on those one or two indices, and conversely. For codimension two with $n=d+2$, the bound holds in all dimensions with at most six projective directions, or seven with the additional dimension-five input. No arbitrary rank-two assertion follows solely from (1).

The new part of the proof is the interval replacement and split-sign lifting for multiple linear equations. The old one-equation cube and Hanner results are not claimed as new. Prior screen provisional; in particular none of the numerical findings for other polytope families are used here.
