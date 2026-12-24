# The path-plus-threshold Hansen polytopes: exact flags, volume product and strict local minimality

[Freij, Henze, Schmitt and Ziegler, *Face Numbers of Centrally Symmetric Polytopes Produced from Split Graphs* (2013), §4.3 and §5, pp. 12–14](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p32/pdf#page=14) attach an arbitrary threshold graph $T$ to the four-vertex path by joining every vertex of $T$ to both inner vertices of the path, and to neither endpoint. For the Hansen polytopes of these graphs they computed the full flag and Mahler formulas through dimension ten and proposed them in all dimensions. Here both formulas follow from a single substitution operation. The volume and flag arguments are independent of the local analysis.

**Theorem.** If $H$ is the resulting Hansen polytope, $d=5+|V(T)|$, then
\[
 \boxed{\quad
 \operatorname{ff}(H)=2^d\big(d!+4(d-4)!\big),\qquad
 \mathcal P(H)=\frac{4^d}{d!}\left(1+\frac{(d-4)!}{d!}\right).
 \quad} \tag{1}
\]
Here $\operatorname{ff}$ counts maximal chains of faces and $\mathcal P(L)=|L|\,|L^\circ|$. Moreover, $H$ is a strict nonglobal local minimum of the volume product **among arbitrary origin-symmetric convex bodies modulo linear maps**, with linear growth in $\sqrt{d_{\rm BM}(K,H)}-1$. This last assertion uses the balanced two-level criterion proved in [§1 of the balanced incidence theorem](mahler-birkhoff.md). It is not a new claim for the face count $3^d+16$, which was already proved by the cited authors.

## 1. A block model and the volume calculation

For any origin-symmetric body $B$ of dimension $m\ge1$ set $d=m+4$ and define
\[
 K(B)=\{(b,u,v):\ \|b\|_B+|v_1|+|v_2|\le1,\quad
                |u_i|+|v_i|\le1\ (i=1,2)\}.
\]
Here $u,v\in\mathbb R^2$ and $\|\cdot\|_B$ is the gauge. We will always use $j=3-i$. There are two generating classes:
\[
 A:\quad (b,u,0),\ b\in B,\ u\in\{\pm1\}^2;
 \qquad
 E_i:\quad b=0,\ v_i=\pm1,\ u_j=\pm1,\ v_j=u_i=0.
\]
Indeed set $t_i=|v_i|$, $s=1-t_1-t_2$. Use total weights $s,t_1,t_2$ on $A,E_1,E_2$ respectively, the first with $b$-component $b/s$, the others with $v_i$ signs fixed. On the classes where $u_i$ may be nonzero use signs of mean $u_i/(1-t_i)$, independently when both coordinates are free. Ignore zero-weight choices and their undefined means. This proves the convex hull description. For a polytopal $B$ the list restricted to its vertices is exactly the vertex list: a vertex value of $b$ forces the $A$ class and that value, and an endpoint $v_i=\pm1$ forces $E_i$.

Use Hansen coordinates $(x_0,x_S,x_C,x_T)$, with the polytope the convex hull of $\pm(1,\chi_L)$ over stable sets $L$; $C_i$ are the inner path vertices and $S_i$ their respective neighboring endpoints. Put $c_i=x_{C_i}$. The invertible linear change
\[
 b=(x_0-c_1-c_2,x_T),\qquad u_i=2x_{S_i}-x_0+c_i,\qquad v_i=c_i
\]
identifies $H$ with $K(B)$ where $B$ is the Hansen polytope of $T$. Indeed stable sets avoiding $C$ give exactly $A$ with $b$ among the generating points of $B$. If they contain $C_i$, they cannot contain the other inner point, $S_i$, or vertices in $T$; this gives $E_i$. The empty threshold graph has body $[-1,1]$. Adjoining an isolated vertex gives a product with a segment (center the new indicator by $2x_{\rm new}-x_0$); adjoining a dominating vertex gives a free sum with a segment, as the only two new points are $\pm(1,0,\ldots,0,1)$ outside the old plane. Thus for a threshold graph $B$ is Hanner, of dimension $m=|V(T)|+1$.

Testing the generating classes gives
\[
 K(B)^\circ=\{(y,a,c):\ \|y\|_{B^\circ}+|a_1|+|a_2|\le1,\quad
                  |c_i|+|a_j|\le1\}.
\]
This is $K(B^\circ)$ in the coordinates $\tilde u_i=c_j,\tilde v_i=a_i$. On the triangle $\Delta=\{t_1,t_2\ge0:t_1+t_2\le1\}$ let
\[
 J_m=\int_\Delta s^m(1-t_1)(1-t_2)\,dt
     =\frac{m!}{d!}\big(d(m+1)+1\big).
\]
Use $(1-t_1)(1-t_2)=s+t_1t_2$ and the elementary beta integral
$\int_\Delta s^a t_1^b t_2^c\,dt=a!b!c!/(a+b+c+2)!$ for nonnegative integers. Slicing yields $|K(B)|=16|B|J_m$. Multiplying by the polar formula gives
\[
 \frac{\mathcal P(K(B))}{4^d/d!}
  =\frac{\mathcal P(B)}{4^m/m!}
    \frac{(d(m+1)+1)^2}{(m+1)(m+2)(m+3)(m+4)}
  =\frac{\mathcal P(B)}{4^m/m!}\left(1+\frac{m!}{d!}\right).
 \tag{2}
\]
For Hanner bodies the first ratio on the right is one, by the usual product rule
$\mathcal P(B_1\times B_2)=r!\,q!\,\mathcal P(B_1)\mathcal P(B_2)/(r+q)!$ for factor dimensions $r,q$ (integrate the free-sum radial variables in the polar). This proves the volume formula and strict excess over the cube.

## 2. Full flags by shuffling face chains

For a polytope $B$ write $P=K([-1,1])$, the five-dimensional base. Its faces, including the whole body, come in three classes, according to the first coordinates among their $A$ vertices:
* $Z$: no $A$ vertex;
* $M$: exactly one sign occurs;
* $F$: both signs occur.

The letter $M$ denotes a marked face. In $F$, both signs occur for each participating $u$. The face system of $K(B)$ is obtained as follows:
* $Z$ is unchanged;
* $F$ replaces each participating pair of opposite first-coordinate signs at a given $u$ by the whole copy of $B$ at that $u$, gaining $m-1$ dimensions;
* $M$ forgets the common sign (equivalently keep the positive representative only), replacing the first-coordinate vertex at each participating $u$ by the same proper nonempty face $G$ of $B$. The dimension becomes $\dim M+\dim G$.

To check this, maximize a linear function $(y,a,c)$ over $A,E_1,E_2$. The class maxima are $h_B(y)+|a_1|+|a_2|$ and $|c_i|+|a_j|$; for active $A$ the $b$-component runs over $B$ if $y=0$, otherwise over its exposed face. The nonzero maximum value $h_B(y)$ can be prescribed for any proper nonempty face by scaling an exposing functional. If $A$ is absent its coefficient may be set to zero, preserving strict inactivity. This proves the list and shows directly from the vertex sets that inclusion is ordinary base inclusion along a fixed sign together with label inclusion for two marked faces. For a marked face project $b$ to a scalar functional equal to one on $G$. Its kernel in the affine direction space is exactly the direction space of $G$: differences within a copy of $G$ occur, and every $b$-component is in $\operatorname{span}G$. For a free face project to any functional of $B$-support one; all directions of $B$ occur, giving the claimed $m-1$ extra dimensions.

A base full flag has at least one marked face. Indeed a direct cover $Z\subset F$ is impossible, as the zero first-coordinate hyperplane crosses the relative interior of $F$, and a face lying in it cannot be a facet of $F$. The marked faces form a consecutive block with fixed sign. The same description rules out a direct cover in $K(B)$, by the dimension formula. The first marked label must be a vertex of $B$ and the last a facet: one can first shrink the label or last enlarge it otherwise. Within the marked block each cover either raises the base by one dimension or the label by one, but not both. At entry and exit the base dimension rises by one as well. Consequently a full flag of $K(B)$ is obtained uniquely from a base full flag modulo sign, a full flag of $B$, and an interleaving of the $r-1$ base marked steps with the $m-1$ label steps, if the base flag has $r$ marked faces.

Let $N_r$ count base full flags with $r$ marked faces before forgetting the sign. Their values are
\[
                 (N_1,N_2,N_3,N_4,N_5)=(896,768,768,768,768).
\]
Here is a complete exact replay (independently rerun) for this fixed 16-vertex polytope. Its facets are listed using the polar inequalities in §1. For any face $R$ the immediate subfaces are the inclusion-maximal strict intersections with facets of the ambient polytope, since every face is an intersection of facets.

```python
from itertools import product
from collections import Counter
from functools import lru_cache
S=(-1,1)
V=[(x,a,b,0,0) for x,a,b in product(S,repeat=3)]
V += [(0,0,a,b,0) for a,b in product(S,repeat=2)]
V += [(0,a,0,0,b) for a,b in product(S,repeat=2)]
U=[(x,0,0,a,b) for x,a,b in product(S,repeat=3)]
U += [(0,a,0,b,0) for a,b in product(S,repeat=2)]
U += [(0,0,a,0,b) for a,b in product(S,repeat=2)]
cuts=[frozenset(v for v in V if sum(a*b for a,b in zip(u,v))==1)
      for u in U]
@lru_cache(None)
def counts(R):
    if not R:return Counter({0:1})
    W={R&f for f in cuts}-{R}
    marked=len({v[0] for v in R if v[0]})==1
    C=Counter()
    for T in W:
        if not any(T<H for H in W):
            for r,a in counts(T).items():C[r+marked]+=a
    return C
print(sorted(counts(frozenset(V)).items()))
```

Reflection of the first coordinate pairs base flags freely. Hence
\[
 \begin{aligned}
 \operatorname{ff}(K(B))
  &=\frac{\operatorname{ff}(B)}2
     \sum_{r=1}^5 N_r\binom{m+r-2}{r-1}\\
  &=16\operatorname{ff}(B)
     \left(\frac{(m+4)!}{m!}+4\right).
 \end{aligned}
\]
The second identity uses $\sum_{r=1}^5\binom{m+r-2}{r-1}=\binom{m+4}4$. A segment has two flags, polarity reverses flags, and products shuffle the factor steps in $\binom{r+q}r$ ways. Thus Hanner bodies have $\operatorname{ff}(B)=2^m m!$. This proves the flag formula of (1).

## 3. The substitution preserves balanced two-level structure

Assume $B$ satisfies the [balanced incidence criterion, §1](mahler-birkhoff.md). Its chosen primal and polar rules have mean weights $b^B_{yx}$ and $(b^B)^*_{xy}$, where $x$ is a vertex of $B$, $y$ a vertex of $B^\circ$, $y\cdot x=1$. With $p_y,q_x$ denoting the corresponding primal and polar cone masses, recall $p_y b^B_{yx}=q_x(b^B)^*_{xy}$. When sampling a point at a fixed normalized radius $0\le \rho<1$ in $B$ with radial direction given by cone measure, we can represent it barycentrically with mean weights $q_x$ independently of $\rho$: interpolate with weights $\rho,1-\rho$ between the boundary rule and zero represented by the $q_x$. Indeed $\sum_y p_y b^B_{yx}=q_x$, and the $q_x$ are equal on antipodal pairs. In the interior these vertex weights are all strictly positive, almost surely. The same holds dually.

The polar vertices of $K(B)$ are of types
\[
 A^*=(y,0,\eta),\qquad E_i^*:\quad y=0,\ a_i=\sigma,\ c_i=\tau,
       \ a_j=c_j=0,
\]
where the entries of $\eta$ and the letters $\sigma,\tau$ denote signs. The two-level condition follows immediately by testing the two primal classes. We construct positive barycentric rules and check their incidence weights. Put $Z=dJ_m$ below.

### 3.1. Rules on the two kinds of facets

On the facet with normal $A^*=(y,0,\eta)$ we have $v_i=\eta_i t_i$ and $b=s b_0$ for $b_0\in F_y(B)$. The normalized cone mass at $dt$ is
\[
       \frac{m p_y}{4Z}s^{m-1}(1-t_1)(1-t_2)\,dt . \tag{3}
\]
Conditionally $b_0$ is uniform on the facet and $u_i$ are independent uniforms in $[-(1-t_i),1-t_i]$. Indeed the facet area divided by the length of its normal is obtained by integrating $s^{m-1}|F_y(B)|/\|y\|$ against the two interval lengths; $|F_y(B)|/\|y\|=m|B|p_y$. Divide by $d|K(B)|$. Use the generating decomposition of §1 with weights $s,t_1,t_2$, the given facet rule at $b_0$, and independent free signs as there. This is positive on all incident vertices almost everywhere.

On a facet of normal $E_i^*$, one has $u_i=\sigma(1-t_i)$, $v_i=\tau t_i$. The cone mass at $dt$ is
\[
                    \frac1{4Z}s^m(1-t_j)\,dt . \tag{4}
\]
Indeed $v_j$ has two signs, $u_j$ has interval length $2(1-t_j)$, $b\in sB$, and the area factor $\sqrt2$ for the tied coordinate pair cancels the normal length. These variables are conditionally uniform and independent given $t$. Set
\[
 \rho=\|b\|_B/s,\quad z=u_j/(1-t_j),\qquad
 \gamma=\frac{2s}{m+3}(1-\rho)(1-|z|).
\]
Use total vertex weights
\[
                 A:s-\gamma,\qquad E_i:t_i,\qquad E_j:t_j+\gamma .
\]
On $A$ take the whole-body rule at $b/(s-\gamma)$, $u_i=\sigma$ and free sign $u_j$ of mean $u_j/(1-t_j-\gamma)$. On $E_i$ take the same free sign mean and set the $v_i$ sign to $\tau$. On $E_j$ take $u_i=\sigma$ and the $v_j$ sign of mean $v_j/(t_j+\gamma)$. These prescriptions give the required point by direct substitution. They are positive almost everywhere: $0<\gamma<\min\{s-\|b\|_B,1-t_j-|u_j|\}$ in the generic interior, using $s\le1-t_j$. Coordinates that are fixed are exactly those dictated by incidence. Moreover
\[
              \mathbb E[\gamma\mid t]=\frac{s}{(m+1)(m+3)} \tag{5}
\]
since $\rho$ has density $m\rho^{m-1}$ and $z$ is uniform on $[-1,1]$. The radial rule for $b/(s-\gamma)$ still averages to $q_x$ conditional on $\rho,z,t$ because its normalized radius depends only on those variables, not the radial direction. Free signs average equally by reflection.

### 3.2. Matching primal and polar incidence weights

By an incidence weight we mean normalized cone mass times mean vertex weight. Define
\[
 \begin{aligned}
 L&=m\int_\Delta t_i s^{m-1}(1-t_i)(1-t_j)\,dt,\\
 C&=\int_\Delta t_i s^m(1-t_j)\,dt .
 \end{aligned}
\]
Both are independent of the choice of $i$. From (5) and the beta integrals,
\[
 \int_\Delta\mathbb E[\gamma\mid t]s^m(1-t_j)\,dt
   =\frac{m!}{(m+4)!}
   =\int_\Delta(t_i-t_j)s^m(1-t_j)\,dt .
\]
Consequently
\[
 \int_\Delta(t_j+\mathbb E[\gamma\mid t])s^m(1-t_j)\,dt=C,\qquad
 \int_\Delta(s-\mathbb E[\gamma\mid t])s^m(1-t_j)\,dt=L.
\]
For the second identity, integrate $L$ by parts in $t_i$ to get $\int_\Delta(1-2t_i)s^m(1-t_j)\,dt$.

Combining these equations with (3), (4) gives the following weight for each **individual** incident vertex, with all its signs fixed:
\[
\begin{array}{c|cc}
 & A\text{ with }x & E_h\\ \hline
 A^*\text{ with }y & m p_y b^B_{yx}/(16d) & Lp_y/(8Z)\\
 E_i^* & Lq_x/(8Z)& C/(8Z)
\end{array} \tag{6}
\]
For instance, in the upper left the total weight $s$ is split by four independent sign combinations and the factor rule. In each off-diagonal cell there are two choices of the one free sign for a given index and factor vertex. In the lower right the two cases $h=i$ and $h=j$ give the same answer precisely by the $\gamma$ correction. Construct the polar rules by the same formulas with $B^\circ$ and the indicated swap of coordinates. This transposes the two vertex classes, perhaps permuting $E$ indices, and exchanges $p$ with $q$. The upper left weights match by factor balance, the off-diagonal entries match, and the lower right is independent of indices. This proves (2) of the criterion at every incidence.

Finally, segments satisfy the criterion; Cartesian products and polarity preserve it by [the product lemma](mahler-hansen.md), §4. Thus every Hanner factor $B$ is eligible. The criterion proves the strict local assertion, and (2) gives a nonglobal excess decaying as $1/[d(d-1)(d-2)(d-3)]$ for this family.
