# A dimension-five nonglobal strict local minimum, and closure under products

Independently proof-checked companion to the [signed Birkhoff and balance theorem](mahler-birkhoff.md). Use its §1 sufficient criterion for **all** origin-symmetric perturbations: a centrally symmetric two-level polytope with positive barycentric rules whose primal and polar incidence masses are balanced is a strict local minimum of the volume product, with linear growth in $\delta_P(K)=\sqrt{d_{\rm BM}(K,P)}-1$. All other steps are given here.

**Theorem.** The Hansen polytope of the path $P_4$ is a strict nonglobal local minimum of the symmetric volume product, modulo linear maps. The same holds for its product with a cube of any dimension. In particular nonglobal strict local minima exist in **every dimension $D\ge5$**, at volume product
\[
                  \frac{121}{120}\,\frac{4^D}{D!}.
\]
The object, its two-level structure and its volume value in dimension five are not new. [Freij, Henze, Schmitt and Ziegler, *Face numbers of centrally symmetric polytopes produced from split graphs* (2013), Lemma 5 and §5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p32/pdf#page=14) record in particular the ratio $121/120$ for the path case by finite enumeration. The assertion here concerns linear stability against unrestricted symmetric convex-body perturbations, not a new computation of that ratio. The cube factors below use direct Cartesian products, not the graph extension in that paper.

## 1. The polytope and its dual

Let $I$ be the list of stable sets of $1-2-3-4$, $J$ the list of cliques, both including the empty set. Use bit masks, with coordinate $i$ encoded by $2^{i-1}$:
\[
 I=(0,1,2,4,8,5,9,10),\qquad J=(0,1,2,4,8,3,6,12).
\]
Define $v_s=(1,\chi_s)$, $u_c=(1,-2\chi_c)$, and
\[
 P=\operatorname{conv}\{\pm v_s:s\in I\},\qquad
 P^\circ=\operatorname{conv}\{\pm u_c:c\in J\}.
\]
To verify the second equality, $u_c\cdot v_s=M_{cs}=1-2\mathbf1_{\{c\cap s\ne\varnothing\}}\in\{\pm1\}$. Conversely $|a+\sum_{i\in s}y_i|\le1$ for every stable set implies $|a|\le1$, $\sum_{i\in s}y_i^+\le1-a$, and $\sum_{i\in s}y_i^-\le1+a$ by taking subsets; here $y^-$ denotes the nonnegative negative part. Nonnegative vectors with all stable-set sums at most one form precisely the convex hull of the clique indicators. Indeed the stable pairs form the edges of the complementary path $3-1-4-2$. For a vector $z$ satisfying the inequalities take a uniform variable $T\in[0,1]$, selecting vertices in one bipartition class if $T<z_i$ and in the other if $T>1-z_i$. The selected set is stable in the complementary path with mean indicator $z$. Thus $(a,y)$ is a mixture with weights $(1+a)/2,(1-a)/2$ of $(1,-2y^-/(1+a))$ and $(-1,2y^+/(1-a))$, omitting zero-weight terms. This proves polarity. All displayed points are vertices by the $\pm1$ first-coordinate layers and the $0/1$ property within each layer.

The permutation $\pi=(3,1,4,2)$ in one-line notation takes the path to its complement. The linear map $L(t,x)=(t,-2\pi x)$ takes $P$ to $P^\circ$, with $|\det L|=16$; $L^{-T}$ takes the dual normals $u_c$ to $v_{\pi c}$. The following labels are exchanged by $\pi$:
\[
 I_0=\{0,1,8,9\}\ \longleftrightarrow\ J_0=\{0,2,4,6\},
 \qquad I_1=I\setminus I_0,\qquad J_1=J\setminus J_0.
\]

## 2. Positive balanced weights

For $c\in J$ the facet $F_{u_c}$ has vertices $T_s=M_{cs}v_s$, indexed by $s\in I$. Write $D_c=5!\,|\operatorname{conv}(0,F_{u_c})|$. The barycentric subdivision into simplices with vertices the vertex barycenters of full chains of faces gives a positive rule: for a point in one simplex, use ordinary simplex coordinates and expand each face barycenter as the uniform average of that face's vertices. Positivity holds almost everywhere since the facet barycenter has positive simplex weight. Denote this rule's mean weights multiplied by $5D_c$ by $B_{cs}$.

Here is the exact subdivision table; the eight columns follow the displayed order of $I$. The last column is the number of full chains within the facet.

| $c$ | $D_c$ | $(B_{cs})_{s\in I}$ | chains |
|---|---:|---|---:|
| $0,2,4,6$ | 5 | $(11/4,11/4,7/2,7/2,11/4,7/2,11/4,7/2)$ | 224 |
| $1,3$ | 6 | $(85/24,85/24,4,47/12,85/24,47/12,85/24,4)$ | 272 |
| $8,12$ | 6 | $(85/24,85/24,47/12,4,85/24,4,85/24,47/12)$ | 272 |

The desired modified values $B'_{cs}$ depend only on the two labels:
\[
             (B'_{cs})_{c\in J_i,s\in I_j}
                   =\begin{pmatrix}11/4&7/2\\7/2&4\end{pmatrix}_{ij}.
\]
For each row put $\gamma_s=(B'_{cs}-B_{cs})/D_c$. Then $\sum\gamma_s=0$, $\sum\gamma_s T_s=0$ and $\gamma_s>-1/8$ by substitution. In fact the changed coefficients are $-1/144$ at the four $I_0$ positions and $1/72$ at the two $47/12$ positions of the row, with other positions unchanged. Thus the facet barycenter can be expanded with strictly positive coefficients $1/8+\gamma_s$ in place of $1/8$. The simplex coordinate of that barycenter has mean $1/5$ in each simplex, so the new scaled weights are exactly $B'_{cs}$. This changes no geometry or subdivision.

On antipodal facets use the reflected rules. Since $2\sum_c D_c=88$, the primal facet cone mass is $D_c/88$. The resulting incidence weight on the vertex $M_{cs}v_s$ of $F_{u_c}$ is therefore $B'_{cs}/440$. Transfer the primal rules to polar facets by $L$. This exchanges the labels of row and column, preserving the indices $0,1$ of the classes; the antipodal signs do not affect any weights. Since the two-by-two table is symmetric, the polar incidence weights are exactly the same. This proves the balance required by the criterion.

For completeness $|P|=88/120=11/15$ and $|P^\circ|=16|P|$. Thus the volume product divided by $4^5/5!$ is $121/120$.

## 3. Exact arithmetic replay

For each facet $F_{u_c}$ every face in it is cut by the other facet inequalities or their intersections. Thus from a current vertex set $R$ the immediate proper nonempty subfaces are the inclusion-maximal proper nonempty cuts by $M_{cs}M_{c's}=\pm1$. For a full chain $\mathcal F$ the absolute determinant $w$ of its five face barycenters is the cone volume scaled by $5!$. Its contribution to $B_{cs}$ is $w\sum_{R\in\mathcal F:s\in R}1/|R|$, since simplex coordinate means are $1/5$. The following standard-library Python code uses only rational arithmetic and reproduces the entire table and the three correction checks. The arithmetic was independently replayed.

```python
from fractions import Fraction as Q
from itertools import permutations
I=[0,1,2,4,8,5,9,10]             # stable sets as bit masks
J=[0,1,2,4,8,3,6,12]            # cliques
loI={0,1,8,9}; loJ={0,2,4,6}
V=[[1]+[(s>>i)&1 for i in range(4)] for s in I]
M=[[-1 if s&c else 1 for s in I] for c in J]
def prod(xs):
    t=1
    for x in xs:t*=x
    return t
perms=[(p,prod(1 if p[i]<p[j] else -1 for j in range(5)
               for i in range(j))) for p in permutations(range(5))]
def det(A):
    return sum(s*prod(A[i][p[i]] for i in range(5)) for p,s in perms)
for c,m in zip(J,M):
    T=[[a*x for x in v] for a,v in zip(m,V)]
    def flags(R):
        if len(R)==1:
            yield [R]
            return
        W={frozenset(i for i in R if m[i]*l[i]==b)
           for l in M for b in (1,-1)}
        W.discard(R); W.discard(frozenset())
        for F in W:
            if not any(F<G for G in W):
                for path in flags(F):
                    yield [R]+path
    D=N=0; B=[0]*8
    for path in flags(frozenset(range(8))):
        assert len(path)==5
        rows=[[sum(T[i][j] for i in F) for j in range(5)] for F in path]
        w=Q(abs(det(rows)),prod(map(len,path)))
        assert w>0
        D+=w; N+=1
        for F in path:
            for i in F:B[i]+=w/len(F)
    goal=[Q([[16,14],[14,11]][c in loJ][s in loI],4) for s in I]
    gap=[(a-b)/D for a,b in zip(goal,B)]
    assert D==(5 if c in loJ else 6)
    assert sum(gap)==0 and min(gap)>-Q(1,8)
    assert all(sum(t[j]*b for t,b in zip(T,gap))==0 for j in range(5))
    print(c,N,D,*(str(b) for b in B))
```

## 4. Closure under Cartesian products and polars

Suppose $A$ and $B$ of dimensions $r$ and $s$ satisfy the balanced two-level criterion. Give $A$ a positive barycentric rule on the **whole body** with mean weights $q_v^A$, the cone masses of its polar facets. Namely, cone the given boundary rules to zero, representing zero by those same $q_v^A$ (positive and equal across antipodes). The boundary mean weights under the radial cone measure are $\sum_u p_u^A b^A_{uv}=q_v^A$ by balance, and the radial variable has the same distribution on every facet. This gives the desired whole-body means; do the same on $B$.

The product $A\times B$ is two-level, with primal vertices $(v,w)$ and polar vertices embedded from each factor. For a primal facet $F_u(A)\times B$ use the product of the facet rule and whole-body rule. Its cone mass is $\frac r{r+s}p_u^A$ and its mean weight at $(v,w)$ is $b^A_{uv} q_w^B$. At a polar facet, the join of $F_v^*(A)$ with $F_w^*(B)$, take the join of the two corresponding polar rules. The mean weight for a polar vertex $u$ from $A$ is $\frac r{r+s} (b^A)^*_{vu}$: the join parameter has the $\operatorname{Beta}(r,s)$ law, independently of the two uniform facet points, by the elementary Jacobian $t^{r-1}(1-t)^{s-1}$ up to a constant. The polar cone at $(v,w)$ has mass $q_v^A q_w^B$. Indeed the free sum is $\{(x,y):\|x\|_{A^\circ}+\|y\|_{B^\circ}\le1\}$; integrating both radial variables leaves independent radial cone measures in the two factors. Thus product balance is exactly the factor balance, and the other facet class is identical with factors exchanged. All rules remain strictly positive almost everywhere. Polarity exchanges the two sides of the criterion.

The same free-sum radial integration gives
\[
 \mathcal P(A\times B)=\frac{r!\,s!}{(r+s)!}\mathcal P(A)\,\mathcal P(B).
\]
A segment satisfies the criterion trivially and has volume product four. Adjoining any number of interval factors preserves the ratio to $4^D/D!$ and the local-minimum property. This completes the theorem.
