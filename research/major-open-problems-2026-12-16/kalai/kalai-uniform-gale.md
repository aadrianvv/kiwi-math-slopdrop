# A uniform linear-Gale theorem in arbitrary rank

**Theorem.** Suppose $P=-P$ is a $d$-polytope with $n=d+r$ antipodal vertex pairs $\pm v_j$. Let $A=(a_j)\in\mathbb R^{r\times n}$ have rows a basis of the relations on $v_1,\ldots,v_n$. Assume **every $r$ columns of $A$ are independent**, $r\ge2$, and $d\ge500r$. Then $s(P)>3^d$, with $s$ counting nonempty faces including the body. Equivalently the $v_j$ are in linear general position (every $d$ are independent). No affine general position is assumed on those representatives or on their signed versions. Nonsimplicial facets, including facets containing a representative of every pair, are allowed.

In the polar picture this applies to $[-1,1]^n\cap\ker A$, under the same uniform-column hypothesis. In fact if $n=d+r$ coordinate slab pairs are not all essential, retain one opposite pair for each facet pair. The resulting polar vertex representatives still have every $d$ independent by the complement-minor identity, since they are a subset of the projected coordinate vectors. Thus the rank decreases, the hypotheses persist, and rank one or zero is covered separately by the [Wu–Peng hyperplane theorem, Remark 6.1](https://hexagonmath.org/pdf/2611.01416v1#page=15) or the cube, respectively (non-strict inequality in these cases). This is not the full conjecture for nonuniform Gale data. The separate [rank-two calculation](kalai-rank2-arithmetic.md) has a much better cutoff at $d=50$.

## 1. Face data and rank estimate

Use the [link restriction lemma](kalai-link-restriction.md) with $m=\lfloor(d-1)/2\rfloor$. As in rank two, the polar is the indicated cube section: the evaluation map $\xi\mapsto(v_j\cdot\xi)_j$ has image $\ker A$. A positive-dimensional proper face has more than $r$ free coordinates and its codimension equals the number of active coordinates, by uniformity. Thus $P$ is quasi-simplicial. Each nonsimplex facet $F$ corresponds to a section vertex with free set $T$, $t=|T|<r$, and fixed signs $\epsilon_j$ on $[n]\setminus T$. Denote by a completion any choice of the $t$ remaining signs. A word can complete several facets, but at most
\[
                 L=\sum_{j=0}^r\binom nj ,
\]
since for fixed $T$ the equation determines the free values uniquely. Put $D_i=\binom{i+r-1}{r-1}\le L$ for $i\le m$. The ring $D_F$ of the link lemma is a quotient of the polynomial ring in $r$ variables: as in the rank-two proof, write $\alpha_j$ for the linear form with coefficients $a_j$. Substitution of $\epsilon_j\alpha_j$ for the selected variable and setting $\alpha_j=0$ at missing indices imposes the vertex-position relations, after which one imposes the boundary nonfaces. Thus $g_i(F)\le D_i$.

Here we only need the single Walsh level $s=i-1$ in degree $1\le i\le m$. For clarity we give the exact changes to the [Walsh-channel proof](kalai-rank2-walsh.md). Set $M=\operatorname{Sym}^i(\mathbb R^r)$ and for $|S|=i-1$ let $M_S=(\prod_{j\in S}\alpha_j)\operatorname{Sym}^1(\mathbb R^r)$. These spaces have dimension $r$, and we realize every character $\epsilon_S$ with coefficients in $M_S$ using the product of $i-1$ invariant $z_j$ and one anti-invariant linear combination of the $y_j$. At a missing variable both are zero in the quotient. As before taking **all** completions does not change the simultaneous rank.

For each $(i+r-1)$-subset $U$, the products of $i$ distinct $\alpha_j$ for $j\in U$ form a basis of $M$: each omits $r-1$ indices, and evaluation at a nonzero common annihilator of those forms kills every other product but not this one. For $S\subset U$ the products containing $S$ form a basis of $M_S$. In this ordered full basis each member occurs in exactly $i$ such subfamilies, since one of its $i$ factors is dropped to obtain $S$. Thus the same Gram–Schmidt log-volume proof in §2 of the Walsh lemma gives a common sequence of changes of coordinates $G$ on $M$ with
\[
             \sum_{|S|=i-1}\Pi_{GM_S}\longrightarrow
                 \frac{r\binom n{i-1}}{D_i}I .
\]
Indeed the coefficient after averaging over $U$ is $i\binom n{i-1}/\binom{i+r-1}{i-1}=r\binom n{i-1}/D_i$.

At a completed word take the **stack** of all corresponding quotient maps precomposed by $G^{-1}$. Its rank is at least the largest individual rank, hence at least $1/L$ times the sum of the ranks there. In the trace proof (§3 of the Walsh lemma) project onto the orthogonal complement of the kernel of this stacked map. Its rank summed over words is at least $\sum_F g_i(F)/L$, since every facet has a completion. The resulting bound is
\[
 R_i\ge \frac{r\binom n{i-1}}{2^n D_i L}\sum_F g_i(F).
\]
Using the link lemma, $n=d+r$, and dropping harmless factors, the available excess in degree $d-i$ alone is at least
\[
              2^{d-i}\Delta_i\ \ge\
              \frac{\binom d{i-1}2^{-(i-1)}}{2^r L^2}\sum_F g_i(F).
                                                               \tag{1}
\]
Each surviving facet with $g_i(F)>0$ contributes at least one to the indicated sum.

## 2. Two degrees for long and intermediate local Hilbert functions

We use
\[
       L\le (en/r)^r\le 2^{11d/500},\qquad
       2^{r+1}(d+1)L^3\le2^{2d/25}.                              \tag{2}
\]
The first follows by weighting the binomial sum at $r/n$, then $3(x+1)\le2^{11x/500}$ for $x=d/r\ge500$ (check at 500, then compare logarithmic derivatives). For the second use $r\le d/500$ and $2(d+1)\le2^{6d/500}$ at $d\ge1000$.

Take $k=\lfloor(d+1)/3\rfloor$, $b=\lfloor(d+1)/6\rfloor$, $i_H=k+1$, $i_L=b+1$. Both degrees are between 2 and $m$. Because $D_F$ is a standard graded quotient, once a component vanishes all later components vanish as well.

* If $g_{i_H}(F)>0$, its whole cost $g_F(2)-1$ is at most $2^{d/2+1}L$. In (1) the numerator at $i_H$ is at least $(3/2)^d/(d+1)$ by the binomial mode. This suffices by (2), since $3/2>2^{1/2+2/25}$ (raise to the power 50).
* If $g_{i_H}(F)=0$ but $g_{i_L}(F)>0$, its cost is at most $2^{i_H}L$. In (1) at $i_L$ the numerator is at least $(6/5)^d(5/2)^b/(d+1)$, by the binomial mode with weight $1/5$. Again this suffices by (2): $6/5>2^{1/4}$, $5/2>2^{5/4}$, and $d/4+5b/4>i_H+2d/25$ at $d\ge1000$.

## 3. Short local Hilbert functions

If $g_{i_L}(F)=0$, the simplicial boundary $\partial F$ has a nonface $B$ of cardinality at most $i_L$. Otherwise no nonface generator could kill a degree-$i_L$ polynomial after the linear relations exacted above: before those nonfaces the quotient is a polynomial ring in $r-t\ge1$ variables, by independence of the columns at $T$.

We claim there exists $u\in\mathbb R^r$ such that the signs of $u\cdot a_j$ agree with $\epsilon_j$ for every $j\notin T\cup B$ and no $u\cdot a_j$ vanishes. Indeed quotient $\mathbb R^r$ by $\operatorname{span}\{a_j:j\in T\}$ and denote the projected columns for fixed indices by $\bar a_j$. These form a uniform system of rank $r-t$. If some strictly positive combination of $\epsilon_j\bar a_j$ on $j\notin T\cup B$ were zero, the coefficients extended by zeros on $B$ would be the evaluations of an affine function on the vertices of $F$. To see this, the relations on those vertices are exactly the vectors $(\epsilon_j w\cdot a_j)_{j\notin T}$ for $w$ vanishing on the missing columns, by zero extension of any linear dependence; all are affine since $F$ lies on a supporting plane normalized to value one. Thus the proposed coefficients are orthogonal to the full relation space. Their zero set would expose the missing face with vertex set $B$, impossible. By separation, therefore, a nonzero functional is nonnegative on all these signed projected columns. They span since $n-t-|B|\ge r-t$. The columns on its boundary are independent by uniformity, so one may perturb the functional to be strictly positive on all these columns. Lift it, then perturb again in $\mathbb R^r$ to avoid zeros everywhere, proving the claim.

There are at most $2\sum_{j=0}^{r-1}\binom{n-1}j\le2L$ possible strict sign words, by the usual central hyperplane arrangement count (induct on the number of hyperplanes: new regions are bounded by regions in the induced arrangement on the last hyperplane). Every facet in this case has signs within Hamming distance $i_L$ of one such word outside its missing set. Hence their number is at most
\[
        2L^2\sum_{j=0}^{i_L}\binom nj\ \le\
                       2L^2(6/5)^n 5^{i_L}.
\]
Each costs at most $2^{i_L}L$. Their total cost is therefore at most $2L^3(6/5)^n10^{i_L}<2^d$, using (2), $n\le501d/500$, $i_L\le d/6+2$, $6/5<2^{4/15}$ and $10<2^{10/3}$. This is strictly covered by the unused degree $d-1$, whose available excess is $2^{d-1}\Delta_1=r2^d$. Since all other excess is nonnegative, this proves the theorem.

## Relation to previous results

[Wu and Peng, Remarks 6.1 and 6.4](https://hexagonmath.org/pdf/2611.01416v1#page=15) give the codimension-one case, including arbitrary normals, and discuss the obstacle at codimension two. The classical simplicial bound does not itself control the nonsimplicial facets allowed here. The argument above compares the extra contribution of equivariant link restrictions to the exact cost of removing the stacks; no generic perturbation of the section is assumed.
