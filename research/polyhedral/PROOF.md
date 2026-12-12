# A binary polytope whose Cartesian square saves an inequality

**Proposed theorem.** There is a 40-dimensional polytope $P$ with vertices in
$\{0,1\}^{40}$ such that
$$
\operatorname{xc}(P)=64,\qquad \operatorname{xc}(P\times P)\le127.
$$
Here $\operatorname{xc}$ counts the inequalities in a smallest linear extended formulation, with equations free. The strict inequality would answer the 0/1 question in [Minhao Liu, *Unbounded savings in the extension complexity of Cartesian products*, §7.3](https://arxiv.org/abs/2611.33631v2). The exact cost of this square and the case of matroid base polytopes are left open.

**Credit and scope.** Liu's Theorem 2 gives a rational polytope of complexity 40 whose square has complexity 79. Liu credits an earlier rational counterexample to Shitov. We use Liu's six-cluster construction, the shared generators of Lemma 7, the base description of Proposition 10 and the facet-wedge transfer of Theorem 3. Two changes enable the binary conclusion. We prove the requisite single-factor lower bound with unit shifts in place of the large shifts of Liu's Proposition 9. We then introduce six binary coordinates using two equations, preserving all the required facets and ensuring that all other facet slacks used for wedges are binary.

## 1. The matrix at unit scale

Take clusters $C_0,\ldots,C_5$ of two nodes each, with subscripts modulo six. Join every node of $C_i$ to every node of $C_{i+1}$ and call these four edges type $i$. Rows of the matrix are indexed by the 24 edges. Write $R_v$ for the indicator of the four edges at node $v$, and $R$ for the matrix of these twelve stars. Write $A_s$ for the indicator of type $2s$, with $s$ modulo three. Let $X_t$ indicate the three types $2t+2,2t+3,2t+4$. Form the matrix $S$ of 39 columns
$$
 X_t,\qquad X_t+R_v\qquad(t\in\mathbb Z/3,\ v\in V).
$$
The nonnegative rank $r_+(S)$ is the least number of nonnegative generators whose cone contains all columns. Write $S\boxtimes S$ for the matrix obtained by stacking every ordered pair of columns.

We will prove
$$
 r_+(S)=14,\qquad r_+(S\boxtimes S)\le27. \tag{1}
$$
Indeed, the identities
$$
 X_t=A_{t+1}+\sum_{v\in C_{2t+4}}R_v
     =A_{t+2}+\sum_{v\in C_{2t+3}}R_v
$$
give both upper bounds. Two fixed labels and the twelve stars suffice for one copy, since one label differs from $t$. For a pair of columns, a label $s$ differing from both indices is available. Use the three paired generators $(A_s,A_s)$ and 24 one-sided stars.

### The rank dichotomy

The only relation on the stars up to scaling is the equality of the sum over even clusters and the sum over odd clusters. Indeed, a kernel vector takes opposite values on adjacent nodes and the graph is connected and bipartite. Thus $R$ has rank 11. The functional
$$
 D(z)=\tfrac14\sum_{i=0}^5(-1)^i\sum_{e\text{ of type }i}z_e
$$
vanishes on stars and is one on each $X_t$. Write $I_j$ for the node indicator of cluster $C_j$. We have
$$
 X_t=X_0+Rb_t,\qquad b_0=0,\quad b_1=I_0-I_3,\quad b_2=I_1-I_4.
$$
Consequently $S$ has rank 12 and column space $W=\operatorname{im}R+\mathbb R X_0$.

Suppose $S=GH$ with $r\le13$ nonnegative generators $g_j$ as columns of $G$ and nonnegative coefficient matrix $H$. Remove any zero generator. At least one of $G,H$ has rank 12, since if both had rank 13 their product would have rank 13.

**If $H$ has rank 12**, its row space equals that of $S$. Thus the coefficients of generator $j$ are obtained by applying a linear functional $h_j$ to the columns. Put $c_{jv}=h_j(R_v)$. For every $j$ choose a row where $g_j$ is positive. Some $X_t$ vanishes there, so $h_j(X_t)=0$. Applying $h_j$ to $X_t+R_v$ now gives $c_{jv}\ge0$ for every $v$. Subtraction yields
$$
 R_v=\sum_j c_{jv}g_j.
$$
If $c_{jv}>0$, the star relation gives $c_{jw}>0$ for some node $w$ of the other parity. Then $g_j$ is supported on the intersection of two distinct stars, hence on a single edge. Since the stars together cover all 24 edges, at least 24 generators are needed.

**If $G$ has rank 12**, all its generators belong to $W$. Every nonnegative $g\in W$ is a nonnegative combination of stars and indicators of entire edge types. To see this, write $g=Ry+aX_0$ and subtract the minimum potential in each cluster from both node potentials there. The adjusted potentials are nonnegative. The residual after subtracting their star combination from $g$ is constant on each type and equals its minimum entry there, attained by joining two minimum-potential nodes. Fix such a decomposition for each generator.

Let $o(v)$ be the unique index for which the odd edge type incident with $v$ is present in $X_{o(v)}$. For each of the 24 pairs $(v,t)$ with $t\ne o(v)$, assign the pair to one generator used with positive coefficient for $X_t+R_v$ whose fixed decomposition contains $R_v$ with positive coefficient. Such a generator exists. On the incident odd type the column is supported on exactly the two edges through $v$. A whole type cannot contribute there, and a star at the other endpoint of either edge would also contribute at a forbidden edge.

We count how many pairs can be assigned to a generator.

* If it receives $(v,t)$, every other star $R_w$ in its decomposition must have $o(w)=t$. Otherwise its two odd edges would have to be contained in those through $v$ in the same absent odd type, impossible for $w\ne v$.
* If it receives pairs at two distinct nodes $v,w$, their odd types differ and their indices are forced to be $o(w),o(v)$, respectively. A third node would have to have both odd types. Thus this generator receives just two pairs and cannot be used for any $X_s$, which contains only one odd type.
* If it receives both pairs at $v$, its support lies in the intersection of the supports of the two assigned columns. This is the star at $v$ together with the even type $2o(v)$, the common type of the two corresponding $X_t$. The only target $X_s$ that could use this generator is $X_{o(v)}$, which omits that even type. If used there, the generator is therefore supported on the star alone. Its fixed decomposition then consists solely of a multiple of that star, giving $D(g_j)=0$.

For each $X_s$ select one generator used there with $D(g_j)>0$, possible because $D(X_s)=1$. A generator with two assigned pairs can never be selected. A generator with one assigned pair can be selected only for the target containing its star's odd type. One with none can be selected for at most two targets, since the three targets have empty common support. Thus a generator with $k$ pairs is selected at most $2-k$ times. Summing gives $3\le2r-24$, a contradiction. This proves (1).

## 2. A binary lift retaining the edge facets

Let $B$ be the convex hull of the columns of $S$. Its points are $x=X_0+Ry$ with $y$ defined modulo the vector $\kappa$ equal to $+1$ on even clusters and $-1$ on odd clusters. A complete description is
$$
 x_e\ge0\quad(e\text{ an edge}),\qquad
 y_v+y_w\ge0\quad(v,w\text{ in opposite clusters}),\qquad
 1-\sum_v y_v\ge0. \tag{2}
$$
Opposite clusters have indices differing by three. We give details to check the unit scale directly.

The convex hull is the sum of the triangle on the $X_t$ and the convex hull of zero and the stars. Thus we need $\sum y_v\le1$ and
$y-\alpha_1 b_1-\alpha_2 b_2+a\kappa\ge0$ for some $a$ and $\alpha_i\ge0$ with $\alpha_1+\alpha_2\le1$. With $m_j=\min_{v\in C_j}y_v$, the latter inequalities require
$$
 a-m_3\le\alpha_1\le m_0+a,\qquad -m_4-a\le\alpha_2\le m_1-a,\qquad -m_2\le a\le m_5.
$$
Taking the smallest nonnegative choices gives $m_0+m_3\ge0$, $m_1+m_4\ge0$, $m_3+m_4\ge-1$ and
$$
 \max(-m_2,-m_0,-m_4-1)\le\min(m_5,m_1,m_3+1).
$$
Comparing each lower and upper bound gives exactly the pair inequalities in (2), allowing redundant comparisons.

The affine dimension is 11 by the star differences. For any pair inequality take a target $X_t$ tight there and its ten shifts by stars away from the endpoints. These shifts are independent since the unique relation uses every node. The sum facet contains all shifts of $X_0$, of affine dimension 10 by their rank 11 and common sum one. The facets are distinct, as the changes under the twelve shifts distinguish their normals. The twelve opposite-pair slacks and the sum slack are binary at all columns.

Choose one edge $e_1$ of type 1 and one $e_5$ of type 5. Over $B$ introduce a triple $p_{i1},p_{i2},p_{i3}$ for each $i\in\{1,5\}$, giving a polytope $Q$ by
$$
 0\le p_{ij}\le1,\qquad \sum_{j=1}^3 p_{ij}=1+x_{e_i}. \tag{3}
$$
The projection is all of $B$ because $0\le x_{e_i}\le2$. Each triple has two free dimensions over an interior point, so $\dim Q=15$.

**Integrality.** Use simplex coordinates $\alpha_t$ for the triangle and $\lambda_v$ for the shifts, with an additional zero-shift coordinate $\lambda_*$, both simplex sums one. Then $x=\sum_t\alpha_t X_t+R\lambda$, ignoring $\lambda_*$ in $R\lambda$. In each equation (3), move the contributions of $\alpha,\lambda$ to the left. Each variable column in the two simplex equations and two triple equations has at most one $+1$ and one $-1$. Indeed the two chosen odd types occur in different targets and the two edges have disjoint endpoints. This matrix is totally unimodular by the directed incidence criterion, and adjoining variable bounds preserves this property. Integral right sides give integral vertices in these coordinates. Their images generate $Q$, so every vertex of $Q$ is a target or a shifted target with binary triples.

**Binary coordinates.** The twelve opposite sums and the six bits determine $(x,p)$ affinely. In a difference of potentials with all opposite sums zero, potentials are constant within clusters and opposite on opposite clusters. The two measured edge sums are also zero by (3). Writing the six constants as $(a,b,c,-a,-b,-c)$ gives $b+c=0$ and $a-c=0$, so the difference is a multiple of $\kappa$. This proves injectivity. In particular 15 independent coordinates can be selected from these 18 on the affine hull. Take the six bits and any three of the four sums for each opposite cluster pair. In each block the two diagonal sums of entries agree, determining the omitted entry.

**Facets.** Each facet of (2) lifts to a facet of $Q$. On each there is a point with both measured edge values strictly below two, using a tight target for pair facets and a shift away from the two edges for the sum facet. Mixing with a relative interior point of the facet keeps both values below two for a sufficiently small mixing weight. Hence both fibers have full dimension there. The twelve bit bounds are also distinct facets. Take an interior point of $B$ with both measured values in $(0,1)$, obtained by mixing the triangle barycenter with a small amount of an interior point. One bit can be fixed at either endpoint and the other five chosen strictly between zero and one. These 49 facets exhaust the description.

## 3. The final wedges

Keep the 24 edge inequalities of $Q$. For each of the remaining 25 facet slacks $f$ introduce one variable $z_f$ and replace $f\ge0$ by
$$
 0\le z_f\le f.
$$
Call the result $P$. It has dimension $15+25=40$. At every vertex all intervals are at endpoints and the projected point is a vertex of $Q$, since fixing endpoint choices gives an affine copy of $Q$. Each of the 25 slacks is binary at those vertices. Taking 15 independent binary coordinates as above together with the 25 new coordinates gives the claimed realization.

For clarity, the transfer used here is [Liu, Theorem 3 and Lemma 5](https://arxiv.org/abs/2611.33631v2). The retained slack matrix on $Q$ consists of columns of $S$, by integrality. Its columns have convex hull $B$ because $Q$ projects onto $B$. Thus adjoining all 39 columns does not change the nonnegative rank. The same holds for the square, whose projected convex hull is $B\times B$.

Here is the transfer argument. Over the retained rows, add the two wedge rows for each omitted slack in turn, duplicating each column with the two choices of endpoint. Every current row vanishes at some column where the next slack is positive, by distinctness of the base facets and the independent endpoint choices. This holds also on the square, using either factor independently. If the current nonnegative rank is $r$, two new unit vectors suffice to cover the added rows. Conversely suppose $r+1$ generators suffice. Discard unused ones. The generators meeting the two new rows form disjoint nonempty sets since no column meets both. Restricting to either endpoint leaves at least $r$ generators, so each set has size one. Each such unique generator must vanish in every old row by the stated zero property. This leaves at most $r-1$ generators for the old matrix, impossible.

All retained and split rows are facets by the full interval fibers over relative interiors of retained facets and by fixing one endpoint over base interior points. Applying Yannakakis' factorization theorem to the resulting slack matrices and using (1) gives
$$
 \operatorname{xc}(P)=14+50=64,\qquad
 \operatorname{xc}(P\times P)\le27+100=127.
$$

[Exact consistency check](check.py) uses Python and SymPy to verify the two label decompositions, binary coordinates, dimensions, and ranks of all facet restrictions before the wedges. It is supplementary. The rank lower bound is proved above without computation.
