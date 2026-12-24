# Rooted bipartite Lipschitz polytopes: an exact profile count and the pair case

This is a continuation of the [Hansen simple-elimination calculation](kalai-hansen-simple-elimination.md). It contains an exact broader reduction, a proof for pair neighbourhoods, and an unresolved finite combinatorial inequality that would settle **all bipartite-graph Hansen polytopes**. The pair case alone does not claim that broader result.

## 1. Product fibres over a cube

Let \(D\) be a bipartite graph with parts \(\{o\}\cup L\) and \(R\); the root \(o\) is adjacent to every vertex of \(R\). Each \(i\in L\) has nonempty neighbourhood \(K_i\subseteq R\). The Lipschitz polytope is the cs polytope of potentials with \(p_o=0\) and \(|p_u-p_v|\le1\) on every edge. Put \(x_j=(p_j+1)/2\) for \(j\in R\) and \(y_i=p_i/2\) for \(i\in L\). Its exact description is
\[
  0\le x_j\le1,\qquad
  \max_{j\in K_i}(x_j-1)\le y_i\le\min_{j\in K_i}x_j .
  \tag{1}
\]
Every fibre is nonempty and the dimension is \(|L|+|R|\): there is an open box with all \(x_j\) near \(1/2\) and all \(y_i\) near zero.

A basic case of (1) is \(H(G)\) for any bipartite \(G\). For a perfect graph the signed clique inequalities for \(H(G)\) are \(\lvert 2\sum_{v\in C}u_v-t\rvert\le1\) for all cliques \(C\), including the empty clique (Freij–Henze–Schmitt–Ziegler, [arXiv:1201.5790](https://arxiv.org/abs/1201.5790), Proposition 2.2(ii)). For the parts of \(G\), use potentials \(p_v=2u_v\) on the first and \(p_w=t-2u_w\) on the second. Adjoin a vertex at potential \(t\) to the second part and a root \(o\) at zero to the first. The signed empty-clique row joins the two new vertices, the singleton rows join every old vertex to the opposite new vertex, and the edge rows are exactly the old cross-edge differences. This graph has the stipulated root. Note that every \(K_i\) for a left nonroot in this example contains the single common right vertex of potential \(t\).

## 2. Exact finite counting problem

Choose a mode \(a_i\in\{0,+,-\}\) for each left vertex. Mode \(+\) means the upper endpoint of (1) when the fibre has positive length, and mode \(-\) the lower endpoint. Mode \(0\) means its interior when the length is positive, or its only value when the fibre collapses. At a given \(x\) let \(P=\{j:x_j=0\}\), \(M=\{j:x_j=1\}\), and call a hyperedge \(K_i\) active when \(a_i\ne0\). Its fibre collapses exactly if both \(K_i\cap P\) and \(K_i\cap M\) are nonempty. Such an \(x\) is thus forbidden for the fixed mode iff this is true for some active \(K_i\).

A profile at that mode consists of \(P,M\) and the set of minimizing arguments in each active \(+\) hyperedge and maximizing arguments in each active \(-\) hyperedge. Count exactly the profiles attained by at least one permissible \(x\). By the finite inequalities in (1), the nonempty face containing the lifted point in its relative interior is specified exactly by this data: the two base endpoint sets are recorded in the box inequalities, the selected argsets are recorded in the tight fibre inequalities at each endpoint, and the collapsed fibre of an inactive edge has exactly the forced tight upper/lower rows on its two base bound sets. Conversely a point in the relative interior of any nonempty face determines its unique such mode and profile by the active inequalities. In particular
\[
  s(\operatorname{Lip}(D))
   =\sum_{a\in\{0,+,-\}^{L}}\#\{\text{permissible profiles at }a\}.
  \tag{2}
\]
A sufficient finite assertion for all (1) is that every signed hyperedge family on \(r\) vertices has at least \(3^r\) permissible profiles, as just defined. The criterion even drops the common \(t\) from the Hansen subcase.

## 3. Complete pair proof

For a fixed mode assume every active hyperedge has size at most two. Singletons impose neither prohibition nor refinement. For a pair its min or max argset records the same three alternatives \(x_u<x_v\), \(x_u=x_v\), \(x_u>x_v\); neither forbids anything beyond having the two coordinates at opposite box boundaries. Duplicated pairs are redundant. Thus an ordinary graph labels the active pairs.

Start with no such pairs; the count is exactly \(3^r\). Add an absent pair \(uv\) to any old graph. Among old profiles, the ones lost are exactly those with \(x_u=0,x_v=1\) or the reverse. They are lost outright, and all other old profiles some number of refinements at least one. We exhibit sufficient split profiles to pay for the losses.

For either orientation of a lost old profile, start with a witness \(x\) and replace \(x_u,x_v\) by a common \(c\in(0,1)\) different from every other coordinate. Keep all other coordinates unchanged. The resulting old profile \(B\) is permissible: replacing two extrema by interior values never creates a forbidden opposite-boundary pair. Within \(B\), the equality \(x_u=x_v\) is not forced, and both side comparisons are possible, by moving them a sufficiently small distance independently: \(uv\) was not an old pair and no old equality incident to \(u\) or \(v\) holds in this witness. Therefore \(B\) gains two profiles after adding \(uv\), without collapse. For a fixed old output profile \(B\) and a fixed lost orientation, the lost profile is uniquely recoverable. All box labels and all old pair comparisons away from \(u,v\) are unchanged; those involving \(u\) or \(v\) are determined by the prescribed old boundary and whether the other endpoint was at the same old boundary. Thus at most two lost profiles are charged to any one \(B\). The total number of profiles does not decrease. Induction and (2) give \(s\ge3^{|L|+|R|}\) when every \(K_i\) has size at most two.

This class includes the graph obtained by subdividing each edge of any simple graph once and adjoining a new root adjacent to all old vertices. It is not a degree bound on the right-side vertices. We have not performed an exact novelty audit on this separate Lipschitz subclass. The argument does **not** by itself apply to active hyperedges of size at least three: moving one boundary argument into the interior may overwrite an old minimum among untouched interior arguments, which is not then reconstructible from the new table.

## 4. A simpler unresolved sufficient inequality

Fix disjoint boundary sets \(P,M\) and assume no active \(K_i\) meets both. Put \(F=R\setminus(P\cup M)\). For active \(+\) edges intersecting \(P\) and active \(-\) edges intersecting \(M\), the extremal argset is already fixed. Delete those edges. For the other edges restrict to \(F\), discarding empty sets. The remaining min/max argsets are exactly the normal-fan profiles of the Minkowski sum of the signed coordinate simplices of these restricted sets. Indeed optimization of a common linear functional on a Minkowski sum decomposes uniquely into optimization faces on the summands: if two directions optimize exactly the same sum face, any summand vertex occurring in one optimizer must optimize for the other direction as well, by holding all other summands fixed. Conversely the tuple specifies the sum face. Every functional has the same min/max profile after translating and rescaling all its coordinates to \((0,1)\), so no realizable profiles are missed here.

Let \(\mathcal C\) be the connected components of the clique-expansion graph of these restricted hyperedges on \(F\), including singleton components. The Minkowski sum decomposes as a Cartesian product in the corresponding coordinate sets. For each \(B\in\mathcal C\) its affine dimension is \(|B|-1\), since its direction space is the span of the edge differences of its connected graph. Any polytope of dimension \(k\) has at least \(2^{k+1}-1\) nonempty faces (the simplex lower bound, also follows by induction on a facet and strict vertex figure). It follows that the number of permissible profiles is bounded below by
\[
  \sum_{\substack{P,M\subseteq R,\ P\cap M=\varnothing\\\forall i\ {\rm active},\ K_i\text{ does not meet both}}}
  \ \prod_{B\in\mathcal C(P,M)}(2^{|B|}-1).
  \tag{3}
\]
The remaining inequality is that (3) is at least \(3^r\). Equivalently a boundary pattern may mark every free component by an arbitrary **nonempty** subset and the resulting count should be at least the number of ternary words. In each of 1,000 random signed families for \(r=2,\ldots,7\) the count was at least \(3^r\), with exact minimum at that value. This is not a proof. A simple pairwise bound grouping complementary free supports already fails: on four vertices the active edges \(\{0,2,3\}\) with sign \(+\) and \(\{0,1\}\) with sign \(-\) yield terms 4 and 4 for \(F=\{0\}\) and its complement, while their proposed combined baseline is \(2^1+2^3=10\). Other supports supply the compensation.
