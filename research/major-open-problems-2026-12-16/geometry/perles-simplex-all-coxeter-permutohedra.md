# Perles simplex quotients in all finite Coxeter types

17 December 2026. Research draft, independently proof-checked.

**Theorem.** Let \(P\) be a polytope whose edges are parallel to roots from a finite real root system, and let \(d\ge1\) be its intrinsic dimension. At every vertex \(v\) there is a face \(F\ni v\) of dimension at least \(\lceil d/5\rceil\) in which \(v\) is simple. Therefore \(F/v\) is a simplex quotient of dimension at least \(\lceil d/5\rceil-1\). In particular every generalized Coxeter permutohedron of dimension \(d\ge 5k+1\) has a \(k\)-dimensional simplex quotient at every vertex.

The root-direction convention agrees with the normal-fan definition of generalized Coxeter permutohedra in Ardila–Castillo–Eur–Postnikov, [Proposition 2.6 and §4](https://arxiv.org/pdf/1904.11029). The finite root systems included here are crystallographic or not, reducible or irreducible. This gives Perles's simplex-quotient conjecture, as stated in [Kalai–Kleinschmidt–Meisinger, Conjecture 4.3](https://math.huji.ac.il/~kalai/mmf.pdf#page=11), on that whole class. As in the type-\(A\) companion, this is a quotient in a face interval, not a simplex face of \(P\) or its polar for every \(k\).

## 1. The signed-root step

Suppose the edge directions are among \(\{\pm e_i,\ \pm(e_i-e_j),\ \pm(e_i+e_j)\}\), including in particular types \(B,C,D\). Fix \(v\). Keep only the \(N\) labels that occur in at least one incident edge at \(v\). Other labels are constant on the whole polytope, since the incident rays of \(v\) span the direction space. In particular \(N\ge d\).

The vertex normal cone is described by one irredundant inequality for each incident root direction: these directions are the extreme rays of the tangent cone, and give distinct facets of the normal cone modulo its lineality. Choose a strict normal in which all \(N\) coordinates are nonzero; the strict normal inequalities define a nonempty open set in the ambient coordinates, even when there is lineality. Change signs of coordinates so that this normal has all coordinates positive. This orthogonal sign change preserves the allowed root directions (including in type \(D\)). The normal cone now has three kinds of inequalities:
\[
     u_i\le u_j,\qquad
     u_i+u_j\ge0,\qquad
     u_i\ge0 .
 \tag{1}
\]
Indeed the sign of a sum or singleton is forced by the positive strict normal; comparison signs are chosen according to their arrows.

Let \(W\) be the labels incident to comparison inequalities and \(U\) the other labels, with sizes \(w,u\), respectively. For a normal with all coordinates positive, the sums and singletons are strict. The comparisons form the cover inequalities of an acyclic poset on \(W\) (a transitive comparison would contradict irredundancy); there are no isolated labels in this poset. Apply the simultaneous rank-band star construction of [the type-\(A\) companion] on \(W\). It gives values making exactly an independent set of \(r\ge w/4\) comparison inequalities tight, with all other comparisons strict. The values on \(W\) can be shifted by a common constant, so can all be chosen positive or greater than any fixed positive number. If \(W\) is empty, use \(r=0\).

On \(U\), let \(S\) be the labels having a singleton inequality, with \(s=|S|\). Make a graph on \(U\) by the sum inequalities. No edge joins two elements of \(S\): such a sum inequality would be implied by the two singletons and hence redundant. Let \(I\) be any maximal independent set of the subgraph on \(U\setminus S\), and write \(i=|I|\). Every label of \(I\) has some sum neighbor, since no comparison or singleton involves it and every retained label is active. No such neighbor lies in \(I\).

We construct three allowable normals, each with exactly the indicated sets of tight inequalities. All unspecified positive values below can be chosen strictly positive.

* **Singletons.** Give the comparison labels their positive rank-band values, put every label of \(S\) at zero, and all other isolated labels strictly positive. Sums remain strict, since no sum joins two members of \(S\). The tight directions consist of the \(r\) comparison roots and the \(s\) singletons; their supports are disjoint, so these \(r+s\) roots are independent.
* **Negative centers with private tight roots.** Give all labels outside \(I\) pairwise distinct positive values in a strict order satisfying every comparison (possible by a linear extension). At each \(a\in I\), set \(u_a=-\min_{b\sim a}u_b\). Each center has a unique minimizing neighbor and no singleton constraint or comparison. Sums between two centers are absent. Consequently there is exactly one tight sum per center and no other tight inequality. These \(i\) roots are independent because each uses its own distinct center coordinate, not occurring in the others.
* **Positive leaves with private tight roots.** Choose distinct numbers \(a_x>0\) for \(x\in I\), and put \(u_x=-a_x\). Give \(W\) its rank-band values shifted above every \(a_x\), so the sums between a center and a comparison label are all strict. For each label \(b\in U\setminus I\) adjacent to some center, set \(u_b=\max_{x\in I\cap N(b)} a_x\). Each such leaf is strictly positive with exactly one tight sum to its unique maximizing center. Other isolated labels are positive; all singletons and other sums are strict. The tight sum roots are independent by their distinct leaf coordinates. Their supports are disjoint from \(W\), so they can be counted along with the \(r\) tight comparison roots. Maximality of \(I\) captures every label of \(U\setminus(S\cup I)\), giving at least \(r+u-s-i\) independent tight roots.

In each construction the exposed primal face containing \(v\) has the indicated tight root directions and only those as its incident rays at \(v\). Independence therefore makes \(v\) simple in that face, with dimension equal to the number of tight roots. If \(T\) is the largest dimension of a face in which \(v\) is simple, we have
\[
 T\ge r+s,\qquad T\ge i,\qquad T\ge r+u-s-i,\qquad r\ge w/4 .
\]
The first and third inequalities give \(2T\ge2r+u-i\), hence \(3T\ge w/2+u\). Also \(T\ge r\ge w/4\), so
\[
     N=w+u\le 3T+w/2\le5T .
\]
As \(N\ge d\), this proves the claim for every signed-root polytope. In the type-\(A\) case alone the separate rank-band proof gives the stronger \(\lceil(d+1)/4\rceil\) bound.

## 2. Reduction to irreducible root systems

By the classification of finite real root systems (Ardila–Castillo–Eur–Postnikov, Theorem 3.3), an irreducible system either has one of the type-\(A\) or signed coordinate realizations just treated, or has rank at most eight. Coincident rays of \(B\) and \(C\) have the same set of directions, and the noncrystallographic rank-two dihedral family also has bounded rank. In an exceptional component of positive intrinsic dimension \(d_i\le8\), any vertex lies on a face of dimension \(\min(2,d_i)\) (take a maximal face flag through the vertex). Such a segment or polygon is simple at the vertex, and its dimension is at least \(d_i/5\).

For a reducible root system, decompose its Euclidean space into its orthogonal irreducible root subspaces \(V_i\). The polytope is the product of its projections \(P_i\) onto \(V_i\). To verify this, write a direction as \(u=\sum u_i\), and choose a vertex \(v\) maximizing \(u\) on \(P\). If \(v_i\) failed to maximize \(u_i\) on \(P_i\), a tangent direction at \(v\) would improve \(u_i\), so at least one incident edge ray would improve it. Such an edge must lie in \(V_i\), and so would also improve \(u\), a contradiction. Thus support functions of \(P\) and the product of projections agree. The projections inherit the root-direction restriction, and the intrinsic dimensions sum to \(d\).

At the chosen vertex of the product, take the product of the faces obtained in its factors, using a point for zero-dimensional factors. Tangent rays are independent across factors, so the product face is simple at the vertex, of dimension at least \(\sum_i d_i/5=d/5\). Its vertex figure has the asserted simplex dimension and realizes the interval \([v,F]\).

The edge-direction and Coxeter classification imports are standard. Targeted searches did not identify an earlier exact Perles result on this class. The recent Blanton–De Loera–Sherman-Bennett [preprint on persistent subdivisions](https://arxiv.org/abs/2606.28680) concerns generic whole-orbit Coxeter permutohedra and persistent triangulation simplices, not face-interval simplex quotients of arbitrary deformations.