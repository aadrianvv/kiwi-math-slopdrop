# Kalai’s face count for Hansen polytopes via simple elimination

**Theorem.** Let \(G\) be any finite simple graph, and let \(G^+\) add a vertex \(v\) with neighbourhood a clique \(K\subseteq V(G)\). For \(i\in K\) put \(B_i=V(G)\setminus(K\cup N_G(i))\). If the sets \(B_i\) are linearly ordered by inclusion, then their twisted stable-set prisms satisfy
\[
 s(H(G^+))\ \ge\ 3s(H(G)).
\]
Here \(s\) counts all nonempty faces, including the whole polytope. In particular **every Hansen polytope of a strongly chordal graph, or of its complement**, satisfies Kalai’s \(3^d\) conjecture. The one-step result does not assume the initial graph is perfect. The proof does not give the result for arbitrary chordal graphs or arbitrary Hansen polytopes.

We use \(H(G)=\operatorname{conv}\{(1,x),(-1,-x):x\in\operatorname{STAB}(G)\}\), where the stable-set polytope is the convex hull of stable-set indicator vectors. It is of dimension \(1+|V(G)|\) because the empty set and all singletons give the requisite affine span on each layer.

## 1. A fibre formula for a simplicial attachment

Let \(Q=H(G)\). Temporarily assume only that \(K\) is a clique. A point \((t,y)\in Q\) has a representation
\[
 y=a x^+-b x^-,\qquad a=(1+t)/2,\quad b=(1-t)/2,\quad x^\pm\in\operatorname{STAB}(G).
\]
The stable-set polytope is downward closed in the nonnegative orthant: realize a point by a distribution on stable sets and independently thin each selected element to the required smaller marginal. Consequently there is always a representation with the (unnormalized) marginal vectors \(a x^+=(y)_+\) and \(b x^-=(-y)_+\). At zero mass there is no corresponding choice to make.

Every stable set contains at most one element of \(K\). Thus in the positive layer the mass available to choose \(v\) is exactly \(a-\sum_{i\in K}a x_i^+\), and similarly in the negative layer. The two individual mass bounds are tight, attained by using the minimal marginal decomposition and adjoining \(v\) whenever the respective layer’s \(K\) is empty. Choose \(v\) never on the opposite layer. Convexity, and the fact that every representation has \(a x_i^+\ge(y_i)_+\) and \(b x_i^-\ge(-y_i)_+\), give the exact fibre for the new coordinate:
\[
 \left[-b+\sum_{i\in K}(-y_i)_+,\quad
          a-\sum_{i\in K}(y_i)_+\right].
 \tag{1}
\]
Its width is \(1-\|y_K\|_1\). If \(K\) is empty, the width is constantly one and an affine change makes a direct segment product.

## 2. Count faces over each old relative interior

For a nonempty face \(F\) of \(Q\), label each of its vertices by its \(y_K\)-projection in \(\{0,\pm e_i:i\in K\}\). Let \(J(F)\) be the indices with both labels \(+e_i\) and \(-e_i\) present. Call \(F\) collapsed if there is no vertex with label \(0\) and \(J(F)\) is empty.

A point belongs to \(\operatorname{relint}F\) precisely when it admits a convex combination with strictly positive weights on every vertex of \(F\). Thus the width in (1) vanishes everywhere on a collapsed \(\operatorname{relint}F\), and is everywhere positive on any other \(\operatorname{relint}F\): an actual \(0\) label or two opposite labels supplies strict slack in the norm inequality. Coordinates with a single sign label keep that strict sign; absent coordinates stay zero. On each double coordinate the sign can be chosen independently from \(+,0,-\): independently bias the positive weights of the two opposite label groups, then normalize all weights by their sum. Hence the number of sign patterns on \(\operatorname{relint}F\) is \(3^{|J(F)|}\).

One can read the minimal face containing any point of \(H(G^+)\) from a finite inequality system: take all old facet inequalities and express the two bounds in (1) by their affine inequalities indexed by subsets of \(K\). Old active rows determine \(F\). For positive fibre width there is one active-set possibility in the fibre interior; on either endpoint exactly its own side is tight, and its tight subsets determine, and are determined by, the coordinate sign pattern. For example, on the upper endpoint the tight subsets contain all positive indices, no negative index, and any subset of the zeros. For a collapsed \(F\) both bounds are tight but there is just one fixed sign pattern and hence one active set. This works even for redundant inequalities: the tight set is constant on the relative interior of any face and determines that face. We have proved
\[
 s(H(G^+))-3s(Q)
    =2\left(\sum_{F:\,J(F)\ne\varnothing}(3^{|J(F)|}-1)
                     -\#\{F:F\text{ is collapsed}\}\right).
 \tag{2}
\]
In particular the whole-polytope face is counted.

## 3. Charge collapsed faces to the excess in (2)

A positive-layer stable set with \(K\) label \(i\in K\) has an arbitrary stable set of \(G[B_i]\) outside \(K\); a negative-layer one is the negative of that pattern. Label \(0\) permits every stable set of \(G-K\) in each layer. Write \(A_i=\operatorname{STAB}(G[B_i])\) in the exterior coordinate space by zero extension, and \(A_0=\operatorname{STAB}(G-K)\).

Fix a collapsed face \(F\) exposed by \(\theta t+\sum_{i\in K}\eta_i y_i+w\cdot y_{\rm out}\), and call the signs present in \(F\) its selected signs. There is at least one selected sign, and at most one for each \(i\). In a selected positive label \(i\), its exact vertex set is the maximizers of \(w\) on \(A_i\); in a selected negative label it is the minimizers, negated. This is because all the stable-set indicators are vertices on their layer, and \(\theta,\eta_i\) are constant within a signed label.

Choose \(i_*\) among selected labels with maximal \(B_{i_*}\), and replace \(w\) by its restriction to \(B_{i_*}\), setting the other exterior coefficients to zero. This does not change any selected vertex fibre: the corresponding \(B_i\) is contained in \(B_{i_*}\). Write \(M_i,m_i\) for the extrema under the restricted \(w\) on \(A_i\). Then \(M_0=M_{i_*}\) and \(m_0=m_{i_*}\), since projecting the outside stable sets onto \(B_{i_*}\) yields exactly the stable-set indicator vectors there. Put
\[
 H=(M_0-m_0)/2,\qquad
 \theta'=-(M_0+m_0)/2 .
\]
For \(i=0\) both layers attain value \(H\) under this choice. For every \(i\in K\) the two signed supports with the new coefficient \(\eta'_i\) are
\[
 \theta'+\eta'_i+M_i,\qquad -\theta'-\eta'_i-m_i.
\]
Their sum is \(M_i-m_i\le 2H\), so choose \(\eta'_i\) as follows.
* If the sum is \(2H\), balance both supports to \(H\).
* If it is strictly smaller and \(i\) was selected, put its old selected sign at \(H\), leaving the opposite below \(H\).
* Otherwise balance both below \(H\).

The resulting functional exposes a face \(F'\). It has label \(0\) on both layers, a double for each equality case in the first bullet, and exactly the old selected sign for each single-sign label that remains. In particular \(i_*\) is a double and was selected in \(F\). This includes \(H=0\), when all labels balance and \(F'=Q\).

For each \(F'\) in the image of this construction, recover \(F\) by dropping all zero-label vertices, retaining all single labels, and independently retaining the positive part, negative part, or neither of each double. Not all doubles are omitted, since \(i_*\) was selected. Each retained labelled vertex fibre is exactly the original one, as proved before the balancing. Thus for any such \(F'\) there are at most \(3^{|J(F')|}-1\) possible preimages. Fixing arbitrary choices for each face \(F\) makes the construction a map; no unique exposing vector is needed. The bound summed over \(F'\) proves nonnegativity in (2).

## 4. Consequences and comparison to prior scope

In Farber’s characterization of strongly chordal graphs, every nonempty induced subgraph has a **simple vertex**, one for which the closed neighbourhoods of the members of its own closed neighbourhood form an inclusion chain. This entails that its neighbours form a clique: if two distinct neighbours have nested closed neighbourhoods, the vertex belonging to the smaller one belongs to the larger one. At a deletion step this clique is \(K\), and the required nesting of the \(B_i\) follows by restriction outside \(K\) and taking complements. Conversely a clique attachment obeying the theorem gives a simple vertex: its closed neighbourhood \(K\cup\{v\}\) is contained in the closed neighbourhood of each neighbour. Thus reversing a simple-vertex elimination ordering gives the theorem from \(H(\varnothing)\), a segment. Strongly chordal graphs are chordal and hence perfect; in particular this also follows from greedy colouring along a perfect elimination ordering for each induced subgraph. For a perfect graph the polar of \(H(G)\) is linearly equivalent to \(H(\overline G)\). Polarity preserves \(s\) by exchanging the empty and whole faces and reversing all proper nonempty faces.

A slightly more general closure statement is immediate if needed: start with any family of perfect graphs with the face bound already proved, and close under these simple attachments and complementation. A simplicial attachment preserves perfection, since on any induced subgraph containing the new vertex one can colour the old vertices with at most the new clique number and assign a colour unused by the new vertex's clique of neighbours (which has size at most the new clique number minus one). Complementation preserves perfection by the weak perfect graph theorem and preserves the bound by polarity.

Sources:
* M. Farber, [Characterizations of strongly chordal graphs](https://doi.org/10.1016/0012-365X(83)90154-1), Discrete Mathematics 43 (1983), 173–189. The simple-vertex convention and equivalence above are explicitly restated in T. Biedl, [Strongly chordal graphs as intersection graphs of trees (Farber's proof revisited)](https://arxiv.org/pdf/2503.09440#page=4), §2.
* R. Freij, M. Henze, M. W. Schmitt and G. M. Ziegler, [Face Numbers of Centrally Symmetric Polytopes Produced from Split Graphs](https://arxiv.org/pdf/1201.5790), Proposition 2.2(iii) (perfect-graph polarity), Theorem 3.3 (Hanner/threshold) and Theorem 4.6 (exact split-graph face formula and lower bound). The strongly chordal graphs are **not** contained in the split graphs: even \(P_5\) is strongly chordal and contains the induced \(2K_2\) on vertices \(1,2,4,5\), which cannot be split. For an example beyond all fixed polytope dimensions take arbitrarily long paths, or any of the many other strongly chordal classes. The two graph classes are incomparable: the 3-sun is split but has no simple vertex. The split-graph theorem is not being recredited.
* R. Sanyal and M. Winter, [Kalai’s \(3^d\) conjecture for unconditional and locally anti-blocking polytopes](https://arxiv.org/abs/2308.02909), Theorem 4 concerns proper locally anti-blocking realizations; we do not use that hypothesis or assert that all these Hansen polytopes lack such a realization.

Targeted searches for Hansen polytope face numbers with chordal, strongly chordal, interval, tree, simplicial, or pendant vertices did not find this extension or its growth inequality. Priority remains provisional. The chain condition is used precisely where the restricted exposure must preserve all selected vertex fibres. Without it this particular charge does not apply; neither an arbitrary simplicial attachment inequality nor the perfect-graph case is claimed here.

## 5. Exact boundary and another prior class

The one-step inequality is **false for arbitrary simplicial attachments**, even between two strongly chordal split graphs. Let the old graph be the four-vertex path \(a-i-j-b\); add a vertex \(v\) adjacent exactly to its middle edge \(ij\). The new graph is the bull. For the split partition \(C=\{i,j\}\), \(S=\{a,b\}\) of the path, the only nonempty support of a partition counted by Freij–Henze–Schmitt–Ziegler Definition 4.5 is \(\{a,i,j,b\}\): a selected clique vertex must have a selected adjacent leaf, and that leaf must have a selected nonadjacent clique vertex, forcing both matched pairs. In the bull take \(C=\{i,j,v\}\), \(S=\{a,b\}\); \(v\) has no leaf neighbour, so cannot be selected, and the same count \(2^4=16\) applies. Thus their Theorem 4.6 gives
\[
 s(H(P_4))=3^5+16=259,\qquad
 s(H(\mathrm{bull}))=3^6+16=745<777=3s(H(P_4)).
\]
Here \(B_i=\{b\}\) and \(B_j=\{a\}\) are incomparable. The conjecture holds for both graphs and the new graph still has a different simple-vertex deletion ordering.

A related later result is Jeremy Parker's [October 2026 formalization of all cograph Hansen bounds](https://github.com/jeremypparker/mahler-hansen-cograph), including \(s(H(G))\ge3^d\), plus Mahler volume and flag bounds not treated here. Our class contains arbitrarily long paths \(P_m\) for \(m\ge5\); they are neither split nor cographs, since they contain induced \(2K_2\) and \(P_4\), respectively. Conversely even \(C_4\) is a cograph and not chordal, so the two graph classes before dualization are not comparable.
