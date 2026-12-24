# Explicit singly exponential-in-a-polynomial witnesses for the sharp block-dimension gap

**Research draft, 19 December 2026.** [Trotter–Walczak–Wang, *Dimension and cut vertices: an application of Ramsey theory*, 2015 preprint / 2018 chapter, Theorem 1 and §6 pp. 8–9](https://trotter.math.gatech.edu/papers/145-Dimension_and_cut_vertices.pdf#page=8) prove that a poset all of whose blocks have dimension at most \(d\) has dimension at most \(d+2\), with equality attainable. Their general sharpness proof in §5 uses the Product Ramsey Theorem on large product grids; their closing comments explicitly challenge the reader to construct examples of modest size instead. Here is a direct lower construction on
\[
 4\big((2d)^r+2\big),\qquad
 r=\left\lceil 2d\log(d(d+1)+1)\right\rceil,
 \tag{1}
\]
elements, hence \(\exp(O(d(\log d)^2))\), for each \(d\ge2\). The existing \(d+2\) upper bound and qualitative sharpness are not claimed as new. This treats the cut-vertex challenge, not the other two construction challenges in their final paragraph.

Recall that a realizer of a poset is a family of linear extensions whose intersection is the given order; its least size is the dimension. The standard example \(S_d\) has elements \(a_1,\ldots,a_d,b_1,\ldots,b_d\), where \(a_i<b_j\) exactly for \(i\ne j\), with the two sets antichains. Its dimension is \(d\).

## 1. A small vertex-colored base forcing a monochromatic standard example

Let \(C\) be the \(r\)-fold lexicographic power of \(S_d\): two distinct words are compared by their first different letters, using the order in \(S_d\), and are incomparable if those letters are incomparable. Its dimension is \(d\). Indeed, take a fixed \(d\)-realizer of \(S_d\) and use the lexicographic linear extensions of words in each of these \(d\) orders, using the same chosen order at every coordinate. The intersection condition is decided at the first differing coordinate, and one representative from each first-letter fiber forms \(S_d\).

If a set \(V\) of leaves in the \(2d\)-ary word tree contains no induced \(S_d\) in \(C\), then at every prefix at most \(2d-1\) children can have descendants in \(V\): taking one descendant from each of all \(2d\) children would form precisely the standard example by the first-difference definition. Thus \(|V|\le(2d-1)^r\). In particular, with \(q=d(d+1)\), every \(q\)-coloring of \(C\) has a monochromatic induced \(S_d\), because \(q(2d-1)^r<(2d)^r\) by (1). This is only a leaf count, not a Ramsey-number estimate.

## 2. Two colors prohibited at every monochromatic obstruction

Adjoin a global least element \(0\) and greatest element \(1\) to \(C\), obtaining \(C^+\), without changing its dimension. At every \(w\in C^+\) attach a copy of the four-element diamond with relations
\[
 x_w<w<z_w,\qquad x_w<y_w<z_w,\qquad w\parallel y_w ,
\]
using three new vertices and sharing exactly \(w\) with the base. As in the original construction, the ambient poset \(P\) is the transitive closure. Its cover graph comprises the base cover graph with each diamond attached at that single vertex: a directed path cannot leave one attached subgraph and return to it except by revisiting the attachment, and likewise cannot provide a new path between base vertices by entering and leaving the same diamond. Thus the original cover edges survive, no additional cover edges occur, and every block is in a diamond or the base. Its inherited order has dimension at most \(d\). The element count is (1).

Suppose there were a realizer \(L_1,\dots,L_{d+1}\) of \(P\), repeating extensions if necessary. For each interior base point \(w\in C\), \(y_w\) is incomparable to every element of any other diamond (every path to outside its own diamond must go through its incomparable attachment \(w\)). Choose an index \(\alpha(w)\) with \(y_w<_{L_{\alpha(w)}}x_0\) and one \(\beta(w)\) with \(z_1<_{L_{\beta(w)}}y_w\). Since \(x_0<0<1<z_1\), these two indices are distinct. Their ordered pair is therefore a \(q=d(d+1)\)-coloring of \(C\).

Take a monochromatic induced \(S_d\), labeling its vertices \(a_i,b_i\), with common pair of colors \((\alpha,\beta)\). In \(P\), \(x_{a_i}\parallel z_{b_i}\): a path from the former to the latter would force \(a_i\le b_i\), and there is no reverse comparison since \(z_{b_i}\) is maximal. Conversely \(x_{a_i}<z_{b_j}\) whenever \(i\ne j\). Hence the \(d\) incomparable pairs \((x_{a_i},z_{b_i})\) need \(d\) different reversal colors (two would give a 2-cycle in a linear extension). But none can use \(\alpha\) or \(\beta\): in those extensions respectively
\[
 \begin{split}
 x_{a_i}&< y_{a_i}<_{L_\alpha}x_0<z_{b_i},\\
 x_{a_i}&<z_1<_{L_\beta}y_{b_i}<z_{b_i}.
 \end{split}
\]
Only \(d-1\) colors remain, a contradiction. So \(\dim P\ge d+2\), with equality by the original theorem.

The modification to the original qualitative proof is the use of common extreme diamonds to prohibit two colors at each vertex and a lexicographic leaf count to synchronize the two prohibitions. No product Ramsey theorem is needed. The 1977 tree-cover example for \(d=1\) and the already-small outerplanar \(d=2\) example in the cited chapter remain prior; (1) is one uniform general bound, not an optimal size claim.
