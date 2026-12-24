# The improved quartic Gorenstein coefficient holds at every sufficiently large codimension

In the [counterexample to the Ilardi–Cerminara–Gondim–Zappalà constant \(6\)](ilardi-cerminara-gondim-zappala-quadratic-gorenstein-quartic-constant.md), the upper bound can be strengthened from a subsequence to
\[
 \limsup_{r\to\infty}\frac{\nu_K(r)}{r^{2/3}}
 \ \le\ (1-\delta_*)\left(\frac{6}{1-3\delta_*}\right)^{2/3}
 \ <\ 5.489
\]
over every infinite field. The positive root \(\delta_*\in(0,1/4)\) is as in that proof. There is still no assertion that this upper coefficient is optimal or is a limit.

Fix \(D\ge4\) and a real \(\delta\) strictly between \(\delta_*\) and \(1/4\). Take color sizes \(n_i=n\) except for one color of size \(n+1\), put \(m=\sum_i n_i=Dn+1\), and allow the pair relation counts to be any integers
\[
                         c_{ij}=\delta n_i n_j+O(n)
\]
with a fixed uniform implied constant (our choices below have this property). The local witnesses and their open conditions hold in these dimensions for every sufficiently large \(n\), as follows.

For a fixed triple, reserve in each color two disjoint blocks of size \(\lfloor a n_i\rfloor\) with \(\sqrt\delta<a<1/2\), one block for each neighboring color, and regard the remaining vertices as buffers. In each pair, forbid an arbitrary set of \(c_{ij}\) pairs inside the product of its reserved blocks. The rectangle capacity \(a^2 n_i n_j+O(n)\) exceeds \(c_{ij}\) for all large \(n\). As before, no triple contains two forbidden pairs, every allowed face extends by buffers, and facets through each fixed face are connected by ridge moves using the buffers. The rank, edge-contraction and linear-module-presentation conditions in the original triple argument therefore persist with unequal sizes; in particular the top dimension of this triple is exactly
\[
                    n_i n_j n_k-c_{ij} n_k-c_{ik} n_j-c_{jk} n_i .
\]
For a fixed four-color set use the original clique-free witness with a spare margin: choose \(\delta'\) strictly between \(\delta_*\) and \(\delta\) and \(q\) with \(\max(1-q,q^2)(1-\delta')^2\le\delta'\). Declare sizes by flooring the required fractions of the respective \(n_i\) (and then fractions of designated subsets). The missing count in every pair is at most \(\delta' n_i n_j+O(n)\), which can be padded to \(c_{ij}\) because \(\delta'<\delta\). This still destroys all four-color cliques. The same finite intersection of nonempty opens and the same global mixed-module transfer proof now give a quadratic quartic Gorenstein idealization with
\[
 \begin{split}
 r&=m+\sum_{i<j<k}n_i n_j n_k-\sum_{i<j} c_{ij}(m-n_i-n_j),\\
 h_2&=2\sum_{i<j}(n_i n_j-c_{ij}).
 \end{split}                                                            \tag{2}
\]
The transfer proof only uses the ontoness and local linear presentation already verified, not equality of any color sizes.

To achieve an arbitrary sufficiently large integer \(r\), put \(C=(1-3\delta)\binom D3>0\) and take the integer \(n\) nearest \((r/C)^{1/3}\). Start from \(c_{ij}^{(0)}\) nearest \(\delta n_i n_j\) and let \(r^{(0)}\) be the resulting first line of (2). Since \(r^{(0)}=C n^3+O_D(n^2)\), the difference \(r^{(0)}-r=O_D(n^2)\). Pick a pair involving the enlarged color and another pair not involving it. Their respective coefficients \(m-n_i-n_j\) are the consecutive integers \(A=(D-2)n\) and \(A+1\). Choose \(y\) with \(|y|\le A/2\) and \(y\equiv r^{(0)}-r\pmod A\), and let
\[
              x=\bigl[r^{(0)}-r-(A+1)y\bigr]/A .
\]
Both \(x,y=O_D(n)\). Increase the two chosen relation counts by \(x,y\), respectively, with either change allowed to be negative. They remain valid integers in the required ranges, and (2) gives the exact desired codimension. The resulting middle entry satisfies
\[
 h_2=2(1-\delta)\binom D2 n^2+O_D(n),\qquad
 r=(1-3\delta)\binom D3 n^3+O_D(n^2).
\]
Thus every sufficiently large \(r\) achieves the same upper coefficient as in the original fixed-\(D,\delta\) sequence. Sending \(D\to\infty\) and \(\delta\downarrow\delta_*\) gives the displayed upper limit bound. This supplement uses the same conjecture and construction, not a separate problem claim.
