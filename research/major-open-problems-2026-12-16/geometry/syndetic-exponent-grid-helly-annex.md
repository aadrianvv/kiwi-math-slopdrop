# Annex: the dimension-three threshold for grids with bounded exponent gaps

Status: complete research annex, independently proof-checked here; literature screening is preliminary. It uses the exponential-grid slab-cover manuscript. The negative construction is separate from multiplicative-semigroup rank.

Call \(B\subset\mathbb N_0\) \(L\)-syndetic if every interval of \(L\) consecutive nonnegative integers meets \(B\); put \(a^B=\{a^b:b\in B\}\).

**Theorem.** For \(1\le d\le3\), \(a>1\), and any syndetic \(B_1,\dots,B_d\), the grid \(S=\prod_i a^{B_i}\) satisfies \(c(S,k)\asymp_{a,d,L}(k+1)^{1-1/d}\) (take a common syndeticity bound \(L\)). In contrast, there exists one 2-syndetic \(B\) for which \(h((a^B)^4)=\infty\), for every \(a>1\). More generally in dimension \(2s\), \(s\ge2\), the counterexample can have a set \(B\) missing at most one integer in every length-\(s\) interval.

## 1. Planar upper bound requiring just one syndetic coordinate

Let \(S=a^A\times a^B\), where \(A\subset\mathbb N_0\) is arbitrary and \(B\) is \(L\)-syndetic. Let \(P\) be a grid-vertex polytope with \(k\) nonvertex grid points and choose an integer \(t\ge1\). A vertical column \(x\in a^A\) having at least \(t\) nonvertex grid points is counted at most \(k/t\) times in total (one per column), and contains at most two vertices. In any remaining column that contains a vertex, the vertical fiber of \(P\) has upper/lower endpoint ratio at most \(a^{Lt}\). Indeed, if the logarithmic endpoint gap were greater than \(Lt\), then \(t\) disjoint length-\(L\) integer intervals would fit strictly inside that log interval (start at one over the floor of its lower endpoint), giving \(t\) distinct strict-interior fiber points. Those are nonvertices of \(P\). The lower exponent endpoint is nonnegative because \(P\subset[1,\infty)^2\).

If \(P\) is in a vertical line it has at most two vertices. Otherwise choose a vertex at each extreme \(x\), and write their chord as \(y=f(x)=mx+b\). Its value on the entire projected interval belongs to the fiber. Every vertex of a remaining column thus lies in the band
\[
 a^{-Lt} f(x)\le y\le a^{Lt} f(x).
\]
Cover the grid points in this band, on the projected \(x\)-interval, by \(O_a(Lt+1)\) ordinary lines of type \(y=\mathrm{constant}\), \(x=\mathrm{constant}\) or \(y=cx\):
- \(m,b\ge0\): if \(mx\ge b\), compare \(f(x)/x\) to \(m\) within a factor two; otherwise compare \(f(x)\) to \(b\) within a factor two. Handle the horizontal case by \(f=b\).
- \(m>0,b<0\): the positive root is \(x_0=-b/m\); when \(x\ge2x_0\), compare \(f(x)/x\) to \(m\) within factor two, while \(x_0<x<2x_0\) spans only \(O_a(1)\) integer exponent levels in \(x\).
- \(m<0\): positivity implies \(b>0\). For \(x\le b/(2|m|)\) compare \(f(x)\) to \(b\) within a factor two; the remaining \(x\)'s lie in a factor-two interval.

Here \(y\) and \(y/x\) are integer powers, so a factor \(2a^{2Lt}\) band has \(O_a(Lt+1)\) relevant levels. Each line contains at most two vertices. Overall the vertex bound is \(O_{a,L}(t+1+k/t)\); take \(t=\lceil\sqrt{k+1}\rceil\).

## 2. Three dimensions and the sharp exponent

The common-base slab cover (companion §§1–2) still works for a product of syndetic exponent sets: set \(M=\lfloor k^{1/d}\rfloor\) and increase the inverse-matrix threshold \(r=M+r_0\) to \(r=L(M+1)+r_0\). In the high-gap branch use \(w=\mathbf1\) first. Its positive inverse produces integer baseline exponents \(u_0-u_i\ge0\), whether or not they are allowed, because the resulting point is a convex combination of original points with coordinates at least one. Each coordinate has at least \(M+1\) allowed exponents in its first \(L(M+1)\) integer positions starting from that baseline. For every choice use
\(w_i=a^{\text{chosen exponent}-(u_0-u_i)}\) and \(w_0=1\).
The same inverse bound gives \((M+1)^d>k\) nonvertex points of the allowed grid. Consequently the global slab cover has \(N=O_{a,d,L}((k+1)^{1/d})\) planes.

In \(d=3\), a fixed-coordinate slice leaves two original syndetic exponent sets. A ratio slice \(x_i=a^\ell x_j\) leaves one possibly arbitrary shifted intersection of two sets and the third original syndetic set. The planar bound in §1 applies to either case. As in the companion, if \(k_H\) is the slice-hull nonvertex count then \(\sum_H k_H\le \binom42 k\), because a nonvertex of any slice hull is not an original vertex, and there is at most one slice per pair through it. Thus the \(d=3\) vertex count is \(O_{a,L}(\sqrt{N(k+N)})=O((k+1)^{2/3})\). In \(d=1\) there are at most two vertices. Apply the polytopal characterization to pass to \(c(S,k)\).

For the lower bound with all sets syndetic, there are \(\gg_{d,L}m^d\) allowed exponent tuples in \([m,2m]^d\). Pigeonhole their integer sum (only \(O_d(m)\) options): some common product level has \(\gg_{d,L}m^{d-1}\) grid points. The companion's strictly convex logarithmic-superlevel body with a generic expanding ellipsoidal cutoff preserves those boundary points and attains exactly any prescribed \(k\): the starting radius \(O_d(a^{2m})\) includes all selected points but has only \(O_{a,d}(m^d)\) grid points, so choose \(m\asymp k^{1/d}\) with a small constant. This gives the matching exponent by the same strict-body characterization.

## 3. Dense exponent counterexamples in dimension \(2s\)

Fix \(s\ge2\). Choose \(D\subset s\mathbb N_0\) as follows, and put \(B=(\mathbb N_0\setminus s\mathbb N_0)\cup D\). This misses at most one integer per length-\(s\) interval. The set of starts of \(s\) consecutive exponents in \(B\) is
\[
 C=\bigcup_{b\in D}([b-s+1,b]\cap\mathbb N_0),
\]
since every such interval includes exactly one multiple of \(s\). The two-dimensional linear image
\((x,y)\mapsto(x,ax,\ldots,a^{s-1}x,y,ay,\ldots,a^{s-1}y)\)
meets the original product grid exactly in the images of \((a^C)^2\). It is enough to produce empty polygons in this last grid.

For each \(m\ge2\), include in \(D\) two disjoint blocks of top exponents:
\[
 U+iJ,\quad V+i(J+s)\qquad(0\le i\le m),
\]
with \(J=s(2m+3)\) and \(U,V\) positive multiples of \(s\). Place the containing exponent intervals of these blocks, including the \(s-1\) preceding positions of every top, pairwise disjoint across all \(m\), with no other blocks interposed in any interval. This is possible by choosing the locations one at a time increasing. Choose the vertices
\[
 (x_i,y_i)=\bigl(a^{U-s+1+iJ},a^{V+i(J+s)}\bigr),\quad 0\le i\le m.
\]
Thus \(x_i\) is the bottom of its \(x\)-cluster and \(y_i\) the top of its \(y\)-cluster. All points lie on the graph of a strictly convex, increasing multiple of \(x^{1+s/J}\), so they are vertices and the lower boundary is the increasing chain of adjacent chords. In the bounding rectangle, every available column lies at some \(x\in[x_i,a^{s-1}x_i]\). For \(x=x_i\) the lower boundary is \(y_i\); for \(x>x_i\) within that cluster it is strictly above \(y_i\). The whole polygon is below \(y=(y_m/x_m)x\) because all vertex ratios are at most \(y_m/x_m\). In the \(i\)-th cluster this upper bound is at most \(a^{s(m-i)+s-1}y_i\). For \(i<m\) that is strictly below the bottom row \(a^{J+1}y_i\) of the next \(y\)-cluster. For \(i=m\) there is no next row in the rectangle. All earlier \(y\)-clusters are below \(y_i\). It follows that the only grid points in the polygon are the chosen vertices.

Their images yield arbitrarily large empty polytopes in dimension \(2s\), proving the claim by the Hoffman characterization. The default example \(s=2\) works in dimension four and higher (fix extra coordinates at \(a\in a^B\)). This is not a claim that the density threshold is known in general dimensions.

Priority context: compare Dillon's [2-syndetic counterexamples in the additive integer lattice](https://arxiv.org/abs/2008.06013), Theorem 1.8: its syndeticity is in ordinary value coordinates, not fixed-base logarithmic exponents, and it already fails in dimension two. The present fixed-base class instead has finite Helly numbers through dimension three. The quantitative ingredient is the companion exponential slab cover; the counterexample uses consecutive exponent-intersection encoding. Literature screening is preliminary.
