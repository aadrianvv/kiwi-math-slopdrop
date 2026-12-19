# Eggleston's three-dimensional Valentine-convex sum problem: the sharp bound is six

**Theorem.** There are full-dimensional compact star-shaped polyhedral sets \(E,F\subset\mathbb R^3\) which are each \(3\)-convex, but \(E+F\) is not \(5\)-convex. Thus the dimension-free universal bound \(6\) for the sum of two \(3\)-convex sets is sharp in every dimension \(d\ge3\).

A set is \(m\)-convex if among any \(m\) distinct points some two have their entire connecting segment in the set. This answers the two-summand question posed by [Eggleston, *Vector sums of Valentine convex sets*, 1982, abstract and pp. 17–19](https://doi.org/10.1017/S0305004100059636) and repeated by [Croft–Falconer–Guy, A38, printed p. 47](https://link.springer.com/book/10.1007/978-1-4612-0963-8). Eggleston proved the bound five in the plane and gave four-dimensional counterexamples. His separate comparison with bound four for connected planar **self**-sums is not addressed here. The earlier intersection counterexample in this project supplies the local notch method, but a sum also requires controlling the alternative decompositions of its proposed missing points.

## 1. Two integer polytopes and their common support certificates

Use the following two convex hulls \(P=\operatorname{conv}\{j,i,a,b,c\}\), \(\widetilde P=\operatorname{conv}\{\tilde j,\tilde i,\tilde a,\tilde b,\tilde c\}\). A tilde on a vertex label designates the second column.
\[
\begin{array}{c|r r r|r r r}
 &\multicolumn{3}{c|}{P}&\multicolumn{3}{c}{\widetilde P}\\
j&0&0&200000&-70&230&199755\\
i&279972&79992&-200000&280092&79742&-200270\\
a&200000&0&0&200000&0&0\\
b&-100000&200000&0&-100000&200000&0\\
c&-100000&-200000&0&-99870&-200050&-300
\end{array}
\]
They are full dimensional: in the first column \(a,b,c\) span the horizontal plane and \(j\) lies above it; in the second, the face normal of \(\tilde j,\tilde a,\tilde b\) below evaluates strictly lower at \(\tilde c\). The named points are vertices, for example by the exposed edges below.

For each listed edge \(pq\), the normal \(n_e\) exposes exactly \(pq\) in \(P\) and \(\tilde p\tilde q\) in \(\widetilde P\). The last two columns give minimum strictly positive deficits over the other three vertices; the endpoint deficits are zero in both bodies. The directions of the two edges are nonparallel except for \(ab\), where the segments are identical.
\[
\begin{array}{c|rrr|r|r}
e&\multicolumn{3}{c|}{n_e}&
 \min_{v\notin e}n_e\cdot(p-v)&
 \min_{v\notin e}n_e\cdot(\tilde p-\tilde v)\\
jb&2&7&6&800000&800000\\
jc&-90&-91&136&36400000&36352050\\
ia&1789946&60189&739801&210029000000&210321703995\\
ib&-439946&1964811&-2014801&524946000000&524946000000\\
ic&-790006&-234979&-1829862&93991600000&94449606770\\
ac&60&-90&41&3800000&3834945\\
bc&-30&0&-13&5600000&5594715\\
ab&40000&60000&39993&200000&198285
\end{array}
\]
These data can be verified just by dot products and nonzero cross products of the edge differences.

For the special near-\(j\) cut, put \(G=(15182179218375,22770870788943,15179901859472)\), \(G_P(x)=G\cdot(j-x)\), and \(G_{\widetilde P}(y)=G\cdot(\tilde j-y)\). In label order \(j,i,a,b,c\) their vertex values are
\[
\begin{aligned}
 &(0,-111832487213956,-455471780600000,\ 24135943300000,\ 9108372451520500000),\\
 &(0,\ 8313068986474234,\ 0,\ 479607723900000,\ 9112546754100000000).
\end{aligned}
\]
In particular \(G_{\widetilde P}\ge0\) on the entire second polytope. The two apices are also the unique respective highest points in the ordinary vertical coordinate.

## 2. Small cuts and the full \(3\)-convexity check

Partition the ten label pairs into the complementary cycles
\[
     \text{red: }j-i-c-b-a-j,\qquad
     \text{blue: }j-b-i-a-c-j .
\]
In \(P\) use shallow cuts at its red exposed edges \(ic,cb,ab\) and a single near-\(j\) cut for the other two red pairs. In \(\widetilde P\) use shallow cuts at all five blue edges. Here is the precise rule. Normalize the pertinent exposed-edge deficit \(d_e\) by its positive minimum at the three off-edge vertices, so it is zero on the edge and at least one at every off-edge vertex. Let
\[
 s_e(x)=\frac{\langle x-p,q-p\rangle}{|q-p|^2}-t_e,\qquad
 O_e=\{x:d_e(x)<\epsilon(\omega-|s_e(x)|)_+\}
\]
relative to its polytope, with a common \(\omega=1/1000\) and sufficiently small positive rational \(\epsilon\). Use \(t_e=1/2\) except \(t_{ab}=49/50\) ordered \(a\to b\) in \(P\). The remaining red cut is
\[
 H(x)=200000-x_3,\qquad O_j=\{x\in P:0<H(x)<10000,\ G_P(x)<0\}.
\]
Write \(E=P\setminus(O_j\cup\bigcup_{\rm red\ exposed}O_e)\) and \(F=\widetilde P\setminus\bigcup_{\rm blue}O_e\). All ten vertices are kept. Each removed set is a relative open intersection of affine halfspaces: for an ordinary notch, \(d_e\pm\epsilon s_e<\epsilon\omega\) is equivalent to the displayed condition since \(d_e\ge0\). Thus the retained sets are compact finite unions of polytopes.

An ordinary notch can block a segment of retained endpoints \(x,y\) only if both \(d_e(x),d_e(y)=O(\epsilon)\) and their longitudinal \(s_e\)'s have strictly opposite signs. The latter follows since \((\omega-|s|)_+\) is convex on either closed halfline, whereas \(d_e\) is affine. Indeed if it blocks at \((1-u)x+uy\) for \(0<u<1\), the endpoint bound at \(x\) and the \(1\)-Lipschitz profile imply
\[
 d_e(y)<\epsilon[(\omega-|s_e(x)|)_+ + |s_e(y)-s_e(x)|]=O(\epsilon),
\]
and exchange \(x,y\). The constants are uniform on the fixed polytopes. By representing a point with small deficit as a convex combination of vertices, its weight outside the edge is \(O(\epsilon)\), so it is \(O(\epsilon)\) from the edge. For a point incident to two different blocking edges, their sum of deficits shows the edges intersect at a vertex and that the point is \(O(\epsilon)\) from that vertex. Its longitudinal sign for each edge then equals that vertex's sign, as the notch centers are strictly interior to their respective edges.

Suppose a triple is blocked solely by ordinary notches from one of the displayed colors. Label the three pairs by blocking edges. If all labels coincide, their two signs cannot separate all three pairs. If two labels are one edge and the third is different, the latter pair has its two points close to the same shared vertex, hence of the same longitudinal sign. If all labels differ, sign separation forces the three shared vertices to be distinct, making a triangle from the blocking edges. Neither color has such a triangle. This proves \(3\)-convexity of \(F\) and deals with the all-ordinary case for \(E\).

For \(E\), any \(O_j\)-blocked segment must have one endpoint with \(H<10000\), the other with \(H\ge10000\) and \(G_P<0\): two points on one side of the height cutoff cannot cause blocking, since retained points on the near side have \(G_P\ge0\), including \(j\). The near endpoint has weight \(>19/20\) at \(j\) in every convex representation, since all other vertices have \(H\ge200000\). It cannot be incident to an ordinary red blocking edge, none of which contains \(j\). In a proposed blocked triple, exactly one \(O_j\)-label is therefore impossible, as is three (the two height classes are opposite). Exactly two would share the near endpoint; the remaining pair would have \(G_P<0\) at both endpoints. But the centers of the three ordinary red notches are in \(G_P>0\), directly from the displayed values (including at parameter \(49/50\) on \(ab\)). On each edge the part where \(G_P\le o(1)\), if nonempty, is consequently on one longitudinal side a positive distance from its center. The edge-nearness of both endpoints of any ordinary blocked pair with \(G_P<0\) would give them this same sign for sufficiently small \(\epsilon\), a contradiction. This proves \(3\)-convexity of \(E\).

The sets have interior and are star-shaped. For \(F\) choose any strictly interior point of its original polytope. For \(E\) choose an interior point with \(H>10000,G_P>0\), for instance sufficiently close to \(c\). Each chosen point has a positive fixed lower bound on the ordinary-edge deficits, so such notches cannot block any of its segments when \(\epsilon\) is small. A segment from the \(E\)-center stays wholly beyond the height cutoff if its other endpoint does; otherwise the two endpoint \(G_P\)'s are nonnegative. It cannot hit \(O_j\) either. Small open neighborhoods of the chosen centers are also uncut. All arguments use only finitely many strict margins, so one sufficiently small rational \(\epsilon>0\) works throughout.

## 3. Five mutually invisible sums

Use \(\sigma=10^{-6}\) and the five distinct points \(v_p=p+\sigma\tilde p\) of \(E+\sigma F\).

* On any of the seven common-support nonparallel pairs \(pq\), let \(y=(1-t_e)v_p+t_e v_q\), using the notch parameter in the component of that pair's color. Any decomposition \(y=x+\sigma\tilde x\) with \(x\in E,\tilde x\in F\) must attain the maximum of \(n_e\) in both polytopes separately. Thus its components lie on their two respective exposed edges. Since the edge vectors are nonparallel, the unique component parameters are both \(t_e\), and the chosen notch forbids this decomposition.
* For \(ab\) use the analogous sum point at \(t=49/50\). Both component faces are the identical segment \(ab\). Its first component parameter must belong to \([t(1+\sigma)-\sigma,t(1+\sigma)]\), entirely within \(|s_{ab}|<\omega\). Its deficit is zero, so it is removed.
* For \(jp\) with \(p=i,a\), take a point \(y=(1-u)v_j+uv_p\) with sufficiently small \(u>0\). The height deficit from the maximal sum height is \(<10000\), and it is a sum of the two nonnegative deficits in any decomposition \(y=x+\sigma\tilde x\). Thus \(H(x)<10000\), forcing \(G_P(x)\ge0\) for \(x\in E\), also when \(H(x)=0\) (then \(x=j\)). The second component has \(G_{\widetilde P}(\tilde x)\ge0\) on the whole polytope. But
\[
  G\cdot(v_j-y)
   =u\big(G_P(p)+\sigma G_{\widetilde P}(\tilde p)\big)<0
\]
by the integer values above. This is inconsistent with any such decomposition.

These cases cover all ten pairs. Finally for any two \(3\)-convex sets, if six sums had no visible pair choose one representation of each sum and color each failed pair by a component in which its segment is not contained. Some component must fail because otherwise the same-parameter sum of the two segments is present. Every two-coloring of the complete graph on six vertices has a monochromatic triangle (use three same-color edges from a vertex); that would contradict \(3\)-convexity of the corresponding component. Thus the sharp bound is six. Products with a convex cube preserve \(3\)-convexity and the sum obstruction, giving every higher dimension too.