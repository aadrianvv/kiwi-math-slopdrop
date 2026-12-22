# Eggleston's three-dimensional Valentine-convex sum question: the sharp bound is six

**Theorem.** Two full-dimensional compact 3-convex sets \(E,F\subset\mathbb R^3\), each star-shaped and a finite union of rational polytopes, can have a Minkowski sum \(E+F\) that is not 5-convex. Six is the sharp universal bound in every dimension \(d\ge3\), whereas the sharp upper bound for compact sets in the plane is five.

Here \(m\)-convex means that among every \(m\) distinct points there are two whose entire joining segment remains in the set. [Eggleston, *Vector sums of Valentine convex sets*, Math. Proc. Cambridge Philos. Soc. 92 (1982), 17–19](https://doi.org/10.1017/S0305004100059636) proves the planar bound, records that it fails in dimension four, and explicitly asks whether it holds in dimension three. [Croft–Falconer–Guy, A38, printed p. 47](https://dokumen.pub/unsolved-problems-in-geometry-unsolved-problems-in-intuitive-mathematics-1nbsped-9781461269625-9781461209638.html) repeats this three-dimensional open case. Here the literal question about a sum of **two possibly different sets** has a negative answer. No claim concerns Eggleston's separate 4-convexity question for the self-sum of a connected 3-convex set in dimension three. The construction adapts the near-apex cut used in the [separate dimension-three intersection proof](calvert-valentine-three-dimensional-intersection.md), but uses different ambient polytopes with certified common supporting normals and distinct edge directions, which is essential to rule out alternative decompositions in the sum.

## 1. Two rational polytopes and an exact common-support table

Take \(P=\operatorname{conv}\{p_j,p_i,p_a,p_b,p_c\}\), \(Q=\operatorname{conv}\{q_j,q_i,q_a,q_b,q_c\}\) with
\[
\begin{array}{c|r@{\quad}r}
v&p_v&q_v\\ \hline
j&(0,0,10)&(0,0,0)\\
i&(19,0,-10)&(15877,153,-17160)\\
a&(10,0,0)&(13263,216,-14188)\\
b&(-5,10,0)&(-4477,8662,-8891)\\
c&(-5,-10,0)&(-4426,-8252,-8718)
\end{array}
\]
Full dimension for \(P\) follows from the base triangle and \(p_j\), and for \(Q\) from \(\det(q_i,q_a,q_b)=-39509101703\). Color the pairs by the complementary cycles red \(j-i-b-c-a-j\), blue \(j-b-a-i-c-j\). For all blue pairs and for the three red pairs \(ib,bc,ca\), the following table verifies that the **same linear functional** exposes exactly that edge as its minimum in both polytopes. At each pair \(e=vw\), \(u_e\) is a signed primitive cross product of \(p_w-p_v,q_w-q_v\). In particular the two edge directions are nonparallel and nonzero. The last two columns are minima over the three other vertices, obtained by direct integer dot products.
\[
\begin{array}{c|r|r|r}
e & u_e & \min_{\ell\notin e}u_e\cdot(p_\ell-p_v)&
  \min_{\ell\notin e}u_e\cdot(q_\ell-q_v)\\\hline
ib&(-600,-1271,-169)&3710&986059\\
bc&(173,0,-51)&355&321080\\
ca&(-5470,8205,-4987)&640&5869\\
jb&(458,-63,-292)&1260&1038424\\
ba&(-10594,-15891,-10142)&4520&45982\\
ai&(-630,608,-567)&630&179766\\
ic&(185,211,655)&4220&1476363\\
cj&(466,67,-300)&1340&1161372
\end{array}                                                       \tag{1}
\]
Write \(g=(-200,0,-187)\), \(H(x)=10-x_3\) and \(G(x)=g\cdot(x-p_j)\). Their relevant sign data are
\[
 (G(p_j),G(p_i),G(p_a),G(p_b),G(p_c))=(0,-60,-130,2870,2870),\qquad
 (g\cdot q_j,g\cdot q_i,g\cdot q_a,g\cdot q_b,g\cdot q_c)
   =(0,33520,556,2558017,2515466).                                 \tag{2}
\]
All \(q_v\) except \(q_j=0\) have strictly negative height. All \(p_v\) except \(p_j\) have \(H\ge10\).

## 2. Notching the polytopes without producing an invisible triple

For a specified exposed ordered edge \([v,w]\) of a polytope \(K\), let \(D\) be its nonnegative affine support deficit (use the corresponding \(u_e\) in (1)), zero exactly on that segment. Let \(L\) be affine, with value \(1\) at \(v\) and \(-1\) at \(w\). Retain the union of the branches
\[
  \{D+\epsilon L\ge\epsilon/2\}\ \cup\
  \{D-\epsilon L\ge\epsilon/2\}.                                  \tag{3}
\]
For all sufficiently small \(\epsilon>0\) this deletes the midpoint and keeps all vertices. A retained point which fails the minus branch has \(L>0\) and \(D<\epsilon(1/2+L)\); by compactness, these points are uniformly arbitrarily close to the closed half-edge carrying label \(v\) as \(\epsilon\downarrow0\). Failure of the plus branch is similarly confined near the half-edge carrying label \(w\). For any finite family of exposed edges, a retained point that fails branches of different notches must receive consistent labels: differently labeled half-edges of distinct edges are disjoint compact sets, and a point in (3) cannot fail both branches for a single edge. A pair that is invisible on account of one notch must fail opposite branches, and hence receives the two endpoint labels of that notch. Indeed a shared branch is a convex halfspace. These observations apply to all retained points, not just vertices.

Define \(F_0\subset Q\) using (3) for its five blue edges. Its invisibility graph maps to the blue cycle by the labels above, completing arbitrary unassigned labels and pinning the five vertices. Thus \(F_0\) is 3-convex. Define \(E\subset P\) using (3) on \(ib,bc,ca\) and also remove the relative open cap \(\{H<1,\ G<0\}\). The five vertices remain. The only possible cap-blocked pair must have one endpoint with \(H<1\) (and then \(G\ge0\), since it was retained) and another with \(H\ge1,\ G<0\). Otherwise the whole segment lies in \(\{H\ge1\}\) or in \(\{G\ge0\}\), by affinity. The near endpoint cannot already have a notch label, because all three red notched edges have \(H\ge10\). Give it label \(j\). Any retained point with \(G<0\) that fails a red notch branch must be near the \(i\) half-edge of \(ib\) or the \(a\) half-edge of \(ca\): the other half-edges and the whole edge \(bc\) have strictly positive \(G\) including their midpoints, by (2). Therefore its label is \(i\) or \(a\); give unlabeled points in \(G<0\) label \(i\), and pin the marked vertices. Every cap-blocked pair now maps to \(ji\) or \(ja\), and every notch-blocked pair maps to its red edge. With arbitrary labels on the remaining points, the entire invisibility graph maps to the red cycle. Thus \(E\) is also 3-convex.

Each construction is a finite intersection of unions of closed halfspaces inside a polytope. The scale \(\epsilon\) can be rational, and \(L\) can be chosen rational (orthogonal longitudinal projection suffices). Every summand in the union-of-polytopes expansion contains an open ball: for \(F_0\) take a small ball about its ambient-polytope barycenter, and for \(E\) use the barycenter of the five \(p_v\), which has \(H>1,\ G>0\) and has every \(D>0\). For small \(\epsilon\) these points satisfy both branches of every ordinary notch strictly, and, for \(E\), both branches \(H\ge1\) or \(G\ge0\) of the cap strictly. In particular both sets are compact, full-dimensional, and star-shaped.

## 3. Five invisible witnesses in the Minkowski sum

Let \(F=F_0/1000\) and \(z_v=p_v+q_v/1000\), which are five distinct points of \(E+F\) (their heights are distinct). If \(e=vw\) is one of the eight rows of (1), the point \((z_v+z_w)/2\) minimizes \(u_e\) on \(P+Q/1000\). So in any decomposition \(x+y\) of that point with \(x\in E,\ y\in F\), \(x,y\) lie on the two exposed edges of their respective polytopes. By independence of the two edge directions this decomposition is unique, with both summands their individual edge midpoints. One of those midpoints has been removed in the assigned color, which rules out the decomposition.

For \(v=i,a\), take instead the point \(w_v=z_j+(z_v-z_j)/100\) on the chord from \(z_j\). Its height exceeds 9, while
\[
  G(w_v)=\tfrac1{100}\bigl(G(p_v)+g\cdot q_v/1000\bigr)<0
\]
by (2). Every \(y\in F\) has height at most zero and \(g\cdot y\ge0\). If \(w_v=x+y\) with \(x\in E\), then \(x\) has height \(>9\), hence \(H(x)<1\) and \(G(x)\ge0\) by the cap condition. This implies \(G(w_v)=G(x)+g\cdot y\ge0\), a contradiction. Thus all ten chords among the \(z_v\) are invisible.

Finally, given any six candidate points in the sum of two 3-convex sets, choose a decomposition of each. If every pair's sum chord is invisible, color that pair by a factor whose chord between the chosen summands is absent; such a factor exists, since two fully present factor chords sum parameterwise to the desired chord. In any two-coloring of \(K_6\), three edges at a fixed vertex have one color, and their endpoints contain an edge of that color (forming a triangle with the vertex), or all three opposite edges have the other color. In either case pairwise invisible summands in a monochromatic triangle are necessarily distinct, contradicting 3-convexity. This gives the dimension-free bound six. Taking products of \(E,F\) with an interval cube preserves 3-convexity and the five-point obstruction in higher dimensions.
