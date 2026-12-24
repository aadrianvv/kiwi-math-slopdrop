# Eventual exact barbell extremizers for Kemeny's constant

Research proof, 17 December 2026. Independent checks covered both the local missing-edge improvement and the global corridor replacement.

**Theorem.** For all sufficiently large integers \(n\), every maximizer of the ordinary (non-lazy) simple random walk Kemeny constant over connected simple \(n\)-vertex graphs is a barbell: two vertex-disjoint complete graphs joined by a simple path with all other vertices internal to the path, with no additional edges. The clique orders and the number of internal path vertices are all \(n/3+o(n)\). The conclusion concerns *every* maximizer, not just existence of a maximizer of this shape. We do not give a threshold on \(n\) or make a claim about all small orders.

The input is the sharp asymptotic and its structural near-equality theorem in the companions [asymptotic maximum](kemeny-aldous-fill-asymptotic-maximum.md) and [barbell stability](kemeny-aldous-fill-barbell-stability.md). The present proof upgrades approximate cliques, and a corridor containing almost all the remaining vertices, to the exact structural extremum.

## 1. Normalization and the long-distance input

Let \(M=2|E(G)|=\sum_v d_v\), let \(R_{xy}\) denote effective resistance with all edge conductances \(1\), and write
\[
 K(G)=\frac{1}{M}\sum_{x<y}d_xd_yR_{xy}.
\]
Indeed, average the random-target identity over an independent stationary start, then symmetrize the hitting times and apply the commute identity \(H_{xy}+H_{yx}=M R_{xy}\).

Argue by contradiction along an infinite sequence of nonbarbell maximizers of order \(n\to\infty\). All statements below are on this sequence, and all comparisons using \(o(\cdot)\) are uniform over the indicated endpoint choices. The two companion theorems give \(K(G)=(1/54+o(1))n^3\) and disjoint sets \(C_1,C_2\) of sizes \(n/3+o(n)\), each missing only \(o(n^2)\) internal clique edges, and with set distance \(D=n/3+o(n)\). A shortest set-to-set path with endpoint indices \(0,D\) uses \(D-1\) vertices outside the two sets. Only \(o(n)\) exceptional vertices remain. The only possible direct edges from a set to an internal path vertex are from \(C_1\) to index \(1\) and from \(C_2\) to index \(D-1\), since otherwise the set distance would be less than \(D\). The path has no chords, and the two sets have no cross edges. It follows by edge counting that
\[
 \sum_{v\in C_i}d_v=(1/9+o(1))n^2,\qquad
 M=(2/9+o(1))n^2. \tag{1}
\]
All edges incident to an exceptional vertex contribute only \(o(n^2)\).

For clarity recall the separating-bridges argument from stability. Treat whole sets \(C_1,C_2\) as boundary indices \(0,D\) for the purpose of counting attachments. If a connected component of the exceptional induced graph has \(r'\) vertices, then its extreme attachment indices differ by at most \(r'+1\), else that component shortens the set-to-set path. Outside the union of the intervals between these indices no exceptional component bypasses the relevant corridor edge. Other than the first and last edges (which may have parallel attachments to their terminal sets in this description), every such unbypassed path edge is a bridge separating all of \(C_1\) from all of \(C_2\). The union of the bypassed edge intervals has size at most \(2\sum r'=o(n)\). Thus there are \(D-o(n)=n/3-o(n)\) distinct separating unit bridges. Every vertex at graph distance at most 2 from \(C_i\) is on the \(C_i\) side of all but at most two of these bridges: a path of length at most 2 from that vertex to \(C_i\) must traverse each bridge separating it from \(C_i\). All unit flows from that vertex to any vertex in \(C_{3-i}\) carry a unit of current on every remaining separating bridge, giving the uniform bound
\[
 R_{xy}\ge n/3-o(n)
 \quad\text{if }\operatorname{dist}(x,C_i)\le2,\ y\in C_{3-i}. \tag{2}
\]

## 2. Short missing edges near a heavy end must be added

For a missing edge \(xy\), set \(S_x=\sum_i d_i R_{xi}\) with resistances in \(G\). Write \(G'=G+xy\), and denote its resistances by \(R'_{ij}\). On the orthogonal complement of the all-ones vector, Sherman–Morrison applied to the graph Laplacian shows
\[
 R'_{ij}
 =R_{ij}-\frac{\langle e_i-e_j,L^{-1}(e_x-e_y)\rangle^2}{1+R_{xy}}.
\]
The inner product is a potential difference in the unit-current experiment from \(x\) to \(y\). By the maximum principle the two terminals give the maximum and minimum potential, so its absolute value is at most \(R_{xy}\). In particular \(R'_{ij}\ge R_{ij}-R_{xy}^2\) for every \(i,j\). The degree gains are one at \(x\) and \(y\). At the old resistances they increase the unnormalized numerator by \(S_x+S_y+R_{xy}\). For the resistance loss, the sum of products of the new degrees over unordered distinct pairs is at most \((M+2)^2/2\). Consequently
\[
 K(G')-K(G)\ge
 \frac{S_x+S_y+R_{xy}-2K(G)}{M+2}
   -\frac{M+2}{2}\,R_{xy}^2. \tag{3}
\]
When both endpoints have distance at most 2 to the same original \(C_i\), (1)–(2) imply \(S_x,S_y\ge (1/27-o(1))n^3\). Thus the first numerator in (3) is at least \(n^3/40\) for all sufficiently large \(n\), since its leading lower bound is \(n^3/27\). As \(M+2\le n^2\), every missing edge of this type with \(R_{xy}\le 1/(10\sqrt n)\) is strictly profitable: the positive term is at least \(n/40\) and the loss at most \(n/200\). Such an edge contradicts extremality.

For each original \(C_i\), throw out the \(o(n)\) vertices with at least \(|C_i|/4\) missing internal neighbors. Every pair of remaining vertices has \(\Omega(n)\) common neighbors among the retained vertices. The parallel two-edge unit-flow bound is \(R_{xy}\le 2/(\#\text{ common neighbors})\) (split the unit current uniformly over the edge-disjoint two-edge paths). Thus (3) forces every pair of remaining vertices to be adjacent. Take a maximal clique \(A_i\) containing this retained clique, independently for \(i=1,2\). Every vertex of \(A_i\) is within one edge of \(C_i\); hence these maximal cliques are disjoint and at distance \(n/3+o(n)\) from each other (lower bound \(D-2\), upper bound by the number of vertices outside both plus one). Each \(A_i\) has size \(n/3+o(n)\): it contains all but \(o(n)\) vertices of its \(C_i\), and the original path and exceptional decomposition permits only \(1+o(n)\) vertices outside \(C_1\cup C_2\) having any neighbor in \(C_i\), and none in \(C_{3-i}\).

An outside vertex \(z\notin A_i\) cannot have \(40\sqrt n\) or more neighbors in \(A_i\). Otherwise maximality gives a vertex \(y\in A_i\) nonadjacent to \(z\). The same two-edge path bound gives \(R_{zy}\le 1/(20\sqrt n)\). Since \(y\) has distance at most 1 to \(C_i\) and \(z\) at most 2, this missing edge would be profitable by (3). We have established
\[
  \max_{z\notin A_i}|N(z)\cap A_i|<40\sqrt n. \tag{4}
\]

## 3. Every vertex lies in the two cliques or the shortest corridor

Choose a shortest path \(p_0,\ldots,p_\ell\) between \(A_1,A_2\). Let \(G_0\) be the subgraph consisting only of the two complete graphs \(A_1,A_2\) and these specified path edges. Let \(r=n-|V(G_0)|=o(n)\). Denote by \(e_+\) the number of edges of \(G\) absent from this core (including edges touching any of its omitted vertices).

No path chord is possible. Only \(p_1,p_{\ell-1}\) among interior vertices can have neighbors in the corresponding cliques, with at most \(80\sqrt n\) total attachments by (4). The cliques have no cross edges. One omitted vertex is adjacent to at most three interior path vertices: its earliest and latest such neighbors have index difference at most two, by shortestness. It has at most \(80\sqrt n\) clique neighbors by (4). The omitted vertices span at most \(r(r-1)/2\) edges. Therefore
\[
 e_+=O\bigl(r^2+\sqrt n(r+1)\bigr). \tag{5}
\]

We use an elementary normalization comparison. Write \(M_0=2|E(G_0)|\); extend the degrees \(d^0\) by zero on the omitted vertices. Then \(d_i=d_i^0+\delta_i\) with \(\delta_i\ge0\), \(\Xi=\sum_i\delta_i=2e_+\), and \(M=M_0+\Xi\). Rayleigh monotonicity gives \(R^G_{ij}\le R^{G_0}_{ij}\) for old pairs, and \(R^G_{ij}\le n\) for all pairs. Expanding the degree products, the cross-increment weight is at most \(M_0\Xi\) and the quadratic increment weight at most \(\Xi^2/2\). This yields
\[
 K(G)\le \frac{M_0K(G_0)+n(M_0\Xi+\Xi^2/2)}{M_0+\Xi}
          \le K(G_0)+2n e_+. \tag{6}
\]
Moreover, if old cross-pair resistances between the two cliques are uniformly reduced by at least \(\kappa\) from those in \(G_0\), then both right sides can be reduced by \(\kappa W_1^0W_2^0/(M_0+\Xi)\), where \(W_i^0=\sum_{v\in A_i}d_v^0\).

If \(r\ge1\), form a new graph \(B\) of order \(n\) by inserting \(r\) new vertices into one path bridge of \(G_0\). Its old degrees are unchanged; old-pair resistances never decrease, and those between \(A_1\) and \(A_2\) gain exactly \(r\) by the series law. Ignoring the positive terms contributed by new vertices,
\[
 K(B)-K(G_0)
 \ge \frac{r(W_1^0 W_2^0-2K(G_0))}{M_0+2r}
 =\Omega(n^2r). \tag{7}
\]
Here \(W_i^0=(1/9+o(1))n^2\), \(M_0=(2/9+o(1))n^2\), and \(K(G_0)=O(n^3)\) by the same weighted-resistance formula and \(R\le n\). On the other hand, (5) gives \(2ne_+=o(n^2r)\) uniformly over \(1\le r=o(n)\): divide its terms by \(n^2r\) and use \(r/n=o(1)\), \(1/\sqrt n=o(1)\), \(1/r\le1\). This contradicts maximality by (6)–(7). Thus \(r=0\) for all sufficiently large terms of the sequence.

## 4. Each end has a unique path attachment

Now \(G_0\) spans all \(n\) vertices and \(e_+=O(\sqrt n)\). If there is any extra edge, the adjacent interior path vertex at at least one end, say \(p_1\), has two distinct neighbors \(a,b\) in its end clique \(A_1\). For any \(x\in A_1\), average two unit flows inside the clique, from \(x\) to \(a\) and from \(x\) to \(b\) (use the zero flow when the source equals one destination). Their average energy is at most \(2/|A_1|\), by convexity of squared current, since every distinct pair in the complete graph of order \(|A_1|\) has resistance \(2/|A_1|\). Send the half units onward via \(ap_1,bp_1\), costing \(1/2\). This yields a unit flow from \(x\) to \(p_1\) on the first-clique and attachment edges of energy at most \(1/2+2/|A_1|\).

For any \(y\in A_2\), concatenate this with the minimum-energy flow from \(p_1\) to \(y\) along the remainder of \(G_0\), whose edges are disjoint from the preceding flow. In \(G_0\) the unique attachment edge \(p_0p_1\) and the remaining corridor are in series with the first clique; all unit \(x\)-to-\(y\) flows traverse that first edge, and the portion from \(p_1\) to \(y\) costs at least the minimum energy on the remainder. Thus the constructed flow improves on \(R^{G_0}_{xy}\) by at least \(1-(1/2+2/|A_1|)\ge 1/3\), uniformly in \(x,y\), for large \(n\). The sharpened form of (6) now gives
\[
 K(G)\le K(G_0)+O(n^{3/2})-\frac{W_1^0W_2^0}{3(M_0+\Xi)}
        <K(G_0),
\]
since the last term is \(\Theta(n^2)\). This contradicts maximality since \(G_0\) is now itself an \(n\)-vertex competitor. The other end is identical. Hence \(G=G_0\) on all sufficiently large terms of the assumed nonbarbell sequence, a contradiction.

## Scope and prior comparison

- Aldous and Fill, [*Reversible Markov Chains and Random Walks on Graphs*, Chapter 6, Open Problem 6.13](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=216), asked to determine the sharp asymptotics of the maximum of the random-target (Kemeny) constant and of relaxation time. The asymptotic Kemeny question is answered in the first companion. This note gives a stronger eventual exact shape theorem; it does not re-claim the known relaxation-time result.
- Breen et al., [*Computing Kemeny's constant for a barbell graph*](https://journals.uwyo.edu/index.php/ela/article/download/5175/4941/5239), compute the barbell family. Hu et al., [*Extremal polygonal chains with respect to the Kemeny's constant*](https://www.sciencedirect.com/science/article/abs/pii/S0166218X26004816), explicitly attribute the barbell maximizer conjecture among connected graphs to Breen et al.; their object is a restricted polygonal-chain class. Our result proves the shape claim for every sufficiently large order, with no assumption that the competing graph is a polygonal chain or already a barbell.
- [Faught, Kempton, and Knudson, *A 1-separation formula for the graph Kemeny constant and Braess edges*](https://arxiv.org/abs/2108.01061) study exact evaluation and optimization within the barbell family. The comparison here to nonbarbell graphs is a logically distinct claim. The proof does not choose the exact integer parameters within the winning family.
