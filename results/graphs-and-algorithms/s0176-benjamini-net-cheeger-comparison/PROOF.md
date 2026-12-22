# Bounded-degree graphs with uniform expansion but arbitrarily weakly expanding nets

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

**Original target.** Benjamini, [*Coarse Geometry and Randomness* (2013), author PDF §1.8, p. 15](https://www.wisdom.weizmann.ac.il/~itai/stflouraug24.pdf#page=15), Open Problem 1.72, first asks whether \(\inf_k f(1,10,k)>0\) for the uniform lower bound on Cheeger constants of \(k\)-nets in graphs with \(h(G)>1\) and maximum degree strictly below \(10\). The answer is **no**, even on one fixed infinite connected simple graph with \(h(G)\ge1+1/73\). Its net Cheeger constants along a sequence of scales are at most \(e^{-c k}\) for some \(c>0\). The regular-tree clause has the opposite answer and is treated in the [companion proof](benjamini-regular-tree-net-cheeger-growth.md).

The geometric starting point is the differently branching pair of trees in the same source, Example 1.71 (credited there to Schramm); that example serves a weaker comparison with \(h(G)\), not the \(h(G)>1,\ \Delta(G)<10\) threshold. Indeed, in that example the entire added 8-ary tree has vertex boundary smaller than its size. The new argument inserts a periodic slow branching pattern and uses capacity splitting at the matched frontier, with a separate thin-band covering at the net scale. A focused search by the exact problem number, threshold, and example found no later proof of this assertion.

We use the definitions in Benjamini §§1.1 and 1.8: \(\partial_G S\) is the set of vertices outside \(S\) adjacent to \(S\), \(h(G)=\inf_{0<|S|<\infty}|\partial_G S|/|S|\), and a net means an inclusion-maximal \(k\)-separated vertex set, with edges for original distances at most \(2k\). The separation inequality is \(\ge k\), so covering radius \(k-1\) suffices for maximality.

## 1. Building a uniformly expanding graph

Fix an integer \(r\ge4\), and put \(n=4r\), \(m=9r+1\). The **slow tree** is an infinite rooted tree. Starting at depth zero, its numbers of children by depth are \(2,2,4\), repeated for \(3r\) blocks of three depths; vertices at depth \(m-1=9r\) have eight children, and vertices at all depths \(\ge m\) have three children. Thus there are \(8\cdot16^{3r}=8\cdot8^n\) slow vertices at depth \(m\). The **fast tree** is a separate rooted 8-ary tree of depth \(n\), with root \(c\). Attach each of its \(8^n\) leaves to its own eight slow vertices at depth \(m\), exhausting the slow level by a partition into eight-element sets. Call the resulting connected graph \(G_r\). All vertices have degree at most \(9\), including the fast leaves (one parent and eight matches) and the slow depth-\(m\) frontier (one parent, one match, three children).

Direct all tree edges toward children, and each matching edge from a fast leaf to its slow counterpart. Give weight 1 to each arrow except that each slow depth-\(m\) vertex receives weight \(1/2\) on each of its two incoming arrows. Every vertex has incoming weight at most 1. Every slow vertex on a binary branching level has outgoing weight 2; call these vertices weak. All other vertices are strong with outgoing weight at least 3, including each fast leaf and each slow vertex at depth \(m-1\), both of which have outgoing weight 4.

Given a nonempty finite \(A\subset V(G_r)\), let \(q\) be the number of strong vertices in \(A\), and \(u\) the number of weak vertices in \(A\) whose slow parent is outside \(A\) or nonexistent. The outgoing weight from \(A\) is at least \(2|A|+q\). At most \(|A|-u\) of it ends inside \(A\), because each head has incoming weight at most 1 and the \(u\) weak heads have no internal incoming arrow. Since each outside head also has capacity at most 1, \(|\partial_{G_r}A|\ge|A|+q+u\).

Each weak vertex in \(A\) can follow its slow parents within \(A\) for at most two steps before reaching a strong vertex in \(A\) or a counted weak vertex with absent parent. This follows from the \(2,2,4\) branching schedule; at the initial weak root there is no parent. Charge it to that vertex, and charge each strong vertex to itself. An anchor has at most \(1+8+8^2=73\) slow descendants within two steps, counting itself, so \(|A|\le73(q+u)\). This proves the **uniform** bound
\[
h(G_r)\ge 1+1/73 .
\]

## 2. Nets with a large set and a singleton boundary

Give each slow vertex its ordinary depth and every fast vertex height \(m\). This height function is 1-Lipschitz for graph distance. Moreover, for any slow vertex \(x\) at depth \(j\),
\[
d_{G_r}(c,x)=n+1+|m-j|.
\]
A first move from the fast tree to the slow side takes at least \(n+1\) steps and enters at depth \(m\); the height function supplies the lower bound from there. For equality, take any slow depth-\(m\) descendant of \(x\) if \(j\le m\), or its unique depth-\(m\) ancestor if \(j\ge m\), and use the \(n\)-step fast path to its matched leaf.

Take \(k=2n+4\), \(s=m-n-3\), \(a=s-k/2+1=r-3\). First put one slow depth-\(s\) center in each slow depth-\(a\) subtree. Their distances along the slow tree are at least \(2(s-a+1)=k\). Any route between two of them which uses the fast side must visit slow level \(m\) before entering and after exiting, traversing two matching edges, at cost at least \(2(m-s)+2\ge k\). Enlarge these centers to a maximal \(k\)-separated set \(S\) within the slow depths at most \(s\), using the actual full graph distance. Thus \(|S|\ge2^a\), and every slow point of depth at most \(s\) is within \(k-1\) of \(S\).

The fast root \(c\) is at distance at least \(n+1+m-s=k\) from all of \(S\), with equality for the initially chosen depth-\(s\) centers. Its ball of radius \(k-1\) contains all fast vertices and every slow depth from \(s+1\) to \(m+k-n-2=s+k+1\).

It remains to handle the band above those levels without placing any further neighbor of \(S\). Set \(L=s+2k+1\) and \(A_*=L-k/2\); from each slow depth-\(A_*\) subtree choose one outer center at depth \(L\). These centers are at distance at least \(2k+1\) from \(S\) by height, and at distance \(n+1+L-m\ge k\) from \(c\). Two outer centers are at distance at least \(2(L-A_*+1)\ge k\) along the slow tree, and passing via the fast tree costs at least \(2(L-m)+2\ge k\). The outer centers cover all slow depths \(s+k+2\le j\le L-1\) at radius \(k-1\): choose a center in a subtree reached through a common prefix of length \(\min(j,A_*)\), using a depth-\(A_*\) descendant of the point if \(j<A_*\). The distance is at most \(\max(L-j,j+L-2A_*)\le k-1\) throughout that band.

We have a \(k\)-separated set consisting of \(S\), \(c\), and the outer centers, covering all fast vertices and all slow depths below \(L\) at radius \(k-1\). Extend it to a maximal net by enumerating and greedily adding eligible vertices. New vertices have slow depth at least \(L\), and therefore distance at least \(2k+1\) from every point of \(S\). The outer centers also have this property. In the net graph the outer boundary of \(S\) is exactly \(\{c\}\). Consequently \(h((G_r)_k)\le 2^{-a}=2^{3-r}\), tending to zero for \(k=8r+4\).

## 3. Putting all scales in a single graph

Take disjoint copies of all the graphs \(G_r\), \(r\ge4\), and a disjoint infinite 4-regular tree. Join each \(G_r\) by one edge to its own distinct vertex of the 4-regular tree, using on the \(G_r\) side a slow vertex at depth \(L+1\) for the \(L\) of its construction. This increases the degrees of the two endpoints to at most 5, so the connected graph still has maximum degree at most 9. Before the joining, the Cheeger bound \(1+1/73\) holds on the disjoint union by summing the bounds for each component (the 4-regular tree has vertex Cheeger constant 2). Adding edges cannot decrease the outer vertex boundary of a fixed set.

For each \(r\), distances inside the chosen \(G_r\) are unchanged, since every excursion out of it must return to the same attachment vertex. Every vertex outside it is at distance \(>2k\) from the chosen \(S\) by the attachment depth and the height bound. The preliminary separated set constructed in that copy of \(G_r\) can therefore be extended greedily to a maximal net of the whole graph, still with \(\partial S=\{c\}\). This exhibits all the claimed net upper bounds on one fixed graph.
