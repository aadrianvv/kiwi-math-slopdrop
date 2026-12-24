# A forced four-colour ring in a layered plane triangulation

Holroyd and Leng's [BCC16.10 / DM323, posed in 1997](https://maths.qmul.ac.uk/~pjc/bcc/allprobs.pdf#page=33) asks for a proper four-colouring of a plane triangulation with layers consisting of one central vertex and induced cycles, with edges only within or between successive layers, such that every layer uses at most three colours. The question also asks for a proof without the four-colour theorem. The answer is **no**: a 13-vertex example already has a six-cycle layer that uses all four colours in every proper four-colouring. The same holds for any specified length \(m\ge6\) of the middle ring. The original journal problem collection is [Discrete Mathematics 197/198 (1999), 799–812](https://doi.org/10.1016/S0012-365X(99)90151-6).

## 1. The planar layered graph

Take an inner triangle \(a_0a_1a_2\), a middle cycle, and an outer triangle \(b_0b_1b_2\), in this nested order. Put six distinct gates \(g_0,\ldots,g_5\) in order on the middle cycle; the six gate-to-gate paths beginning at \(g_0,\ldots,g_5\) respectively have positive edge lengths \(\ell_0,\ldots,\ell_5\). Join **every** vertex of each of these six paths, including both endpoints, to its two assigned vertices:
\[
 (a_0,b_0),\quad(a_1,b_0),\quad(a_1,b_1),\quad
 (a_2,b_1),\quad(a_2,b_2),\quad(a_0,b_2).
\]
Treat repeated instructions for an edge as one edge. Add a central vertex adjacent to the three \(a_i\), and no other edges.

Here is an explicit planar drawing prescription. On either side of the middle cycle, the path vertices assigned to a fixed triangle vertex form one contiguous arc of the middle cycle; the three arcs meet only at their consecutive shared endpoints. From each triangle vertex draw spokes, within its sector, to the two endpoints and the interior vertices of its arc. In each strip the facial triangles are precisely one for each middle edge with its assigned triangle vertex, and one for each triangle edge with the shared endpoint of its two arcs. Equivalently cut the strip into the three fan polygons and the three gate triangles before drawing the fan diagonals. The inner triangle is capped by the central vertex; the outside of the outer triangle is the unbounded face. Hence the graph is simple, both strips are triangulated, the three layers induce the prescribed cycles, and there are no edges skipping layers. The vertex count is \(7+\sum_i\ell_i\).

## 2. Exact parity criterion

A proper four-colouring with at most three colours on the middle cycle exists **if and only if** that cycle can be cut at opposite gates into two runs of three consecutive paths, each of even total edge length.

For necessity, suppose the middle cycle omits colour \(c\) from a four-colour palette. Every assigned pair of triangle vertices must then either have the same colour or include colour \(c\): otherwise both ends of a middle edge in its path would have only the same single permissible colour. The six assigned pairs form a six-cycle on the abstract triangle vertices, ordered
\[
 a_0,\ b_0,\ a_1,\ b_1,\ a_2,\ b_2,\ a_0.
\]
Delete from it all vertices of colour \(c\), at most one from each triangle. Every remaining edge forces equality of its endpoints, so no remaining component can contain a three-vertex path, whose ends would be two different vertices of the same properly coloured triangle. This is possible only when exactly two opposite vertices are deleted. The other four vertices form two monochromatic edges, with distinct colours \(r,s\), since each component edge has one vertex of each triangle and the triangle colours are distinct.

The three consecutive assigned paths around the \(r\)-coloured pair each forbid \(r\) on the middle ring, and the opposite three consecutive paths each forbid \(s\). In each run the middle vertices therefore alternate between two permissible colours, respectively \(\{s,d\}\) and \(\{r,d\}\), where \(d\) is the fourth colour. The two joining gates must both be coloured \(d\). Consequently each run has even edge length.

Conversely, if opposite gates give two even runs, colour the two opposite vertices of the assigned-pair six-cycle at which the runs change by \(c\): these are the two **shared triangle vertices at the transition** of the adjacent pairs. Colour the remaining two disjoint edges of the assigned-pair six-cycle monochromatically \(r,s\), respectively. This properly colours both triangle layers because each gets \(c,r,s\). Use \(d\) at the central vertex and both joining gates, and alternate the two permissible colours down each run. Even length makes the gate prescriptions consistent. This is a proper four-colouring omitting \(c\) on the middle ring.

## 3. Counterexamples of every middle length at least six

Set \(\ell_0=\cdots=\ell_4=1\) and \(\ell_5=m-5\). Of the two opposite runs, one always consists of three unit paths and has odd length. The criterion therefore forbids omission of a colour, including for \(m=6\) and 13 vertices.

These graphs do have proper four-colourings, certified without the four-colour theorem. In both triangles give index \(i\) colour \(i\in\{0,1,2\}\), and give the central vertex colour \(3\). If \(m-5\) is odd, colour \(g_0,\ldots,g_5\) by \((1,3,2,3,0,3)\); if \(m-5\) is even, use \((1,2,3,0,3,1)\). On the last gate-to-gate path alternate \(1,3\) with the stated endpoint colours. The other paths are single edges and the listed colours satisfy all their attachments. Any number of the six-cycle blocks can also be placed in successive annuli, sharing an adjacent triangle between consecutive blocks and capping only the innermost triangle. This forces arbitrarily many layers to use all four colours in every proper four-colouring.
