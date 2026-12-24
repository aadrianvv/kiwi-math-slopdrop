# The shortest edge is not audible, even for simple reduced Kirchhoff graphs

For every integer \(s\ge2\) and every \(L>0\), the following two connected simple metric graphs have unitarily equivalent standard Laplacians:
- the complete graph \(K_{2s}\) with all edges of length \(2L\);
- the complete bipartite graph \(K_{2s,s}\) with \(s-1\) distinct pendant edges attached to each vertex on its \(2s\)-side, all edges of length \(L\).

Neither graph has a degree-two vertex. Their shortest edge lengths are \(2L\) and \(L\). Their shortest embedded cycle lengths are \(6L\) and \(4L\), respectively. The equivalence survives attaching any common finite metric graph at the corresponding \(2s\) original vertices, with standard conditions at each glued vertex. In particular a common pendant edge of length \(>2L\) produces two examples with leaves, without changing their differing minimum lengths.

This answers negatively [Kurasov, *Spectral Geometry of Graphs* (2023), Chapter 9, Problem 36](https://link.springer.com/chapter/10.1007/978-3-662-67872-5_9), which asks to recover the minimum edge length from the standard spectrum of a connected graph without loops. More specifically it realizes the possibility identified in [Rueckriemen, *Quantum graphs and their spectra* (Dartmouth thesis, 2011), Remark 5.6, printed p. 37](https://arxiv.org/pdf/1110.3626#page=45). His preceding Lemma 5.5 proves audibility in the leafless class (with his loop convention); the remark observes that leaves can cancel the first candidate trace term and suggests actual isospectral pairs with different minima. First-term cancellation alone does not imply isospectrality.

For classical comparison, [Kurasov–Muller, *On isospectral metric graphs*, §§1–2 and 4–6](https://arxiv.org/pdf/2112.04230) develop isospectral surgery using the matrix-valued Weyl map and the residual invisible spectrum, and record the equilateral-to-discrete correspondence. [Fabila-Carrasco–Lledó–Post, *Isospectral graphs via spectral bracketing*, §§4.2–4.3](https://arxiv.org/pdf/2207.03924) give a different contraction construction for decorated complete bipartite and subdivision graphs. The construction below uses equal incidence Gramians at the original labeled vertices, with a pointwise edge-space unitary, to give a length-changing surgery that retains all spectral multiplicities. These precedents are not claims of minimum-edge recoverability in the class with leaves.

## 1. A labeled incidence-moment replacement

Let \(R\) be a finite set of labeled port vertices. Let \(B_j\), \(j=1,2\), consist of the same ports and a finite set of internal vertices \(A_j\), each of positive degree, with all edges joining a port to an internal vertex. An internal vertex \(a\) corresponds to its nonempty neighborhood \(S_a\subseteq R\); the collections are multisets, as several distinct internal vertices may have the same neighborhood. Give every edge the same metric length \(L\). Assume the two gadgets have the same positive port degrees \(d_i\) for \(i\in R\), the same number of internal vertices, and the same matrix
\[
 M_{ik}=\sum_{a:\ i,k\in S_a}\frac{1}{|S_a|},\qquad i,k\in R
\]
(including the diagonal, where the condition is just \(i\in S_a\)). Then the two gadgets may be interchanged in an arbitrary common exterior metric graph attached at the labeled ports, preserving the standard Laplacian up to unitary equivalence. The edge lengths outside the gadgets are unrestricted. The proof also preserves an identical Dirichlet condition at any subset of ports, or an identical continuous \(\delta\)-coupling there, because it preserves the port values and fluxes separately.

Both gadgets have \(N=\sum_i d_i\) edges. Orient each from its port to its internal vertex and identify its edge-functions with \(f:[0,L]\to\mathbb C^N\). In the respective Euclidean edge spaces write \(r_i^{(j)}\) for the normalized indicator of the edges at port \(i\), and \(c_a^{(j)}\) for the normalized indicator of those at internal vertex \(a\). Both lists are orthonormal in their own families. Put \(C_j=\operatorname{span}\{c_a^{(j)}\}\) and let \(P_j\) be its orthogonal projection. Directly,
\[
 \big\langle P_j r_i^{(j)},P_j r_k^{(j)}\big\rangle
 =\frac{M_{ik}}{\sqrt{d_i d_k}}. \tag{1}
\]
An equality of Gram matrices identifies linear relations and defines an isometry between the spans of the displayed vectors, matching each by its port label. Since the two \(C_j\) have the same dimension, this isometry extends to an orthogonal map \(C_1\to C_2\). The complementary vectors \((I-P_j)r_i^{(j)}\) also have equal Gram matrices, namely \(\delta_{ik}-M_{ik}/\sqrt{d_i d_k}\); the analogous isometry extends to an orthogonal map \(C_1^\perp\to C_2^\perp\). Combine the two maps and complexify to obtain a unitary \(U\) of the edge spaces with \(U C_1=C_2\) and \(U r_i^{(1)}=r_i^{(2)}\) individually.

The pointwise map \(f(x)\mapsto U f(x)\) commutes with \(-d^2/dx^2\) and preserves the edgewise \(H^2\) regularity. At \(x=L\) the continuity and Kirchhoff conditions are respectively \(f(L)\in C_j\) and \(f'(L)\perp C_j\), so these are preserved. At \(x=0\) a vector continuous at the ports has the form \(\sum_i \sqrt{d_i}\,u_i r_i^{(j)}\), where \(u_i\) is its actual value at port \(i\). The outgoing port derivative sum is \(\sqrt{d_i}\langle r_i^{(j)},f'(0)\rangle\) (with inner product linear in the second slot). Both quantities are individually preserved. Acting as the identity on the exterior therefore maps the full selfadjoint operator domain onto the corresponding domain and intertwines the operators. This includes multiplicities at every resonance as well as zero, not merely the zeros of a meromorphic secular equation off its poles.

For comparison with Weyl-map surgery, the same data indeed determine the boundary Dirichlet-to-Neumann map. Let \(z=k^2\) with \(\sin(kL)\cos(kL)\ne0\). With imposed values \(u_i\) at the ports, the internal vertex value of \(a\) is \((\sum_{i\in S_a}u_i)/(|S_a|\cos(kL))\), by solving the unit-length edge equation and imposing the internal Kirchhoff condition. Thus the port flux vector is
\[
 \frac{k}{\sin(kL)}
 \left(\frac{1}{\cos(kL)}M-\cos(kL)\operatorname{diag}(d_i)\right)u.
\]
The direct unitary additionally accounts for any invisible eigenvectors.

## 2. The clique replacement and trace check

Take \(R\) of size \(r=2s\). Subdivide every length-\(2L\) clique edge into two length-\(L\) edges at its midpoint. This does not change the standard operator: at each degree-two point, continuity of function and its oriented first derivative means exactly the \(H^2\) gluing needed for the unsplit interval. The resulting incidence gadget has one internal vertex with neighborhood \(\{i,k\}\) for each unordered pair of ports.

In the second gadget insert \(s\) internal vertices each with all \(r\) ports as neighbors, and \(s-1\) internal vertices with singleton neighborhood \(\{i\}\) for each individual port \(i\). Both have \(\binom r2=s+r(s-1)\) internal vertices and local port degree \(r-1\). In the first gadget \(M_{ii}=(r-1)/2\) and \(M_{ik}=1/2\) for \(i\ne k\). In the second \(M_{ii}=s/r+s-1=(r-1)/2\) and \(M_{ik}=s/r=1/2\) for \(i\ne k\). Equation (1) applies. The second gadget is simple; its port vertices have degree \(r-1\ge3\), its \(s\) common internal vertices have degree \(r\ge4\), and its singleton vertices have degree one. In the first graph the auxiliary midpoint vertices are removed. This proves the two claimed minimum lengths and the surgery formula. The shortest cycles in the two standalone graphs are respectively a triangle and a four-cycle, giving the stated metric cycle lengths.

The smallest member is \(K_4\) with its six edges of length \(2L\), versus \(K_{4,2}\) with a separate length-\(L\) leaf at each of its four ports and all eight core edges also of length \(L\). Both have total length \(12L\) and first Betti number three. The cancellation anticipated by Rueckriemen is explicit in the second graph: every closed path of length \(2L\) just goes back and forth on one edge. The degree-three and degree-four Kirchhoff reflection factors are \(-1/3\) and \(-1/2\); at a leaf the factor is \(1\). Apart from the common primitive-length factor, the coefficient is \(8(1/6)+4(-1/3)=0\). The unitary proof, unlike this one coefficient check, shows equality of the entire spectra.
