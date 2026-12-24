# Almost additivity of orientable and Euler Z₂-genus across two vertices

## 1. The theorem

For a finite graph \(G\), write \(g_0(G)\) for the least orientable genus of a closed surface on which \(G\) has an independently even drawing, meaning that edges with no common endpoint cross evenly. Write \(\operatorname{eg}_0(G)\) for the analogous minimum Euler genus, allowing either orientability. For every two-vertex amalgamation \(G=G_1\cup G_2\), \(V(G_1)\cap V(G_2)=\{u,v\}\), we have
\[
\boxed{\quad
g_0(G_1)+g_0(G_2)-1\le g_0(G)\le g_0(G_1)+g_0(G_2)+1,\qquad
\operatorname{eg}_0(G_1)+\operatorname{eg}_0(G_2)\le
\operatorname{eg}_0(G)\le\operatorname{eg}_0(G_1)+\operatorname{eg}_0(G_2)+2.
\quad}
\tag{1}
\]
Graphs are loopless and may have parallel edges. No connectedness hypothesis is needed. These answer the exact orientable question at the end of [Schaefer–Štefankovič, GD 2013, §4, p. 11 of the author PDF](https://ovid.cs.depaul.edu/documents/genus.pdf#page=11) and remove the component-count dependence left open in [Fulek–Kynčl, SoCG 2019, Theorem 2 and §7](https://arxiv.org/pdf/1903.08637#page=25). In the Euler case, the bound on the lower side is superadditivity, matching the usual embedding-genus analogue, not an assertion of equality.

The upper bounds in (1) already hold by [Fulek–Kynčl, Theorem 2, Eq. (12)](https://arxiv.org/pdf/1903.08637#page=21). Briefly, start with the separate drawings. A tube between small disks in their respective faces adjacent to the copies of \(u\) allows a crossing-free bridge between the two copies. Contract that bridge. A second tube then allows a crossing-free bridge between the copies of \(v\), which we also contract. The first tube is a connected sum; the second adds at most one orientable handle, or two to the Euler genus. New edges used for contraction are drawn without crossings. There are no crossing-parity constraints between the two groups before they are joined.

It suffices in what follows that the edge sets be disjoint. If both sides contain the same edge \(uv\), add a distinguished parallel copy and assign one edge to each side. Both parameters of the union are unchanged, since the new edge can follow a close parallel track to the old one, incurring the same parity against each independent edge, and the original graph is recovered by deletion. Repeat if there is more than one common parallel edge. The two sides remain isomorphic to the originals.

## 2. A cycle-space completion principle

All vector spaces and ranks below are over \(\mathbb F_2\). A symmetric bilinear form is alternating if it vanishes on \((x,x)\) for every \(x\). For a graph \(H\), let \(L_H=\mathbb F_2^{E(H)}\) be its edge space, \(\partial_H:L_H\to\mathbb F_2^{V(H)}\) its incidence map, and \(W_H=\ker\partial_H\) its cycle space. A symmetric form \(A\) on \(L_H\) represents a plane drawing \(D\) if its values on pairs of independent edge coordinates agree with their crossing parities in \(D\). [Fulek–Kynčl, Proposition 9](https://arxiv.org/pdf/1903.08637#page=7) bounds \(\operatorname{eg}_0(H)\) from above by \(\operatorname{rank} A\), and bounds \(2g_0(H)\) by \(\operatorname{rank} A\) if \(A\) is alternating.

We need a version that charges only the rank on the cycle space: if \(A\) represents \(D\) and \(A|_{W_H}\) has rank \(r\), then \(\operatorname{eg}_0(H)\le r\); if \(A|_{W_H}\) is alternating, then also \(2g_0(H)\le r\). In particular the input edge form need not itself be alternating. Choose a retraction \(\Pi:L_H\to W_H\), for example send tree edges of a spanning forest to zero and other edges to their fundamental cycles. The pullback \(A'= \Pi^*(A|_{W_H})\) has rank \(r\) and is alternating when the restriction is. We prove that \(A'\) represents some plane drawing of \(H\).

Indeed, \(K=A'-A\) vanishes on \(W_H\times W_H\). Choose a complement of \(W_H\) on which \(\partial_H\) is a bijection to its image. The cross term of \(K\) between \(W_H\) and the complement is of the form \((w,z)\mapsto (\partial_H z)^{\mathsf T}M w\) for a linear map \(M:L_H\to\mathbb F_2^{V(H)}\) taken zero on the complement: every functional of \(\partial_H z\) extends to the vertex space. For the term between the two copies of the complement, extend the induced symmetric form on \(\operatorname{im}\partial_H\) to a symmetric matrix \(S\) on the vertex space. Thus
\[
 K=\partial_H^{\mathsf T}M+M^{\mathsf T}\partial_H+\partial_H^{\mathsf T}S\partial_H.
\]
Split \(S\) into its diagonal and \(R+R^{\mathsf T}\) with \(R\) strictly triangular. Absorb the latter part into \(M\), replacing \(M\) by \(M+R\partial_H\). The diagonal part has zero entries on pairs of independent edges, whose incidence vectors have disjoint support.

One edge–vertex switch of an edge \(e\) across a vertex \(a\) not incident with \(e\) toggles its crossing parity with every edge ending at \(a\), and with no other edges. Such a switch can be performed in the plane by a thin out-and-back detour along a path avoiding the vertices, passing around a small circle centered at \(a\); the two tracks cross each intervening edge twice, and the circle crosses each incident edge once. For each nonincident entry \(M_{a,e}=1\), do this switch, sequentially. A term for \(a\) incident with \(e\) contributes zero on pairs of independent edges, so is omitted. The resulting change on independent pairs is exactly the matrix \(\partial_H^{\mathsf T}M+M^{\mathsf T}\partial_H\) on those pairs. Consequently \(A'\) represents the resulting plane drawing, and Proposition 9 proves the claim. No prescription of crossing parities on adjacent pairs is required in this argument.

Now start with an independently even drawing of \(G\) on a surface attaining the parameter being bounded. The planarization/crosscap construction [Fulek–Kynčl, §3.1](https://arxiv.org/pdf/1903.08637#page=4) supplies a plane drawing \(D\) and its representing edge form \(A\), the Gram of the edge crosscap vectors. The restriction to the cycle space is the mod-two intersection form pulled back from the surface. In particular its rank is at most the Euler genus, and in the orientable case it is alternating of rank at most twice the genus. Equivalently, in the crosscap coordinates used there, the rank bound is immediate in the nonorientable case; in an orientable drawing of genus \(g\), cycles lie in the even-sum hyperplane of the \(2g+1\) crosscap coordinates, of dimension \(2g\), and on that hyperplane the form is alternating.

For \(i=1,2\), write \(W_i=W_{G_i}\). View \(W_1\oplus W_2\) inside the cycle space of \(G\), by edge disjointness, and let \(B=A|_{W_1\oplus W_2}\), with diagonal restrictions \(B_i=B|_{W_i}\). Let \(\mathcal U_i\subseteq W_i^*\) be the span of the edge-coordinate functionals at \(u\) on \(W_i\), and let \(\mathcal V_i\) be the analogous span at \(v\). Call them the terminal coordinate spaces.

For a subspace \(\mathcal U\subseteq W^*\), write \(\operatorname{Sym}(\mathcal U)\) for the symmetric bilinear forms on \(W\) pulled back from the dual of \(\mathcal U\) by evaluation, and \(\operatorname{Alt}(\mathcal U)\) for the analogous alternating forms. Each correction in
\[
 \operatorname{Sym}(\mathcal U_i)+\operatorname{Sym}(\mathcal V_i)
 \quad\text{or, in the alternating case,}\quad
 \operatorname{Alt}(\mathcal U_i)+\operatorname{Alt}(\mathcal V_i)
 \tag{2}
\]
is the restriction to \(W_i\) of an edge form supported only on pairs of edges both incident with one terminal (including diagonal in the symmetric case). This follows by choosing edge-coordinate representatives of a basis of each terminal coordinate space and pulling back the chosen form in those coordinates. The two corrections can be made simultaneously, by addition. They keep all independent edge entries unchanged and hence preserve the property of representing \(D|_{G_i}\). By the cycle-space completion principle, each resulting rank is an upper bound for \(\operatorname{eg}_0(G_i)\), or for \(2g_0(G_i)\) in the alternating case.

## 3. The cross form lives only on like terminals

The restriction of \(B\) to \(W_1\times W_2\) belongs to
\[
 \mathcal U_1\otimes \mathcal U_2 +\mathcal V_1\otimes \mathcal V_2.
 \tag{3}
\]
Here is a direct proof, without needing a simultaneous choice of spanning trees. Choose \(x\in W_1\) and \(y\in W_2\), each an even subgraph, and consider their images in \(D\). Their only possible common vertices are \(u,v\), and they have no common edge. Take small vertex disks without crossings and with separated radial strands. At each common vertex, pair the boundary strands of \(x\) in chords and independently pair those of \(y\). At all other vertices, smooth the relevant even paths without meeting the other subgraph. This gives two closed mod-two curves in the plane; their total mod-two intersection is zero. Outside the disks their intersections are precisely the crossings in \(D\) between \(x\)- and \(y\)-edges, counted with parity.

At a common vertex, cut its boundary circle at a nonspecified port and order the ports linearly. A chord with ends \(a<a'\) in \(x\) meets the \(y\)-chords an odd number of times precisely when there is an odd number of \(y\)-ports strictly between \(a,a'\). Modulo two this is the sum of the number of \(y\)-ports after \(a\) and after \(a'\). Summing over the \(x\)-chords gives the bilinear port formula \(\sum_{e\in x,f\in y}\mathbf 1_{\{e<f\}}\) at that vertex, independent of both pairings. Therefore the sum of all plane crossing parities between \(x\)- and \(y\)-edges is a sum of two bilinear forms on the respective terminal coordinates. The value \(B(x,y)\) differs from this sum only by entries of \(A\) on *dependent* cross-side edge pairs: on independent pairs \(A\) represents \(D\). Since every dependent cross-side pair shares a terminal, these differences also are sums of terminal-local bilinear forms. This proves (3).

## 4. Separate the fixed rank charge and the two terminal directions

We first record a general rank identity. For any symmetric form \(C\) on \(W\) and subspace \(E\), set \(r_E=\operatorname{rank}(C:E\times W)\), \(s_E=\operatorname{rank}(C|_E)\), and \(E^\perp=\{w:C(w,E)=0\}\). The restriction to \(E^\perp\) induces a form \(C'\) on \(N=E^\perp/(E\cap E^\perp)\), and
\[
 \operatorname{rank} C =2r_E-s_E+\operatorname{rank} C'.
 \tag{4}
\]
To see this, split a nondegenerate \(s_E\)-space from \(E\) and pass to its orthogonal complement in \(W\). The remaining part of \(E\) is totally isotropic and has pairing rank \(r_E-s_E\) against the remainder of \(W\). Choose that many vectors of \(E\) and dual partners outside it, giving the nondegenerate block \(\begin{pmatrix}0&I\\ I&*\end{pmatrix}\) of size \(2(r_E-s_E)\). The rest of \(E\) lies in the global radical. In the orthogonal complement of these nondegenerate blocks, the remaining form is precisely \(C'\) up to this radical, proving (4).

Put \(E_i=(\mathcal U_i+\mathcal V_i)^\perp\) in \(W_i\), the common annihilator with respect to evaluation. Let \(h_i=2r_{E_i}-s_{E_i}\) in (4) for \(B_i\), \(N_i=E_i^{\perp,B_i}/(E_i\cap E_i^{\perp,B_i})\), and let \(B_i'\) be the induced form on \(N_i\). By (3), \(E_i\) pairs trivially against the entire other side. Thus for \(B\) and \(E=E_1\oplus E_2\) the rank charge in (4) is \(h_1+h_2\), the residual space is \(N_1\oplus N_2\), and the residual form \(B'\) has diagonal restrictions \(B_1',B_2'\). The terminal coordinate spaces restrict to \(\mathcal U_i',\mathcal V_i'\subset N_i^*\): they vanish on \(E_i\cap E_i^{\perp,B_i}\). Also
\[
 \mathcal U_i'+\mathcal V_i'=N_i^*,
 \tag{5}
\]
because their common annihilator on \(E_i^{\perp,B_i}\) is exactly the subspace by which we quotient. After reduction, the cross form still satisfies (3) with the restricted terminal spaces.

Let \(\mathcal Z_i'=\mathcal U_i'\cap\mathcal V_i'\), and choose independent complements \(\mathcal X_i,\mathcal Y_i\) so that \(N_i^*=\mathcal X_i\oplus\mathcal Y_i\oplus\mathcal Z_i'\), with \(\mathcal U_i'=\mathcal X_i\oplus\mathcal Z_i'\) and \(\mathcal V_i'=\mathcal Y_i\oplus\mathcal Z_i'\). Denote the primal dual-coordinate spaces by \(X_i,Y_i,Z_i\) respectively. Under (2), \(E_i\)-pairings cannot change, so \(h_i\) and \(N_i\) do not change. Moreover every correction in \(\operatorname{Sym}(\mathcal U_i')+\operatorname{Sym}(\mathcal V_i')\) (respectively \(\operatorname{Alt}\)) can be lifted into (2) by choosing independent lifts of bases of the two restricted coordinate spaces separately. A simultaneous lift exists by adding the two lifted forms, whose restrictions give the required sum. Thus the only fixed block of the residual form \(B_i'\), apart from its transpose, is \(X_i\times Y_i\): the free blocks are those on \(X_i\oplus Z_i\) or on \(Y_i\oplus Z_i\). Set \(t_i=\operatorname{rank}(B_i':X_i\times Y_i)\).

A rectangular block of rank \(t\) can be completed to a symmetric form of rank exactly \(t\), allowing all other entries. For instance factor the block as \(P Q^{\mathsf T}\) with \(t\) columns in each factor, and take the Gram of the stacked matrix \(P,Q,0\). In the alternating case the minimum is \(2\lceil t/2\rceil\). Indeed this even bound is necessary. To realize it, use a nondegenerate alternating space of dimension \(2\lceil t/2\rceil\), choose \(t\) independent vectors \(u_j\) and partners \(v_j\) with pairings \(\langle u_j,v_k\rangle=\mathbf 1_{\{j=k\}}\), possible by nondegeneracy (neither family is required to be isotropic). Use the rows of \(P,Q\) as coefficients on the \(u_j,v_j\) for the two coordinate spaces and send the common primal coordinates to zero. The resulting alternating Gram realizes the designated rectangle. This and the preceding paragraphs prove
\[
 \operatorname{eg}_0(G_i)\le h_i+t_i
 \quad\text{in the symmetric argument},\qquad
 2g_0(G_i)\le h_i+2\lceil t_i/2\rceil
 \quad\text{in the alternating argument}.
 \tag{6}
\]

On the other hand, by (3) the cross forms vanish on \(X_1\times Y_2\) and \(X_2\times Y_1\). Indeed \(Y_i\) annihilates \(\mathcal U_i'\), and \(X_i\) annihilates \(\mathcal V_i'\). Thus the rectangular restriction of \(B'\) to \((X_1\oplus X_2)\times(Y_1\oplus Y_2)\) is block diagonal with rank \(t_1+t_2\). By (4),
\[
 \operatorname{rank} B\ge h_1+h_2+t_1+t_2.
 \tag{7}
\]
For the independently even drawing on an Euler-minimum surface, combine (6) and (7) with \(\operatorname{rank}B\le\operatorname{eg}_0(G)\) to get the required Euler superadditivity. For an orientable-minimum drawing, \(\operatorname{rank}B\le2g_0(G)\), and the two rounding losses in (6) together cost at most two units of rank, giving \(g_0(G_1)+g_0(G_2)\le g_0(G)+1\). The argument works on either chosen minimizing drawing separately and does not assume one drawing minimizes both parameters. This completes (1).

## 5. Prior and scope

The exact orientable question appears in the closing section of the 2013 paper cited above. The 2019 theorem gives lower deficits \(k+1\) and \(2k-1\) for orientable and Euler Z₂-genus, respectively, where \(k\) counts components after removing the two terminals, also counting the terminal edge if present. Its existing upper bounds are retained. The new method is to eliminate the interior pairing on the cycle space first and then split the two terminal coordinate spaces, including their potentially large common intersection. The rank completion is certified by the existing drawing reconstruction of Proposition 9, not by independently placing the old homology vectors into smaller surfaces. The result neither answers the general Hanani–Tutte problem on higher-genus surfaces nor asserts additivity for separators of size three or more.

Targeted primary searches for subsequent work on the exact Schaefer–Štefankovič two-separator question and Fulek–Kynčl's component-count question did not locate a matching result; the later Fulek–Kynčl Kuratowski-minor theorem and the GD 2026 leading-term result for complete graphs are different questions. This is a priority screen, not a novelty certification.

## 6. Sharpness using known small examples

The two orientable endpoints cannot be improved in general. For the lower endpoint, take two copies of \(K_{3,3}\) sharing two nonadjacent vertices. Their union embeds on the torus, by the \(t=2\) case of the ordinary genus formula recalled and attributed to Decker–Glover–Huneke in [Fulek–Kynčl, *The Z₂-genus of Kuratowski minors*, §2](https://arxiv.org/pdf/1803.05085#page=6). Each copy is nonplanar, so by planar Hanani–Tutte its orientable Z₂-genus is one, while the union also has orientable Z₂-genus one. For the upper endpoint, both sides of \(K_5=(K_5-uv)\cup \{uv\}\) are planar and its orientable Z₂-genus is one. The Euler upper endpoint is attained by two copies of \(K_5-uv\) sharing the endpoints of the missing edge and without that edge: both sides are planar, while their union has Euler Z₂-genus at least two by [Fulek–Kynčl, Proposition 31](https://arxiv.org/pdf/1803.05085#page=21), which covers the two-wing case \(t=2\). The upper bound in (1) gives equality. The Euler lower endpoint is attained, for example, by two planar paths with the same endpoints whose union is a cycle.
