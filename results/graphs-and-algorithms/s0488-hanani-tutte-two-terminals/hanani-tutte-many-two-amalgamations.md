# Many pieces on the same two terminals, and a three-terminal matrix limitation

This is a companion to *Almost additivity of orientable and Euler Z₂-genus across two vertices*. It uses that manuscript's cycle-space completion and terminal-locality principles. Write \(g_0(H)\) and \(\operatorname{eg}_0(H)\) for the minimum orientable and Euler genera of independently even drawings.

## 1. Sharp simultaneous lower bounds

Let \(G=\bigcup_{i=1}^rG_i\), where distinct pieces have precisely the same two shared vertices \(u,v\). No piece is required to be connected. Then
\[
\operatorname{eg}_0(G)\ge\sum_{i=1}^r\operatorname{eg}_0(G_i),
\qquad
g_0(G)\ge\sum_{i=1}^r g_0(G_i)-\lfloor r/2\rfloor.
\]
For the upper bounds, iteration of the two-piece theorem gives \(\operatorname{eg}_0(G)\le\sum_i\operatorname{eg}_0(G_i)+2(r-1)\) and \(g_0(G)\le\sum_i g_0(G_i)+r-1\); no sharpness of these upper losses is asserted here for \(r>2\).

As in the two-piece theorem, make the edge sets disjoint: if an actual edge \(uv\) is shared, add separately tracked parallel copies to attribute one to each incident piece. Close parallel tracks preserve each crossing parity against edges disjoint from both terminals, and the old union is a subgraph of the new one. This preserves both genera in question and leaves each separate piece isomorphic to its original. Arguments apply to loopless multigraphs, or loops can be deleted and reinserted locally.

Take a minimizing drawing and its induced edge bilinear form, and restrict to the direct sum \(W=\bigoplus_i W_i\) of the piece cycle spaces. Denote the restricted form by \(B\), with \(B_i=B|_{W_i}\). The two-piece terminal locality applies to every cross-pair \(W_i,W_j\): the cross form lies in
\[
\mathcal U_i\otimes \mathcal U_j+\mathcal V_i\otimes\mathcal V_j,
\]
where \(\mathcal U_i,\mathcal V_i\subseteq W_i^*\) are the port coordinate spaces at \(u,v\). Set \(E_i=\operatorname{ann}(\mathcal U_i+\mathcal V_i)\), \(E=\bigoplus_iE_i\). Each \(E_i\) pairs trivially with every other piece. In the rank identity (4) of the two-piece proof, the row rank \(r_E\) and inner rank \(s_E\) therefore both add, and the residual space \(E^{\perp,B}/(E\cap E^{\perp,B})\) is the direct sum of \(N_i=E_i^{\perp,B_i}/(E_i\cap E_i^{\perp,B_i})\). Write \(h_i=2r_{E_i}-s_{E_i}\). The residual cross forms retain the stated port locality.

In the residual \(N_i\), split into primal coordinates \(X_i,Y_i,Z_i\), dual to the port complements and their common part, exactly as in §4 of the two-piece proof. The cross terms \(X_i\times Y_j\) vanish for \(i\ne j\). Thus the rectangular restriction to \((\bigoplus_iX_i)\times(\bigoplus_iY_i)\) has rank \(\sum_i t_i\), where \(t_i\) is the rank on \(X_i\times Y_i\). This gives \(\operatorname{rank}B\ge\sum_i(h_i+t_i)\). The separate completion bounds (6) give \(\operatorname{eg}_0(G_i)\le h_i+t_i\) or \(2g_0(G_i)\le h_i+t_i+\mathbf 1_{\{t_i\ {\rm odd}\}}\) as appropriate. The drawing ranks bound \(\operatorname{rank}B\) above by its Euler genus, or by twice its orientable genus in the alternating case. The desired bounds follow; in the orientable case integer genera in fact give a loss at most \(\lfloor |\{i:t_i\text{ odd}\}|/2\rfloor\).

The orientable loss is attained by \(r\) copies of \(K_{3,3}\) with the same nonadjacent terminals: each piece has \(g_0=1\) and the whole has ordinary genus \(\lceil r/2\rceil\), by Decker–Glover–Huneke, as explained by [Fulek–Kynčl, §2.2.2, type (h)](https://arxiv.org/pdf/1803.05085#page=6). Our lower inequality equals that known ordinary upper bound. The same family also attains the Euler lower bound, since its ordinary Euler genus is \(r\), as reported in the same source. These family values already have direct independently-even proofs there.

## 2. A limitation of port rank alone at three terminals

Over \(\mathbb F_2\), put
\[
M=\begin{pmatrix}0&1&0\\1&0&1\\0&1&1\end{pmatrix},
\qquad
M^{-1}=\begin{pmatrix}1&1&1\\1&0&0\\1&0&1\end{pmatrix},
\qquad
C=\begin{pmatrix}M&I_3\\ I_3&M^{-1}\end{pmatrix}.
\]
The inverse is verified by multiplication, and the Schur complement of \(M\) in \(C\) is zero, so \(\operatorname{rank}C=3\). Tensor \(C\) with \(I_d\). Each side of the resulting form has three terminal coordinate blocks of size \(d\). The cross-side form is supported on like terminals only. Allow on each side arbitrary symmetric corrections confined to one terminal block at a time, exactly the three-coordinate analogue of the port corrections.

The fixed off-diagonal blocks within either side form a three-vertex path: both path-edge blocks are identities, and the block between the two ends is zero (the middle vertex differs across the two sides). Any completed side has rank at least \(2d\). To see this, pass to its quotient by its radical, with the induced nondegenerate form. The images of each of the two end blocks have dimension \(d\), as their pairings with the middle block are nonsingular. The second end image lies in the first's orthogonal complement, so the ambient quotient has dimension at least \(2d\), whether or not the two end images intersect. Zero diagonal blocks attain this rank. Thus the sum of the local minima is \(4d\), while the global symmetric form has rank \(3d\).

For alternating forms, instead tensor \(C\) with a nondegenerate alternating form \(J\) of order \(2d\). The resulting form is symmetric with zero diagonal and hence alternating, of rank \(6d\). The same argument gives minima \(4d\) on each side, attained with zero diagonal blocks. This yields an unbounded deficit of \(d\) even after dividing ranks by two.

These matrices obey the abstract port-locality constraints only. They are not claimed to arise from graph drawings, and they give **no graph counterexample** to three-terminal genus inequalities. Thus a three-terminal proof must use additional structure beyond these rank and locality constraints. For the graph question and its relation to ordinary genus, see [Fulek–Kynčl, §7](https://arxiv.org/pdf/1903.08637#page=25).
