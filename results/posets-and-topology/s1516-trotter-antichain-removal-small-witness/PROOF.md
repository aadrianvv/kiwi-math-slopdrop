# Exponentially sized extremizers for Trotter's antichain-removal dimension inequality

**Statement.** For every integer \(w\ge1\) there is an explicitly specified finite poset \(P\), with an antichain \(A\), such that
\[
 \operatorname{width}(P-A)=w,\qquad
 \dim P=2w+1,\qquad
 |P|\le 4wp+(2w+1)p^2=O(w16^w),
\]
where \(p\) can be the least prime strictly above
\[
 2w+1+\binom{2w}{w}+20w\binom w2.
\]
In the original full family \(X(w,h)\) of Trotter (1974), this also gives
\(\dim X(w,h)=2w+1\) for every \(h\ge 2p=O(4^w)\).

**Source and scope.** Trotter, [*Irreducible posets with large height exist*](https://trotter.math.gatech.edu/papers/6.pdf), JCTA 17 (1974), 337–344, proved the upper bound (Thm. 1), introduced \(X(w,h)\) on printed pp. 338–339 and proved equality for sufficiently large \(h\) (Thm. 3). The proof of Lemma 3 on pp. 341–343 uses \(h'_1=2\) and sufficient recursive values \(h'_{k+1}=3(2+(h'_k+1)^{2k})\); p. 343 asks for the least valid threshold \(h_w\). Trotter–Walczak–Wang, [*Dimension and cut vertices: an application of Ramsey theory*](https://trotter.math.gatech.edu/papers/145-Dimension_and_cut_vertices.pdf#page=8), §6, Theorem 8 and the final paragraph, explicitly ask for modest-size witnesses instead of the large Product Ramsey construction. The new claims are the exponential-size witnesses and the quantitative bound on \(h_w\), not the qualitative sharpness, the exact value of \(h_w\), or an explicit description of inclusion-minimal irreducible witnesses. A search under the inequality, the original \(X(w,h)\) family and the 2018 chapter did not locate these quantitative bounds.

## 1. Construction

Take \(w\) mutually incomparable lower chains \(L_{i,1}<\cdots<L_{i,2p}\) and \(w\) mutually incomparable upper chains \(U_{j,1}<\cdots<U_{j,2p}\), with every lower-chain point below every upper-chain point. Add an antichain \(A\) of points with cut vectors \((\ell_1,\ldots,\ell_w,u_1,\ldots,u_w)\). A middle point \(a\) is above \(L_{i,k}\) exactly when \(k\le\ell_i\), and below \(U_{j,k}\) exactly when \(k>u_j\). All other middle–outer pairs are incomparable. These rules are transitively consistent: a chain only propagates an initial or final segment, and every lower-to-upper comparison is already present. The width off \(A\) is \(w\).

For \(a_0,b\in\mathbb F_p\) and \(t=0,\ldots,p-1\), add the cut vector
\[
 x_i(a_0,b,t)=1+t+[a_0+bi]_p,\qquad 1\le i\le2w,
 \tag{1}
\]
where \([\,\cdot\,]_p\) is the representative in \(\{0,\ldots,p-1\}\). The first \(w\) coordinates are \(\ell_i\), and the rest are \(u_j\). Include one point per **distinct** vector, always with cuts in \(1,\ldots,2p-1\). For a count, fix \(b\) and \(s=a_0+t\bmod p\). Set \(r_i=[s+bi]_p\); the \(i\)-th coordinate is then
\[
 1+r_i+p\,\mathbf 1_{\{t>r_i\}} .
\]
As \(t\) varies the full vector has at most \(2w+1\) values. Thus \(|A|\le (2w+1)p^2\). Bertrand's postulate gives \(p=O(4^w)\).

## 2. Interleaving staircases and the forced middle order

Suppose \(P\) has a realizer of at most \(2w\) linear extensions. Repeat extensions as necessary to index a list \(E_1,\ldots,E_{2w}\) without changing the intersection. For a middle point \(a\), call \(a<_{E}L_{i,\ell_i+1}\) a low witness for chain \(i\); call \(U_{j,u_j}<_{E}a\) a high witness for chain \(j\). There must be a witness for each of the \(2w\) chain directions, because the designated pairs are incomparable. A low and a high witness for the same point cannot occur together in one extension: all lower-chain points precede all upper-chain points.

Fix one extension \(E\) and two lower chains. The projected order of the \(4p\) elements of those two chains gives a lattice path of \(4p+1\) prefix-count vectors. If \(E\) supplies two low witnesses for a point, its two cut coordinates belong to this path: \(a\) must sit after the indicated prefix and before the next point in both chains. The same applies to the \(u\) coordinates and two upper chains when \(E\) supplies two high witnesses. These paths depend only on the restrictions of the extensions to the outer chains.

For a fixed \(t\) choose \(a_0,b\) independently uniformly in \(\mathbb F_p\). For distinct \(i,j\) the pair \((a_0+bi,a_0+bj)\) is uniform on \(\mathbb F_p^2\), because \(p>2w\). Thus each staircase excludes at most \((4p+1)/p^2\) of the profiles at that \(t\). Call a position bad if in any of the \(2w\) extensions a lower or upper pair of cut coordinates lies on its staircase. The expected number of bad positions on the single random diagonal \(t\mapsto x(a_0,b,t)\) is at most
\[
 p\cdot 2w\cdot 2\binom w2\frac{4p+1}{p^2}
 \le 20w\binom w2.
\]
No independence between diagonal positions is used. There is therefore one entire diagonal in the explicitly specified \(A\) with more than \(\binom{2w}{w}\) good positions.

At every good position no extension can provide two witnesses. Therefore every extension provides exactly one, each of the \(2w\) directions is witnessed once, and the set of low-witnessing indices has size \(w\). Two good positions \(t<t'\) have identical low-index sets. All their respective cuts strictly increase with \(t\), and these two distinct elements are ordered in the same way by every extension:
* In a common low extension use a witness of the earlier point \(a\), on its chain \(i\). Then \(a<_{E}L_{i,\ell_i(a)+1}\le_P L_{i,\ell_i(a')}<_{E}a'\).
* In a common high extension use a witness of the later point \(a'\), on its chain \(j\). Then \(a<_{E}U_{j,u_j(a')}<_{E} a'\), since \(u_j(a')>u_j(a)\).

The low/high direction need not stay on the same chain, only the set of low extensions must repeat. The forced comparison contradicts that \(A\) is an antichain. Hence \(\dim P\ge2w+1\), and Trotter's upper bound proves equality.

In \(X(w,h)\) the two families of outer chains are as above, but the middle antichain uses *every* possible lower initial segment and upper final segment, including empty and full segments. For \(h\ge2p\), restrict to the first \(2p\) points of each of the \(2w\) chains and retain the middle points from (1) with those same cuts. This is an induced \(P\). Dimension is monotone under restriction, so the same upper bound proves equality for \(X(w,h)\).
