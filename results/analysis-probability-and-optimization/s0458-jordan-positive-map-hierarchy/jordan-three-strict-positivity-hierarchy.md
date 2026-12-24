# Every finite positivity level for the third Jordan block is strict after level two

Let \(J=e_{12}+e_{23}\) and \(\mathcal S=\operatorname{span}_{\mathbb C}\{I_3,J,J^*\}\). For every \(k\ge2\) there is a unital \(*\)-linear map \(\varphi_k:\mathcal S\to M_{k+1}\) that is \(k\)-positive but not \((k+1)\)-positive. Thus there is no finite matrix positivity test for complete positivity on this fixed three-dimensional operator system. Target dimension \(k+1\) is optimal: every \(k\)-positive map into \(M_k\) is completely positive, by vector compression at Schmidt rank at most \(k\). The companion note gives an explicit real rational \(3\times3\) image witnessing the \(k=2\) case; existence in all dimensions here follows from finite-dimensional convex separation, not an asserted explicit formula for \(\varphi_k(J)\).

## 1. Normalized cones and an irreducible point at every size

For a Hermitian \(H\in M_m\) and any \(T\in M_m\), a typical Hermitian element of \(M_m(\mathcal S)\) is
\[
 P_J(H,T)=H\otimes I_3-T\otimes J-T^*\otimes J^* .
\]
If positive, its \(H\) is positive semidefinite by compression to a fixed diagonal coordinate in the second factor. After adding \(\varepsilon I\) in the singular case, congruence by \(H^{-1/2}\otimes I_3\) reduces to \(H=I_m\). Flip the factors and eliminate the two endpoint diagonal blocks, whose couplings to the middle are \(T,T^*\). This gives
\[
 P_J(I_m,T)\succeq 0\quad\Longleftrightarrow\quad
 TT^*+T^*T\preceq I_m
 \quad\Longleftrightarrow\quad
 A^2+D^2\preceq I_m/2,\qquad T=A+iD,\quad A=A^*,\ D=D^*.
 \tag{1}
\]
Denote this last compact set of pairs by \(K(m)\). It is the usual wild disk, with its coordinates scaled by \(1/\sqrt2\).

Fix \(n\ge3\), let \(a=7/10\), \(b=1/10\), and define real symmetric matrices \(C,D\) on the path \(1,2,\ldots,n\). Put weight \(w_j\) on the edge \(\{j,j+1\}\) in \(C\) for odd \(j\) and in \(D\) for even \(j\), with zero in the other matrix. Here \(w_1=w_2=b\), and \(w_j=a\) for odd \(j\ge3\), \(w_j=b\) for even \(j\ge4\). At each endpoint put one diagonal entry in the matrix not using its incident edge, with the complementary weight (use \(a\) to complement \(b\), and \(b\) to complement \(a\)). No other entries are nonzero. Each matrix is a disjoint union of weighted \(2\times2\) exchanges, loops, and zeros; its square is diagonal. As \(a^2+b^2=1/2\),
\[
 I_n/2-C^2-D^2=(1/2-2b^2)e_{22},\qquad C e_2=b e_1,\qquad D e_2=b e_3 .
 \tag{2}
\]
Thus \((C,D)\in K(n)\) has rank-one defect.

The pair is irreducible. A projection commuting with \(C,D\) commutes with the defect in (2), so it either fixes or kills \(e_2\). This vector is cyclic for \(C,D\): recover \(e_1,e_3\) from (2) and then advance through the path, using the opposite color at each step. So the projection is \(I\) or zero.

The pair has no nontrivial dilation in the disk. In any such dilation write
\[
 \widetilde C=\begin{pmatrix} C&U\\ U^*&C_0 \end{pmatrix},\qquad
 \widetilde D=\begin{pmatrix} D&V\\ V^*&D_0 \end{pmatrix}.
\]
The top-left corner of the positive defect is \(I_n/2-C^2-D^2-UU^*-VV^*\). Consequently \(U,V\) have range in \(\mathbb C e_2\), and the top-left corner annihilates \(e_2^\perp\). A positive block matrix annihilates \((z,0)\) whenever the upper-left block annihilates \(z\); apply this to \(z\in e_2^\perp\) to conclude
\[
 P_{e_2^\perp}(CU+DV+UC_0+VD_0)=0.
\]
Only the first two terms survive the projection, and their ranges are in the independent lines \(\mathbb C e_1,\mathbb C e_3\), respectively. Hence \(U=V=0\). This proves the claimed dilation property directly, even for an infinite-dimensional extra block.

## 2. A strict finite-dimensional separator

Let \(k=n-1\). In the finite-dimensional real vector space of triples of \(n\times n\) Hermitian matrices, let \(\mathcal A\) be the compact set of triples
\[
 (W^*W,W^*A W,W^*D' W),\quad (A,D')\in K(j),\quad 1\le j\le k,\quad
 W:\mathbb C^n\to\mathbb C^j,\quad \operatorname{tr}(W^*W)=1 .
\]
It is a finite union of compact continuous images. Its ordinary convex hull is compact by Carathéodory. We claim the triple \((I_n,C,D)/n\) is not in this hull. Otherwise take a finite convex representation and absorb each coefficient and the factor \(n\) into the corresponding \(W\). The result is a family of maps \(V_i\) with \(\sum_i V_i^*V_i=I_n\) and
\[
 C=\sum_i V_i^*A_iV_i,\qquad D=\sum_i V_i^*D_iV_i,\qquad (A_i,D_i)\in K(j_i),\quad j_i\le k.
\]
Stacking the \(V_i\) gives an isometry identifying the pair with a compression of the direct sum of the pairs \((A_i,D_i)\). That direct sum belongs to the disk, so the compressed subspace reduces both operators by the dilation property. Hence \(V_i C=A_iV_i\), \(V_i D=D_iV_i\), and the self-adjointness implies \(V_i^*V_i\) commutes with both \(C,D\). By irreducibility it is scalar (its spectral projections commute). Since their sum is the identity some scalar is positive, which forces \(V_i\) to have rank \(n\), contradicting \(j_i\le k\).

Now strictly separate that triple from the compact convex hull by Hermitian trace coefficients \(H_0,H_1,H_2\). Subtract a multiple of \(I_n\) from \(H_0\) so that the trace pairing is nonnegative on \(\mathcal A\) and negative at \((I_n,C,D)/n\); all first coordinates in both sets have trace 1. For a matrix \(W=(W_{ai})\), put \(\operatorname{vec}(W)=\sum_{a,i} W_{ai}e_a\otimes e_i\). The trace pairing on a triple in \(\mathcal A\) equals
\[
 \big\langle \operatorname{vec}(W),\,
 (I_j\otimes H_0^{\mathsf T}+A\otimes H_1^{\mathsf T}+D'\otimes H_2^{\mathsf T})
 \operatorname{vec}(W)\big\rangle .
\]
Indeed, for the middle term the summation over \(a,b\) first gives \((W^*AW)_{i,l}\) and the coefficient is \((H_1)_{l,i}\). Testing all normalized \(W\) is exactly positivity of this pencil for all \(j\le k\). Its value on \(\operatorname{vec}(I_n)\) at \((C,D)\) is strictly negative. At \((A,D')=(0,0)\) it gives \(H_0^{\mathsf T}\succeq0\). Add an arbitrarily small positive identity to it to make it invertible without losing negativity at the specified target. Congruing by \(I_j\otimes (H_0^{\mathsf T})^{-1/2}\), using the adjusted \(H_0\), gives Hermitian \(G_1,G_2\) such that
\[
 I_j\otimes I_n+A\otimes G_1+D'\otimes G_2\succeq0\quad
 (j\le k,\ (A,D')\in K(j)),
 \tag{3}
\]
but it fails at \((C,D)\) at size \(n\).

Put \(X=-(G_1-iG_2)/2\) and \(\varphi_k(J)=X\), \(\varphi_k(J^*)=X^*\), \(\varphi_k(I_3)=I_n\). On normalized pencils in (1) its image is the pencil in (3), because \(X+X^*=-G_1\) and \(i(X-X^*)=-G_2\). The preceding congruence and continuity argument proves \(k\)-positivity on the full cone, not only normalized inputs. Failure at \((C,D)\) proves failure of \(n\)-positivity.

Finally, if a map into \(M_j\) is \(j\)-positive, test its amplified image on vectors in \(\mathbb C^m\otimes\mathbb C^j\): their support in the first factor has dimension at most \(j\). Compressing the original positive input to that support and using \(j\)-positivity (which implies all lower levels, by zero padding) proves complete positivity. This gives target-size optimality.

## 3. Exact relation to prior work

- [Dey–Dhang–Mukherjee, arXiv:2509.18027v1](https://arxiv.org/pdf/2509.18027v1), Lemma 5.2 gives (1) and Theorem 5.1 equates contractivity with 2-positivity. Their Example 4.11 (Example 4.10 in the accepted version) already rules out dilation into the equality locus for one \(3\times3\) matrix; their Theorem 4.7 proves that dilation for every \(2\times2\) matrix. In combination with the elementary compact separation in §2 these two facts alone already give an abstract (non-explicit) \(k=2\) obstruction. The companion note is a direct exact rational counterexample to their Conjecture 6.10; the additional content here is an irreducible boundary point in each dimension and a strict separation at every higher level.
- [Evert–Helton–Klep–McCullough, *Extreme points of matrix convex sets and dilation theory*](https://igorklep.codeberg.page/files/extreme05may2017v4.pdf), Lemma 7.2, gives the general boundary criterion proved directly for this family in §1. [Evert–Passer, arXiv:2507.20325](https://arxiv.org/pdf/2507.20325), Proposition 2.13, gives it for arbitrary numbers of self-adjoint coordinates. Neither of the checked sections states the all-size path family or the level-by-level Jordan-system consequence.
- The \(n=3\) path pattern is precisely the mechanism in [Hexagon, *The magic of free spheres*, arXiv:2611.00876](https://hexagonmath.org/pdf/2611.00876v1), Propositions 7.6–7.7, with different edge weights and coordinate labels; it is credited and is not new as a wild-disk boundary phenomenon. That work gives a fixed-size obstruction to a coordinate-preserving UCP map from the free sphere to the ball, not the higher-level strict hierarchy for \(\mathcal S\). The extension uses alternating colors and endpoint loops to grow the construction without either losing the rank-one defect or disjoining the cyclic vector.
