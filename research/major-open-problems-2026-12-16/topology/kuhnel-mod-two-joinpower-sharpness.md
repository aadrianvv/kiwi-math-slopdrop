# Sharp modulo-two Kühnel bounds for joinpowers with even part sizes

Companion to *The asymptotic Kühnel conjecture, including modulo-two joinpower embeddings*. Let \(k\ge1\), \(n_0,\ldots,n_k\ge4\), and write \(s_j=2\lfloor(n_j-1)/2\rfloor\) (equal to \(n_j-2\) if \(n_j\) is even, and to \(n_j-1\) if it is odd). For the join \(X=[n_0]*\cdots*[n_k]\), let \(b(X)\) be the minimum mod-two middle Betti number among closed PL \(2k\)-manifolds admitting a \(\mathbb Z_2\)-embedding of \(X\). Then
\[
 2^{-k}\prod_{j=0}^k(n_j-2)\ \le\ b(X)\
 \le\ 2^{-k}\prod_{j=0}^k s_j .
\tag{1}
\]
Thus the companion lower bound is exact for all even part sizes, and has the sharp leading constant for arbitrary part sizes with \(\min_j n_j\to\infty\) and \(k\) fixed. The same two bounds apply to the minimum rank of a symmetric independent additive non-trivial matrix indexed by the octahedra. The upper bound is a \(\mathbb Z_2\)-embedding result only, not an ordinary embedding theorem.

**Proof.** The lower bound is the companion theorem (with common anchors). For the upper bound let \(V_j\subseteq\mathbb F_2^{n_j}\) be the even-parity subspace. Its coordinate dot product \(J_j\) is alternating on \(V_j\). The orthogonal complement of \(V_j\) in the ambient space is the all-ones line, so its radical has dimension one when \(n_j\) is even and zero otherwise. Therefore \(\operatorname{rank}J_j=s_j\). Choose a direct sum of its radical and a symplectic basis for the remaining \(s_j\)-space; in coordinates \(V_j=X_j\oplus Y_j\oplus\operatorname{rad}J_j\), let \(N_j\) pair \(X_j\) in the first argument with \(Y_j\) in the second by the identity matrix and vanish on all other summand pairs. Then \(N_j+N_j^{\mathsf T}=J_j\), \(\dim X_j=\dim Y_j=s_j/2\), and \(\operatorname{rank}N_j=s_j/2\).

On \(V=\bigotimes_{j=0}^k V_j\), put
\[
 B=\bigotimes_{j=0}^k N_j+\left(\bigotimes_{j=0}^k N_j\right)^{\mathsf T}.
\tag{2}
\]
The only nonzero summand pairs of (2) are the identity and its transpose between \(\bigotimes_j X_j\) and \(\bigotimes_jY_j\). Consequently \(B\) is alternating and its rank is \(d=2\prod_j(s_j/2)=2^{-k}\prod_j s_j\). An octahedron with constituent pairs \(P_j=\{a_j,b_j\}\) gives the tensor \(p=\bigotimes_j(e_{a_j}+e_{b_j})\); set \(A_{P,Q}=B(p,q)\). These tensors span \(V\) (anchored pairs form a basis in each factor), so \(A\) has rank \(d\). Additivity holds because the tensor assignment is exactly the mod-two top-simplex chain of the octahedron, under identification of the ambient top-chain space with the ambient coordinate tensor product.

If \(P,Q\) are vertex-disjoint, all coordinate vectors \(p_j,q_j\) have disjoint supports and \(J_j(p_j,q_j)=0\). Thus \(N_j(p_j,q_j)=N_j(q_j,p_j)\) in each factor, and the two products in (2) cancel. For non-triviality, fix three vertices in each part and one common vertex in each, defining the common face. The two pairs using the common vertex in part \(j\) give vectors \(u_j,v_j\) with \(J_j(u_j,v_j)=1\). Fix \(p_0=u_0,q_0=v_0\) so every unordered complementary octahedron pair is counted exactly once (arbitrary swaps in the other \(k\) coordinates). Summing (2) over those choices yields
\[
 \bigl(N_0(u_0,v_0)+N_0(v_0,u_0)\bigr)
 \prod_{j=1}^k \bigl(N_j(u_j,v_j)+N_j(v_j,u_j)\bigr)=1.
\]
This is exactly the required parity for each chosen face and triple tuple.

For the geometric upper bound take \(M=\#_{d/2}(S^k\times S^k)\), closed, orientable and PL, with the connected sum understood as the orientable genus-\(d/2\) surface when \(k=1\). It is \((k-1)\)-connected, including \(k=2\): for \(k\ge2\) the punctured summands, separating \(S^{2k-1}\) gluing, van Kampen and Mayer–Vietoris give simple connectivity and vanishing reduced homology below \(k\), so iterated Hurewicz gives the assertion. Its mod-two middle intersection form is hyperbolic of dimension \(d\), from the two product-factor classes in each summand (their integer ordered signs are immaterial modulo two). Quotient \(V\) by the radical of \(B\) to obtain the same hyperbolic form; the quotient coordinates of all octahedral tensors give a \(d\)-row matrix \(Y\) with \(A=Y^{\mathsf T}\Omega_M Y\).

The precise converse of [Skopenkov–Styrt, *Embeddability of joinpowers, and minimal rank of partial matrices*, arXiv:2305.06339v4, Theorem 1.5 and Remark 1.6(c), PDF p. 5](https://arxiv.org/pdf/2305.06339v4#page=5) assumes a closed \((k-1)\)-connected PL manifold, and explicitly includes unequal part sizes at least three. It gives a \(\mathbb Z_2\)-embedding into this \(M\). For \(k=1\), the older exact graph genus results already give the even-part examples, and the original paper's graph criterion likewise applies. A bounded search found no previous rank-\(d\) all-dimensional construction or matching leading constant for higher-dimensional joinpower \(\mathbb Z_2\)-embeddings; the converse and its intersection-form normalizations are entirely prior. No claim of new ordinary embeddings or of exact mixed-parity constants is made.