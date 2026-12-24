# The asymptotic Kühnel conjecture, including modulo-two joinpower embeddings

## Theorem and exact prior scope

Let \(k\ge1\), let \(n_0,\ldots,n_k\ge4\), and let \([n_0]*\cdots*[n_k]\) denote the join of \(k+1\) finite sets of these sizes (a simplex uses at most one vertex from each part). If it admits a \(\mathbb Z_2\)-embedding into a closed PL \(2k\)-manifold \(M\), then
\[
 \beta_k(M;\mathbb F_2)\ \ge\ \frac1{2^k}\prod_{j=0}^{k}(n_j-2). \tag{1}
\]
Here a \(\mathbb Z_2\)-embedding is a general-position map such that images of vertex-disjoint \(k\)-simplices meet an even number of times. No connectivity of \(M\) beyond that needed for the map is assumed. In particular, the \(k\)-skeleton \(\Delta_n^k\) of the \(n\)-simplex has no such map unless
\[
 \beta_k(M;\mathbb F_2)\ \ge\
 2^{-k}\left(\left\lfloor\frac{n+1}{k+1}\right\rfloor-2\right)^{\,k+1},
 \qquad n+1\ge4(k+1). \tag{2}
\]

This proves the full asymptotic mod-two Kühnel conjecture in [Skopenkov–Styrt, *Embeddability of joinpowers, and minimal rank of partial matrices*, arXiv:2305.06339v4, Conjecture 1.7(a)](https://arxiv.org/pdf/2305.06339v4#page=5), including its accompanying algebraic conjecture, and implies the original asymptotic embedding conclusion in [Dzhenzher–Skopenkov, *A quadratic estimation for the Kühnel conjecture on embeddings*, arXiv:2208.04188v8, Remark 1.4(d)](https://arxiv.org/pdf/2208.04188v8#page=4). For \(k\ge2\) in the latter's \((k-1)\)-connected closed manifold scope, the rational and mod-two middle Betti numbers agree: by the universal coefficient theorem \(H^k(M;\mathbb Z)\) is torsion-free, hence by Poincaré duality so is \(H_k(M;\mathbb Z)\), and \(H_{k-1}(M;\mathbb Z)=0\). For \(k=1\) the surface classification gives \(\beta_1(M;\mathbb F_2)\le b_1(M)+1\) (equality of the Betti numbers themselves only in the orientable case). Thus (2) proves the requested order for \(b_k\). It does not establish the sharp binomial-coefficient bound of Kühnel's 1994 Conjecture B (the latter manuscript's Conjecture 1.3) or the integral criterion in Skopenkov–Styrt's Conjecture 1.7(b). For \(k=1\) the asymptotic modulo-two statement is already covered by [Fulek–Kynčl, *\(\mathbb Z_2\)-genus of graphs and minimum rank of partial symmetric matrices*](https://arxiv.org/abs/1903.08637); the previous general algebraic bound in Dzhenzher–Skopenkov's Theorem 1.6 was quadratic. Their §6 records a separate claim from the Adiprasito / Adiprasito–Patáková route and specific published objections; the result here does not use that route. I did not find a prior proof of the stated mod-two exponent.

## 1. Translate the known obstruction to a tensor of bilinear forms

For each part let \(V_j=\{x\in\mathbb F_2^{n_j}:\sum_a x_a=0\}\), and write \(e_{a,b}=e_a+e_b\in V_j\) for distinct labels. A \(k\)-octahedron is the join of a pair from each part; associate to it \(e_{a_0,b_0}\otimes\cdots\otimes e_{a_k,b_k}\) in \(V=\bigotimes_j V_j\).

We prove (1) algebraically for every symmetric matrix \(A\) on the octahedra with the three properties in Skopenkov–Styrt, before their Theorem 1.5:
* **Independence:** \(A_{P,Q}=0\) when \(P,Q\) are vertex-disjoint, i.e. their pairs are disjoint in **every** part.
* **Additivity:** \(A_{P,Q}=A_{P',Q}+A_{P'',Q}\) whenever \(P=P'\oplus P''\) as sets of \(k\)-faces.
* **Non-triviality:** for every choice of a triple in each part and a distinguished vertex of each triple (together a face \(e\)), the sum of \(A_{P,Q}\) over the \(2^k\) unordered complementary pairs \(\{P,Q\}\) of octahedra in this join of triples whose only common \(k\)-face is \(e\) equals 1.

Indeed, for a \(\mathbb Z_2\)-embedding the matrix is the mod-two intersection Gram matrix of the images of these octahedral cycles in \(H_k(M;\mathbb F_2)\), so its rank is at most \(\beta_k\). This necessary direction, including non-triviality, is Dzhenzher–Skopenkov Lemma 1.8 and Theorem 1.9 with Remark 2.2(b), applied after relabeling on each join of triples. In particular it has no \((k-1)\)-connectivity hypothesis, unlike the converse in Skopenkov–Styrt Theorem 1.5. The same necessity can be used when the part sizes differ: embed each part in an equal-size label set for bookkeeping, or use the Gram matrix directly on the given complex; non-triviality is local to each join of triples (cf. Skopenkov–Styrt Remark 1.6(c)).

For each part choose a base label \(o\). The vectors \(e_{o,a}\), \(a\ne o\), form a basis of \(V_j\). Form the bilinear form \(B\) on \(V\) by taking \(A\) on products of these anchored basis pairs. In any one part the replacement \(\{a,b\}=\{o,a\}\oplus\{o,b\}\) gives a valid octahedral sum, with all other parts fixed. Thus additivity in the first argument and symmetry in the second show that \(A\) is exactly the evaluation of \(B\) on octahedra. In particular \(B\) is symmetric with \(\operatorname{rank}B=\operatorname{rank}A\), since the evaluation factors through \(B\) and its matrix on the anchored products is a submatrix of \(A\).

Let \(\mathcal M_j\) be all bilinear forms on \(V_j\) and \(W_j\subset\mathcal M_j\) those satisfying \(D(e_{a,b},e_{c,d})=0\) when the pairs are disjoint. A crucial elementary fact is that every \(D\in W_j\) is symmetric. In the anchored basis, for distinct non-base \(a,b,c\) the disjoint pair test \(\{o,a\},\{b,c\}\) makes \(D_{a,b}=D_{a,c}\); the reverse test likewise makes the off-diagonal entries of each column constant. Since there are at least three non-base labels, any two rows share an off-diagonal column, so all off-diagonal entries agree. The diagonal is unrestricted. Equivalently these are restrictions of diagonal forms on \(\mathbb F_2^{n_j}\), since the base coordinate contributes an all-ones matrix. Only symmetry and the disjoint-pair property will be used.

The independence of \(A\) is equivalent to
\[
 B\ \in\ \sum_{j=0}^k
 \mathcal M_0\otimes\cdots\otimes W_j\otimes\cdots\otimes\mathcal M_k. \tag{3}
\]
To see this, let \(D_j\subset V_j\otimes V_j\) be the span of the ordered products \(e_{a,b}\otimes e_{c,d}\) of disjoint pairs. Identifying \(\operatorname{Bil}(V,V)\) with \(\bigotimes_j\mathcal M_j\) by rearranging its tensor factors, independence says that \(B\) vanishes on \(\bigotimes_jD_j\). The restriction map is the tensor product of the surjections \(\mathcal M_j\to D_j^*\), whose kernels are \(W_j\). Its kernel is (3), by choosing linear complements.

## 2. A block-diagonal compression over a rational-function field

In each part choose two different anchor labels \(a_j,b_j\), and enumerate its remaining \(m_j=n_j-2\) labels \(c_{ji}\) for \(1\le i\le m_j\). Let
\[
 u_{ji}=e_{a_j,c_{ji}},\qquad v_{ji}=e_{b_j,c_{ji}}.
\]
For \(i\ne i'\), the crossed pairs \(u_{ji},v_{ji'}\) are disjoint, as are \(v_{ji},u_{ji'}\). No same-type disjointness is needed.
Work over \(F=\mathbb F_2(t_{ji}:1\le j\le k,\ 1\le i\le m_j)\), with independent indeterminates. Extending scalars does not change \(\operatorname{rank}B\). For \(j\ge1\) let \(U_j,V_j'\) be the column maps from \(F^{m_j}\) into the extended even-parity space with columns \(u_{ji}\) and \(t_{ji}v_{ji}\) respectively. In the zeroth part use the column maps \(U_0,V_0'\) with \(u_{0i},v_{0i}\), without scaling. Define on matrices
\[
 \Phi_0(D)=U_0^T D V_0',\qquad
 \Phi_j(D)=U_j^T D V_j'+(V_j')^T D U_j\quad (1\le j\le k),
 \qquad Z=(\Phi_0\otimes\cdots\otimes\Phi_k)(B). \tag{4}
\]
Expansion gives \(Z\) as a sum of \(2^k\) ordinary rectangular row/column compressions of \(B\); in particular
\[
 \operatorname{rank}_F Z\le 2^k\operatorname{rank}_{\mathbb F_2}B. \tag{5}
\]
For \(j\ge1\), \(\Phi_j\) annihilates \(W_j\): off-diagonal entries of both summands vanish by crossed-pair disjointness, and diagonal entries are the same by symmetry, so cancel. Also \(\Phi_j\) commutes with transpose. By (3) only terms with their \(W\)-factor in the zeroth coordinate can survive in (4), and \(\Phi_0(W_0)\) consists of diagonal matrices, by the same crossed-pair disjointness. Hence \(Z\) is block diagonal by the zeroth part's index.

Each diagonal block \(Z_i\) is itself symmetric. To see this without assuming the whole off-coordinate tensor decomposition is symmetric term by term, write \(C_i=B(u_{0i}\otimes\cdot,v_{0i}\otimes\cdot)\). Joint symmetry of \(B\) gives \(C_i^T=B(v_{0i}\otimes\cdot,u_{0i}\otimes\cdot)\). Thus \(C_i+C_i^T\) is the contraction of the zeroth coordinate by \(D\mapsto D(u_{0i},v_{0i})+D(v_{0i},u_{0i})\). This kills \(W_0\) by symmetry. Every other summand of (3) is killed by the corresponding \(\Phi_j\). As those maps commute with transpose, \(Z_i+Z_i^T=0\).

At the index \(\mathbf i=(i_1,\ldots,i_k)\), its diagonal entry is
\[
 (Z_i)_{\mathbf i,\mathbf i}=\prod_{j=1}^k t_{j,i_j}. \tag{6}
\]
In fact the \(2^k\) choices in (4) use in each remaining part one \(u_{j,i_j}\) and one \(t_{j,i_j}v_{j,i_j}\), giving the common product of scalars, times the sum over all unordered complementary pairs from the chosen triples meeting in the face formed by the chosen \(c_{ji}\)'s. Fixing the zeroth part to put \(u_{0i}\) in the row and \(v_{0i}\) in the column counts each unordered pair once. The latter sum is 1 by non-triviality.

## 3. Distinct square classes force full rank

The square subfield \(F^2\) is \(\mathbb F_2(t_{ji}^2)\), and the squarefree monomials in the indeterminates form a basis of \(F\) over \(F^2\). For the needed independence, clear denominators of a purported relation over \(\mathbb F_2(t_{ji}^2)\): each parity pattern of multidegrees of monomials comes from a unique squarefree monomial, so every polynomial coefficient must vanish. In particular the diagonal entries in (6) are linearly independent over \(F^2\).

For a symmetric matrix \(S\) in characteristic two and a vector \(x\), \(x^T Sx=\sum_\ell S_{\ell\ell}x_\ell^2\). If \(x\) belongs to the kernel of \(Z_i\), this sum is zero. The preceding independence forces each \(x_\ell^2=0\), hence \(x=0\). Every block \(Z_i\) is invertible. This argument deliberately uses the **imperfect** field \(F\); working over an algebraic closure would erase the square-class independence. Consequently \(\operatorname{rank}_F Z=\prod_{j=0}^k m_j\), which with (5) proves (1). Bound (2) follows by partitioning the \(n+1\) vertices into \(k+1\) parts of size at least \(\lfloor(n+1)/(k+1)\rfloor\) and restricting the map. For the equal-size conjecture at \(n=3\), one non-triviality equation already forces rank at least \(1\); the asymptotic conclusion is immediate from (1).
