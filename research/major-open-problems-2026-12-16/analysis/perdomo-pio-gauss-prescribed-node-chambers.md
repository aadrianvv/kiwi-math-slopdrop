# Exact positive Gauss-type quadrature with arbitrarily many prescribed nodes

Research manuscript. The root-free tests, exact chamber structure and primary scope have been independently checked within the project. Let \(\mu\) be a finite positive measure of infinite support on a compact interval \([a,b]\), \(a<b\). Fix \(n\ge1\), \(0\le k\le n\), and distinct prescribed nodes \(a<\xi_1<\cdots<\xi_k<b\). Set \(m=n-k\) and \(D=2n-k-1=n+m-1\). We characterize the positive \(n\)-node rules, with distinct nodes in \([a,b]\), containing the prescribed nodes and exact through degree \(D\). This is the Gauss-type **parameter-count degree**; some exceptional prescribed sets allow higher exactness, which is not excluded.

1. An exact moment-based test, requiring only moments through degree \(D\), is given by one linear system of order at most \(\min(k,m)\) and positive (semi)definiteness tests of order at most \(k\). It applies without genericity and checks internality without locating any of the free nodes. If a positive rule exists, it is unique.
2. If all \(n\) nodes must lie in \((a,b)\), the admissible set of ordered prescribed \(k\)-tuples has exactly \(\binom nk\) connected components, labelled by the \(k\) positions occupied in the full sorted node list. Each component is real-analytically diffeomorphic to the **same** nonempty open convex \(k\)-dimensional set of tail Jacobi parameters. If the unprescribed nodes may also be endpoints, the component count remains the same, and each component is homeomorphic to a nonempty convex parameter domain (with some weak boundary inequalities).

**Source and priority.** Perdomo Pío's [2012/13 thesis, Open Problem 1](https://riull.ull.es/xmlui/bitstream/handle/915/49/Francisco%20Jos%C3%A9%20Perdomo%20P%C3%ADo.pdf?isAllowed=y&sequence=1#page=184) asks for the characterization with any number of interior prescribed nodes. [Bultheel–Cruz-Barroso–Van Barel (2010)](https://doi.org/10.1007/s10092-009-0013-x), with their [2013 erratum](https://doi.org/10.1007/s10092-013-0086-4), treat one and two such nodes, also with fixed endpoints. [Bultheel–Cruz-Barroso–González-Vera–Perdomo Pío (2010), Theorem 1.2](https://nalag.cs.kuleuven.be/papers/ade/JAEN/preprint.pdf#page=2) explicitly gives the signed-orthogonality condition for all \(k\); it is the starting point, not the new conclusion. The novelty sought is the root-free positive/internal moment test and the full chamber geometry. Targeted checks for arbitrary prescribed-node characterizations, all-\(k\) Jacobi inverse domains and chamber results did not locate either exact conclusion. This is not the unit-circle or rational-quadrature problem.

## 1. Exactly one candidate, with a smaller alternative system

Write \(A(x)=\prod_i(x-\xi_i)\) and \(L(p)=\int p\,d\mu\). The nodal polynomial, if a rule exists, is \(F=Aq\) for a monic free-node polynomial \(q\) of degree \(m\). Exactness through \(D\) gives
\[
 L(Aq p)=0 \qquad(\deg p\le m-1).
\tag{1}
\]
Conversely, whenever (1) holds, the quotient functional
\[
 \mathcal L_F(u)=L(u\bmod F)
\tag{2}
\]
agrees with \(L(u)\) for every \(\deg u\le D\), by division by \(F\) and (1). Here remainders have degree \(<n\). This is the classical orthogonality reduction.

Form the signed \(m\times m\) moment matrix \(H=(L(Ax^{i+j}))_{0\le i,j<m}\). If a positive rule exists, each summand in \(H\) is evaluated exactly. Prescribed nodes give zero; the free nodes give \(H=V\operatorname{diag}(w_j A(x_j))V^{\mathsf T}\), where \(V\) is their square Vandermonde and all \(w_j A(x_j)\ne0\). Thus \(H\) is invertible, including the vacuous case \(m=0\). Reject singular \(H\); otherwise (1) determines the coefficients of \(q\) uniquely by an \(m\times m\) linear solve. The right side has degree at most \(D\).

Equivalently, project onto \(\mathcal P_{m-1}\) in the original moment inner product, with zero projection if \(m=0\). Write
\[
 R_j=x^j-\operatorname{proj}_{\mathcal P_{m-1}}x^j\quad(m\le j\le n),
 \qquad F=R_n+\sum_{j=m}^{n-1}c_jR_j .
\]
All these projections use only degree \(\le n+m-1\). The \(k\times k\) interpolation system \(F(\xi_i)=0\) is invertible if and only if \(H\) is. Indeed the homogeneous kernel corresponds precisely to polynomials \(A p\), \(\deg p\le m-1\), orthogonal to \(\mathcal P_{m-1}\); the \(R_j\), \(m\le j<n\), form the basis of that orthogonal complement in degree \(<n\). Thus choose the smaller system once the original measure-dependent projections have been computed. This alternative means the unknown-node solve does not need moments above the tested degree even when \(k\) is small.

## 2. Positive weights and node location from small Schur blocks

On remainders of degree \(<n\), use \(\mathcal L_F\) of (2) to form the symmetric bilinear matrices
\[
 G(u,v)=\mathcal L_F(uv),\quad
 G_a(u,v)=\mathcal L_F((x-a)uv),\quad
 G_b(u,v)=\mathcal L_F((b-x)uv).
\]
If all nodes must lie in \((a,b)\), the exact test is \(G_a\succ0\), \(G_b\succ0\), which implies \(G\succ0\). If free nodes may include endpoints the exact test is
\[
 G\succ0,\qquad G_a\succeq0,\qquad G_b\succeq0.
\tag{3}
\]
Necessity follows from summing squares at the distinct nodes with positive weights; polynomials of degree \(<n\) give all evaluation vectors by interpolation.

For sufficiency interpret \(G\) as an inner product on \(\mathbb R[x]/(F)\). Multiplication by \(x\), denoted \(X\), is self-adjoint because \(G(Xu,v)=G(u,Xv)\) in the quotient. It has cyclic vector \(1\) since \(1,X1,\ldots,X^{n-1}1\) span. Hence \(X\) has simple real spectrum and each spectral projection of \(1\) is nonzero. Its characteristic/minimal polynomial is \(F\), and the squared norms of its spectral projections of \(1\) are positive weights. By \(G_a\) and \(G_b\), the spectrum is in the stated interval (strict or closed respectively). The resulting measure integrates every polynomial as \(\langle1,p(X)1\rangle=\mathcal L_F(p)\) and so agrees through \(D\). This also proves uniqueness: \(q\) was unique and the weights of a rule on distinct known nodes are uniquely determined by the first \(n\) moments.

In the monomial basis of degrees \(0,\ldots,n-1\), each row of \(G_a,G_b\) with index \(0,\ldots,m-1\) is unchanged from the original moment form, since every polynomial in that row has degree \(\le n+m-1\). The leading \(m\times m\) blocks are positive definite by infinite support of \(\mu\); for either endpoint test use their \(k\times k\) Schur complement. For \(G\) even the degree-\(m\) row and column are unchanged when \(k\ge1\), and the residual block has order \(k-1\). If \(k=0\) all forms are unchanged, and if \(m=0\) the relevant leading block may be empty. Thus all positivity and internality tests use positive (semi)definiteness of blocks of order at most \(k\), with entries rational in the prescribed nodes on the nonsingular domain and using only the given moments. There is no need to first find or separate roots. If higher exactness for a particular admissible tuple is of interest, it is checked by the further consecutive conditions \(L(F x^j)=0\) beyond (1) (and impossible through \(2n\), since \(L(F^2)>0\)).

## 3. All chambers and their exact topology

Scale \(\mu\) to a probability measure for this section. Represent a rule by its Jacobi matrix \(J\), of size \(n\), with real diagonal \(a_0,\ldots,a_{n-1}\) and positive off-diagonal \(b_1,\ldots,b_{n-1}\) between sites \(j-1,j\). Its spectral measure at the first vector \(e_0\) is the normalized quadrature. Conversely, the usual Gram–Schmidt procedure in the positive \(n\)-point measure gives its unique such matrix: multiplication by \(x\) is tridiagonal in orthonormal polynomials with positive leading coefficients.

The moment \(\langle e_0,J^r e_0\rangle\) is a sum over walks of length \(r\) from 0 to 0 on the Jacobi path, allowing holding steps. The entry \(b_j\) first appears at \(r=2j\), with contribution \((b_1\cdots b_j)^2\) from the unique shortest excursion; \(a_j\) first appears at \(r=2j+1\), with contribution \(a_j(b_1\cdots b_j)^2\) from the unique shortest excursion with one hold at \(j\). The other terms at each of these first appearances involve only earlier entries (ordered \(a_0,b_1,a_1,b_2,\ldots\)). Positivity of \(b_j\) makes their recursive determination unique. Thus equality with \(\mu\)'s moments through \(D\) is exactly fixing the first \(D=2n-1-k\) Jacobi entries in this order; the remaining \(k\) entries are free tail coordinates.

In these \(k\) affine coordinates, define
\[
 \mathcal U=\{b_j>0\text{ for all }j,\quad aI<J<bI\}.
\]
It is open and convex because the endpoint inequalities are strict linear matrix inequalities in the tail entries. It is nonempty: the \(n\times n\) initial Jacobi section for \(\mu\) agrees with the required moments by the same walk argument, and its endpoint forms are positive definite because \(\mu\) has infinite support. In particular this is a full-dimensional convex domain in \(\mathbb R^k\), with the usual one-point interpretation for \(k=0\).

For every \(k\)-subset \(I\subseteq\{1,\ldots,n\}\), let \(\Phi_I\) send a tail in \(\mathcal U\) to the eigenvalues at the sorted positions in \(I\). The eigenvalues are simple and real-analytic in the parameters, so this map is analytic. It is injective by the uniqueness proved in §§1–2. Its inverse is locally analytic: at any image tuple the signed moment system is nonsingular, giving analytic coefficients of \(F\) nearby. Each of its simple real roots continues analytically and remains simple real within a sufficiently small real neighborhood. The weights from the Vandermonde solve then continue analytically and stay positive, and the roots stay strictly inside. The roots \(\xi_i\) keep the same positions by the positive gaps. Reconstructing the Jacobi data by Gram–Schmidt (with positive normalizations) is analytic in these roots and weights. This gives the analytic inverse and proves that each image is open.

The images cover all admissible tuples and are disjoint: a tuple in two images would determine the same positive rule and then the same positions. Each image is connected by convexity and nonempty by the initial-section example. As a finite disjoint open covering, these images are exactly the connected components. This proves the claimed chamber count and diffeomorphisms.

For the convention allowing free nodes at endpoints, replace \(aI<J<bI\) by \(aI\le J\le bI\). Keep the lower endpoint inequality strict if \(1\in I\), and the upper one strict if \(n\in I\); this is exactly the requirement that the selected nodes, not necessarily all nodes, are interior. This domain is convex and contains \(\mathcal U\). The same locally analytic reconstruction on an ambient neighborhood of each feasible tuple is available, with real simple roots and positive weights there, although some nearby roots may fall outside the permitted interval. In particular it is continuous on the feasible relative domain, and the selected positions cannot change along sufficiently small feasible perturbations. Each position image is thus relatively open, and the finite disjoint connected images are again exactly the components, homeomorphic to their convex tail domains.
