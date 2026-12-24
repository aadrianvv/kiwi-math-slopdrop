# Primitive non-\(Q\)-polynomial schemes with regular \(Q\)-posets

Research draft, 19 December 2026. Independently checked; no external peer review.

**Theorem.** For every nonprime prime power \(q=p^m\ge8\), there is a primitive symmetric three-class association scheme on \(q^2\) points which is not \(Q\)-polynomial in any ordering, but which has a regular \(Q\)-poset with full successive incidence spans. This answers the existence question at the end of §2.1 of [William J. Martin, *Designs in Product Association Schemes*](https://users.wpi.edu/~martin/RESEARCH/pro.pdf#page=7) (preprint dated April 1998, published 1999, 16(3), 271–289). “\(Q\)-poset” here refers to Martin's singly ranked poset and a linear order of the four idempotents, not a poset of vector ranks adapted to a product of chains.

## 1. Scheme and obstruction to the \(Q\)-polynomial property

Use \(X=\mathbb F_q^2\), and write its additive characters as
\[
  \chi_a(x)=\exp\!\left(\frac{2\pi i}{p}\operatorname{Tr}_{q/p}(a\cdot x)\right),
  \qquad a\in\mathbb F_q^2 .
\]
Choose \(R\subset\mathbb F_q^\times\), a union of cosets of \(\mathbb F_p^\times\), with at least two elements and with at least two nonzero elements outside it. Such an \(R\) exists: for \(p\ge3\) take \(\mathbb F_p^\times\), and for \(p=2\) take any two distinct nonzero scalars. Partition the one-dimensional **dual** \(\mathbb F_q\)-directions into
- the two coordinate axes \(\mathcal L_1\);
- lines of slope in \(R\), denoted by \(\mathcal L_2\);
- all remaining lines, \(\mathcal L_3\).

For \(i=1,2,3\) let \(S_i\) be the union of the nonzero dual vectors in those lines; set \(S_0=\{0\}\). The \(i\)-th nonidentity relation of our symmetric scheme consists of pairs whose nonzero difference lies in a **primal** line perpendicular (for the \(\mathbb F_q\) dot product) to a line in \(\mathcal L_i\).

To verify the association scheme directly, write \(r_i=|\mathcal L_i|\). Its \(i\)-th adjacency matrix has character eigenvalue \(q-r_i\) on \(S_i\), \(-r_i\) on the other nonzero characters, and \(r_i(q-1)\) on constants. This follows by summing a character over each primal line minus zero: the contribution is \(q-1\) if perpendicular to the normal, and \(-1\) otherwise. The dot-product test is equivalent to triviality on the whole line by the nondegenerate field trace pairing. Thus the four matrices (including the identity) form a basis for the algebra of operators that are scalar on the four orthogonal character spans
\[
 V_i=\operatorname{span}_{\mathbb C}\{\chi_a:a\in S_i\}.
\]
In particular the partition matrices form a symmetric association scheme, with primitive idempotents \(E_i\) the corresponding orthogonal projections. The real eigenspaces are their real forms, since each \(S_i\) is closed under negation. Every nonidentity relation is connected: its generating set contains the nonzero vectors of at least two distinct primal lines, which span \(X\) additively. Any equivalence relation which is a union of scheme relations and contains a nonidentity relation is therefore universal, proving primitivity.

For any \(i\in\{1,2,3\}\), choose two of the different dual directions in \(\mathcal L_i\). Each \(c\in S_j\) with \(j\notin\{0,i\}\) can be uniquely written \(c=a+b\) on those two lines, with both summands nonzero. The entries of \(E_i\) are
\[
 E_i(x,y)=|X|^{-1}\sum_{a\in S_i}\chi_a(x-y).
\]
Its entrywise square consequently has a strictly positive coefficient on both of the other nonconstant projections, by character orthogonality and the displayed sum representations (all coefficients count ordered pairs, with no cancellation). But if \(E_i\) were the degree-one idempotent in a \(Q\)-polynomial ordering, its entrywise square would lie in the span of the constant, degree-one, and degree-two idempotents. This is impossible for every \(i\).

These schemes are classical affine-plane fusions of Latin-square type, an instance of the construction discussed in [van Dam–Muzychuk](https://pure.uvt.nl/ws/portalfiles/portal/1091270/37_amorphic.pdf#page=7). The new point is the ordinary ranked \(Q\)-poset below, not the existence of those underlying schemes.

## 2. A regular \(Q\)-poset

The bottom is the whole \(X\) and the top consists of its singletons. At rank 1 take all affine hyperplanes
\[
 H_a(u)=\{x:\operatorname{Tr}(a\cdot x)=u\},\qquad a\in S_1,\ u\in\mathbb F_p .
\]
Identify coincident subsets, equivalently choose one representative \(a\) per one-dimensional \(\mathbb F_p\)-line of axis normals. At rank 2 take all nonempty intersections
\[
 \{(x,y):\operatorname{Tr}(ax)=u,\ \operatorname{Tr}(by)=v\},
 \quad a,b\ne0,\quad b/a\in R,\quad u,v\in\mathbb F_p.
\]
Use reverse inclusion. The two constraint normals lie on the two coordinate axes, so they are independent over \(\mathbb F_p\), and all \(p^2\) affine translates occur. In particular all rows at a rank have the same size, namely \(q^2,q^2/p,q^2/p^2,1\).

Any rank-1 member has a rank-2 extension containing any of its points: choose a partner normal using any slope coset from \(R\), then fix the other right-hand side at that point. Each rank-2 member has both defining hyperplanes as parents, and no other rank-1 parent: the only axis normal directions in its two-dimensional conormal \(\mathbb F_p\)-plane are the two generating \(\mathbb F_p\)-lines. This proves that reverse inclusion is a graded poset with the stated ranks. It is also regular in the stronger sense of Martin §2.1. Put \(b_0=(q-1)/(p-1)\) and \(s=|R|/(p-1)\). Each hyperplane has \(s\) partner normal lines, thus \(sp\) rank-2 extensions and precisely \(s\) such extensions containing a given point of the hyperplane. Each point belongs to \(2b_0\) hyperplanes and \(b_0s\) rank-2 members (one affine translate per admissible choice of normals). The remaining lower/upper and interval counts are constant by the displayed sizes and these counts. There are \(1,2pb_0,p^2b_0s,q^2\) objects at the four ranks.

Finally, the indicators of all affine translates with a fixed conormal space \(U\) span exactly the characters with frequencies in \(U\): this is Fourier inversion on the additive quotient by its annihilator. At rank 1 the union of the conormals is precisely \(S_0\cup S_1\). A rank-2 conormal is
\[
 U=\{(\lambda a,\mu b):\lambda,\mu\in\mathbb F_p\}.
\]
Its axis frequencies are in \(S_1\); each mixed nonzero frequency has slope \((\mu/\lambda)(b/a)\in R\), so belongs to \(S_2\). Conversely each frequency in \(S_2\) lies in the conormal generated by its two separate coordinate components, and each axis frequency lies in some such plane using a partner slope from \(R\). Thus the row spaces of the incidence matrices with the top are exactly \(\bigoplus_{j=0}^iV_j\) for all four ranks, after taking real forms if desired. This proves the \(Q\)-poset axioms.

Martin's paper and [later *Design systems* work](https://doi.org/10.1090/dimacs/056/18) also study partially ordered idempotent indices, including product orders, which is not the singly ranked condition here. Targeted searches for answers to the literal §2.1 question and for \(Q\)-posets on amorphic schemes did not locate an exact prior for this construction.
