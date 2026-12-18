# Minimum-radius signings of cycle bouquets: exact classification and a cactus obstruction

## 1. Scope and priority

For a finite simple signed graph, the objective here is the **maximum absolute adjacency eigenvalue**, not only the largest eigenvalue. A cycle's sign is the product of its edge signs; switching preserves these products and the spectrum.

In [Belardo–Cioabă–Koolen–Wang, *Open problems in the spectral theory of signed graphs*, ADAM 1 (2018 issue; published 2019), printed p.15, §3.5](https://adam-journal.eu/index.php/ADAM/article/download/1286/1057#page=15), Proposition 3.27 takes an even number of odd cycles of “pairwise equal length and opposite signs.” Immediately afterward: “Is the signature in Proposition 3.27 the one minimizing the spectral radius?” The preceding matching-polynomial cancellation holds for the common-hub interpretation, which we make explicit. In that interpretation the answer is yes, and Theorem A classifies the minimizing signatures for **arbitrary** cycle lengths and multiplicities. But the source does not explicitly specify how the cycles meet. If the phrase is read as allowing arbitrary cut-vertex gluings, the answer is no, even for four triangles, and even when each displayed opposite pair meets at one vertex (§4). We do not claim a solution of the unrestricted optimization Problem 3.18.

Signed Schwenk/Sachs expansions are already in the same paper, Theorems 2.1 and 2.4; the contribution is the exact minimization and rigidity, not the basic expansion or the paired bouquet's matching polynomial. [Belardo–Brunetti–Ciampella, *Unbalanced unicyclic and bicyclic graphs with extremal spectral radius*](https://www.dml.cz/bitstream/handle/10338.dmlcz/148913/CzechMathJ_71-2021-2_8.pdf#page=10) has a distinct fixed-order optimization over graphs and the bicyclic restriction. [Suvagiya, arXiv:2607.17343](https://arxiv.org/abs/2607.17343), studies a different fixed graph, the circulant with steps one and two. The [Nowicki–Eve November 2026 manuscript and verification release](https://huggingface.co/datasets/PureOne/yeonxiru-spectral-signings) claims hardness and an exact gap on a constructed bipartite class, distinct from this result. Targeted searches for the open question, cycle bouquets, signed friendship graphs and *solved-conjectures* did not locate the arbitrary-length classification. No priority is claimed for the elementary single-cycle case.

## 2. Exact bouquet theorem

A bouquet is a family of simple cycles with a common vertex o, pairwise disjoint outside o, and no other edges. We call them petals. Distinguish the sign of a petal from any chosen edgewise representative.

**Theorem A.** For any bouquet, every minimizing signature has negative sign on every even petal. For odd lengths ℓ in increasing order, let m_ℓ be the multiplicity and α_ℓ the number of positive petals minus the number of negative petals at that length.
* If all m_ℓ are even, the minimizing odd signatures are exactly α_ℓ=0 for every ℓ.
* Otherwise let L be the first odd length with m_L odd. Up to reversing all edge signs (which reverses all odd cycle signs and leaves even signs fixed), the minimizing odd signatures are exactly α_ℓ=0 for ℓ<L, α_L=1, and α_ℓ=−m_ℓ for ℓ>L.

In particular, later odd lengths are all opposite to the first unavoidable imbalance, even if their multiplicity would have allowed internal cancellation. The identities of equal-length petals are immaterial. The same classification holds if an arbitrary tree is attached to the bouquet at o (otherwise disjoint), for at least two petals; its edge signs may be chosen arbitrarily.

**Proof.** Let D_j(x)=det(xI−A(P_j)), where P_j is the unsigned path on j vertices. Thus D_0=1, D_1=x, and D_{j+1}=xD_j−D_{j−1}. Let R=max_ℓ ρ(P_{ℓ−1})<2. After switching, deleting the hub leaves one positive path per petal. For the ℓ-petal of sign s, its two incident edge signs can be taken as (1,s). For x>R its contribution to the Schur complement is the endpoint resolvent
\[
(1,s)\begin{pmatrix}
D_{\ell-2}(x)/D_{\ell-1}(x)&1/D_{\ell-1}(x)\\
1/D_{\ell-1}(x)&D_{\ell-2}(x)/D_{\ell-1}(x)
\end{pmatrix}\binom1s
=2\,\frac{D_{\ell-2}(x)+s}{D_{\ell-1}(x)}.
\tag{1}
\]
The matrix entries follow by deleting the end row and column for its diagonal cofactor, and expanding the corner cofactor along the unique path for its off-diagonal. Apply (1) also to −A, which changes a cycle sign by (−1)^ℓ. As the path blocks of both xI−A and xI+A are positive definite, their positive semidefiniteness is equivalent to
\[
x\ \ge\ B_s(x)+|F_\alpha(x)|,\qquad
B_s(x)=\sum_{\text{petals}}\frac{2D_{\ell-2}(x)}{D_{\ell-1}(x)}
+\sum_{\text{even petals}}\frac{2s}{D_{\ell-1}(x)},\quad
F_\alpha(x)=\sum_{\ell\ \mathrm{odd}}\frac{2\alpha_\ell}{D_{\ell-1}(x)}.
\tag{2}
\]
An attached tree contributes the same hub resolvent term to B_s for both signs, independently of its edge signs: the tree and its negative are switched to the same positive tree, and the hub-deleted tree is bipartite. For any competitor, x=ρ(A) is strictly larger than the norm of the hub-deleted tree, by the induced full tree's strict Perron interlacing (when the tree is nontrivial). Thus (2) applies at the competitor's radius with this optional term as well.

If the number m of petals is at least two, any signing has ρ(A)≥‖Ae_o‖≥√(2m)≥2. For every x≥√(2m), D_j strictly increases in j from D_0=1; indeed D_{j+1}−D_j=(x−2)D_j+(D_j−D_{j−1}) and D_1>D_0. For successive odd lengths we have, by the recurrence,
\[
\frac{D_{2j+2}(x)}{D_{2j}(x)}
=x^2-2-\frac{D_{2j-2}(x)}{D_{2j}(x)}
>x^2-3\ge2m-3\ge m-1\qquad(j\ge1).
\tag{3}
\]
Thus the sign of F_α is the sign of its first nonzero coefficient: that coefficient has modulus at least 1, and the sum of absolute later coefficients is at most m−1. For any two distinct feasible α, their differences have even coordinates (fixed multiplicity parity). The first nonzero difference has modulus at least 2, and the later differences have combined absolute value at most 2(m−1). The same factor (3) therefore orders F_α strictly by the lexicographic order of α, uniformly for every x≥√(2m).

Orient a nonzero α by global reversal so its first nonzero entry is positive. Minimizing |F_α(x)| then means choosing the lexicographically least such vector (or zero if possible). This gives exactly the two rules of the theorem, independently of x. Every even sign independently minimizes B_s precisely when it is negative. For a competitor whose signature violates either rule, use x=its actual radius. Its Schur inequality (2) holds there, whereas the specified signing satisfies it strictly. Both xI±A_opt are positive definite by the same Schur analysis, so its radius is strictly smaller. If all rules hold, the two scalar Schur expressions, up to exchange, are the same at every admissible x, so all permitted signings tie.

For m=1 and no attached tree, the cycle of sign s has eigenvalues 2 cos θ with e^{iℓθ}=s (switch all but one edge positive and use a Fourier eigenvector with the twisted boundary). If ℓ is odd the signs have the same radius 2; if ℓ is even the negative sign uniquely wins, with radius 2 cos(π/ℓ)<2. The empty bouquet is a single vertex. This proves Theorem A.

For the all-odd paired bouquet, the known matching-polynomial assertion follows directly from Sachs: at most one full cycle occurs in an elementary figure, since they all contain o; paired cycles of equal lengths have the same path-complement matching polynomial, and their contributions cancel. Theorem A adds optimality and necessity of equal counts at each length.

## 3. A tree with paired petals at many sites

**Theorem B.** Start with any finite tree T and attach petals at arbitrary vertices of T, all otherwise disjoint from T and each other. Suppose that at each vertex separately, each odd length has even multiplicity. Then the full list of minimizing signatures is: every even petal negative, and the positive and negative odd-petal counts equal at every site and every odd length. Tree edge signs are arbitrary.

The case with no petals is just switching a tree; the graph consisting of a cycle alone was covered above. In all remaining cases the radius of every signing is strictly greater than R=max_ℓ ρ(P_{ℓ−1}). Indeed choose a longest petal and one exterior neighbor of its hub (if present, and outside that cycle). The induced subgraph on their union is that petal and a leaf. The signed cycle has radius at least that of its hub-deleted path by interlacing, and has an eigenvector for an eigenvalue with maximal absolute value nonzero at its hub: use the real part of the Fourier eigenvector in the preceding single-cycle argument, starting at the hub. In the displayed induced subgraph, adding a sufficiently small signed coordinate at the leaf to this vector makes the absolute Rayleigh quotient strictly larger, by the nonzero linear term. Such an exterior neighbor exists unless the whole graph is the one cycle; the network construction excludes every extra edge from it to the cycle. This yields the strict bound by principal interlacing.

Switch the backbone edges all positive, and for −A switch them again using the bipartition of T. The contribution (1) acts diagonally at each attachment site and is invariant under switching there. Write B_0(x) for the diagonal matrix of the even-negative baseline B_s from (2) at each site, and let \(\lambda\) be the radius of any prescribed balanced signing. The two Schur complements at x=λ of this signing coincide with \(S=\lambda I-A(T)-B_0(\lambda)\), which is positive semidefinite and singular. It has a strictly positive kernel vector v: the top eigenvalue of the irreducible nonnegative shift \(A(T)+B_0(\lambda)+cI\) is \(\lambda+c\), with a positive Perron vector; a singleton is immediate.

For any other signing the two Schur complements at x=λ are \(S-\Delta\pm F\), with \(\Delta\ge0\) diagonal from any wrongly positive even petals, and F diagonal given by (2)'s odd sums. If its radius is at most λ, both are PSD. Testing their mean at v forces \(\Delta=0\) since v is entrywise positive. Then each of the two PSD forms separately vanishes at v, so both matrices kill v and Fv=0. Consequently F=0 at each site. At a site with odd petals its petal count m_o≥2 by the hypothesis; by the row norm λ≥√(2m_o), and (3) implies its odd coefficients must all vanish. This proves that only the stated signatures can tie or beat λ, and the ones satisfying the rule tie by the same Schur matrices.

## 4. Four paired triangles not at one hub

Take the central triangle with vertices a,b,c and edges all positive. Attach one triangle to a and two to b, each with two private vertices. Thus the graph is the union of four triangles and has nine vertices. In signature B take the a-petal negative and the two b-petals opposite. In signature A take the a-petal positive and the two b-petals negative. Each has two positive and two negative triangles. In B one can even specify intersecting pairs: the central triangle pairs with the a-petal at a, and the two b-petals pair at b.

Set x=14/5. Denote the respective local signed imbalances by (α,β), hence (1,−2) for A and (−1,0) for B. To test \(xI-w A_{\sigma}\), \(w=\pm1\), eliminate the three private paths P_2 and the central vertex c. All eliminated blocks are positive definite (their spectra are those of P_2 or of the isolated vertex). The remaining two-by-two Schur matrix has
\[
d_a=x-\frac1x-\frac{2(x+w\alpha)}{x^2-1},\qquad
d_b=x-\frac1x-\frac{2(2x+w\beta)}{x^2-1},\qquad
h=-w-\frac1x
\]
as its diagonal entries and off-diagonal entry. Multiply the matrix by 11970 to get the following integer certificate.

| signature | w | first diagonal | second diagonal | off-diagonal | determinant |
|---|---:|---:|---:|---:|---:|
| A | +1 | 15941 | 16641 | −16245 | 1374156 |
| A | −1 | 22941 | 2641 | 7695 | 1374156 |
| B | +1 | 22941 | 9641 | −16245 | −42725844 |

Both A matrices are positive definite and B's + test is indefinite. Therefore ρ(A)<14/5<ρ(B). In particular, globally equal counts, even with intersecting opposite pairs, are insufficient when the petals are arranged in a general cactus. This example is not needed for, and does not contradict, the common-hub matching-polynomial case.