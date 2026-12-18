# Exact eigenvalue atoms for sparsely randomized Jacobi matrices

Research draft, 18 December 2026. Let \(H\) be a finite real symmetric Jacobi matrix, with arbitrary deterministic nonzero hoppings and arbitrary deterministic diagonal entries apart from sites \(i_1<\cdots<i_m\), with \(m\ge1\). At these sites the diagonal values \(V_j\) are independent; each of their laws has two distinct atoms of mass at least \(\eta>0\) each. Write \(S_j\) for the deterministic Dirichlet submatrix on the sites strictly between \(i_j,i_{j+1}\), \(1\le j<m\). There are also two exterior deterministic submatrices \(S_0,S_m\) before the first random site and after the last. An empty submatrix has no eigenvalues and characteristic polynomial one.

**Theorem.** For a prescribed energy \(E\), put
\[
 k(E)=\#\{1\le j<m:E\notin\sigma(S_j)\}.
\]
There is \(c_\eta>0\), independent of the lengths and coefficients, so that if \(k(E)>0\),
\[
 \mathbb P\{E\in\sigma(H)\}\le \exp(-c_\eta k(E)).
 \tag{1}
\]
If \(k(E)=0\), the exact alternatives are:
- both exterior submatrices have \(E\) as an eigenvalue: \(E\) is an eigenvalue for every realization;
- exactly one has \(E\) as an eigenvalue: \(E\) is never an eigenvalue;
- neither has \(E\) as an eigenvalue: the eigenvalue event is one explicit affine equation in the \(m\) independent diagonal values, with all \(m\) coefficients nonzero. Its probability is at most \(C_\eta/\sqrt m\), and this order is attained.

In particular, the deterministic common characteristic divisor is exactly the gcd of the characteristic polynomials of the interior and exterior spacer matrices (with simple roots). For bounded integer coefficients, one obtains an unconditional \(O(\sqrt K)\) factor exclusion with exponential failure \(e^{-cK}\) on irreducible types nonresonant in at least \(K\ge1\) interior spacers; in particular, if the internal spacers have length at most \(h\), this excludes all factors of degrees between \(h+1\) and \(c\sqrt{m-1}\).

**Prior and scope.** [Macera–Sodin, *Anderson Localisation for Quasi-One-Dimensional Random Operators*, Remark 1.4](https://doi.org/10.1007/s00023-022-01191-z), gives an exponential near-energy Wegner estimate in the stationary setting (in particular \(W=1\), hopping one, nonconstant iid potential with a moment). The iid fixed-atom bound and elementary \(\sqrt n\) factor-exclusion consequence (on the odd interval volumes stated there) are therefore not claimed as new. [Carmona–Klein–Martinelli 1987, Theorem 4.1](https://doi.org/10.1007/BF01210702), gives earlier estimates with \(n^\beta\), \(0<\beta<1\); [Gorodetski–Kleptsyn, *Non-stationary Anderson Localization*, Theorem 1.1 and §2](https://arxiv.org/abs/2403.15970), studies nonstationary fully random sites and transfer large deviations with moment and irreducibility hypotheses. [Jitomirskaya–Schulz-Baldes–Stolz, random polymer models](https://arxiv.org/abs/math-ph/0405024), studies commuting elliptic transfer anomalies, not the finite exact-atom classification here. [Bary-Soroker–Garzoni–Sodin, Theorem 1](https://arxiv.org/pdf/2502.17218#page=2), proves full iid tridiagonal irreducibility conditional on ERH; the factor statement here is unconditional, for deterministic spacers, and not full irreducibility. The point here is the exact nonresonant-spacer count, no size/spacing/uniform-coefficient hypotheses in (1), and the terminal affine equation at total internal resonance. Targeted literature and direct Davis repository searches of the primary identifier and decimated/spacer terms found no exact result of that scope.

## 1. Transfer matrices and informative spacers

Let \(t_i\) be the hopping from sites \(i\) to \(i+1\), using arbitrary nonzero artificial hoppings at the two external boundaries. For diagonal \(d_i\), advance the state \((u_i,t_{i-1}u_{i-1})^{\mathsf T}\) by
\[
 A_i(d_i)=
 \begin{pmatrix}(E-d_i)/t_i&-1/t_i\\ t_i&0\end{pmatrix}.
 \tag{2}
\]
The eigenvalue event is that the total product sends the projective first coordinate line to the second. For a deterministic chain \(S_j\), denote its ordered transfer product by \(B_j\), taking \(B_j=I\) for the empty chain. Then \((B_j)_{11}=0\) exactly when \(E\in\sigma(S_j)\), by the same nonzero-seed Dirichlet recursion on that chain.

Consider the block from one random site to the next across \(B_j\), with \(E\notin\sigma(S_j)\). For the two endpoint atoms retain their four possibilities. Relative to the baseline product \(G_{00}=A_{i_{j+1}}(a')B_jA_{i_j}(a)\), changing just the first value yields \(L=G_{00}^{-1}G_{01}=\begin{pmatrix}1&0\\b-a&1\end{pmatrix}\). Changing just the second yields \(M=G_{00}^{-1}G_{10}=(B_jA_{i_j}(a))^{-1}L'(B_jA_{i_j}(a))\), with \(L'\) the analogous second shear. Each shear is nontrivial. Their fixed points in the complex projective line are distinct because \(A_{i_j}(a)e_2\) spans \(e_1\) and \(B_je_1\) does not span \(e_2\).

Two parabolic projective transformations with distinct fixed points generate a nonamenable group: after conjugating the fixed points to \(0,\infty\), they are upper/lower unipotents, and sufficiently high powers act by ping-pong between \(|z|<1\) and \(|z|>1\) (including \(\infty\)). Thus their lifts \(L,M\) in \({\rm SL}_2(\mathbb C)\) are not virtually solvable. [Breuillard, *A strong Tits alternative*, Theorem 1.1](https://arxiv.org/pdf/0804.1395#page=1) gives two free generators of word length at most the universal \(N(2)\) in \(\{L^{\pm1},M^{\pm1}\}\), independent of \(a,b,a',b',E\), or the intervening transfer. Their images remain free in the projective action: a nontrivial free word cannot map to a scalar \(\pm I\) as that would give an element of finite order.

For the counting-space permutation representation \(\rho\) on \(\ell^2(\mathbb P^1(\mathbb C))\), the average of the four operators at the free generators and their inverses has quadratic form at most \(\sqrt3/2\) times the norm squared. To see this, on each orbit the stabilizer in the free subgroup is amenable, as a subgroup of the triangular group. The quasi-regular representation is weakly contained in the regular one: given a finitely supported vector on cosets, lift each occupied coset by the same normalized indicator of a large finite Følner set of its stabilizer, translated by a fixed representative of that coset. The pairings with the four generators converge because the finitely many representative corrections are fixed elements of the stabilizer. In the regular representation the \(4\)-regular tree has adjacency norm at most \(2\sqrt3\): orient toward an end so each vertex has one parent and three children, and apply \(2|ab|\le |a|^2/\sqrt3+\sqrt3|b|^2\) with \(a\) at the parent. Summing over orbits gives the claimed bound.

Consequently the sum of the two squared displacements by the free generators is at least \(4(1-\sqrt3/2)\|f\|^2\). Word telescoping bounds that sum above by \(2N(2)^2\big(\|(I-\rho(L))f\|^2+\|(I-\rho(M))f\|^2\big)\). If the four endpoint possibilities are fair, the variance identity for the average of four unitary images gives a squared norm loss at least \(1/16\) times the two original squared displacements (keep just the two pairs with baseline \(00\)). Hence the averaged block transfer has norm at most a universal \(\rho_*<1\).

In the path of random-site indices choose a matching of nonresonant spacers of size at least \(k(E)/2\), by taking the larger parity of those edges. The corresponding blocks use disjoint random variables. Write each law as a \(2\eta\)-weighted fair draw from its two atoms plus a residual law. Independently activate that component at each site and condition on the activation labels and all residual values; this also avoids any measurability issue with operator averages over nonatomic laws. Each chosen block with both endpoints active has contraction \(\rho_*\), and all other transfers or averages have norm at most one. Conditional projective endpoint probabilities are matrix coefficients of the product of these averages. The probability that a given selected block has both endpoints active is \(4\eta^2\), independently between selected blocks. Averaging the conditional bound gives \((1-4\eta^2(1-\rho_*))^{\lceil k(E)/2\rceil}\), proving (1).

## 2. Exact total resonance

Suppose every internal spacer is resonant. Then \(B_j=\begin{pmatrix}0&b_j\\ c_j&d_j\end{pmatrix}\) with \(b_jc_j=-1\). By (2) the block from immediately before random site \(i_j\) to immediately before \(i_{j+1}\) is
\[
 B_j A_{i_j}(V_j)=
 \begin{pmatrix}
 b_jt_{i_j}&0\\
 c_j(E-V_j)/t_{i_j}+d_j t_{i_j}&-c_j/t_{i_j}
 \end{pmatrix}.
\]
Its diagonal entries are nonzero and deterministic, and its lower left is affine in \(V_j\) with nonzero slope. The ordered product for \(j=1,\ldots,m-1\) has form \(\begin{pmatrix}A&0\\ L(V)&D\end{pmatrix}\) with \(A,D\ne0\) deterministic, and \(L\) affine with a nonzero coefficient for each of those \(V_j\): each term is multiplied on the two sides only by nonzero diagonals. For \(m=1\) the product is the identity and \(L=0\).

Let \((x,y)^{\mathsf T}\) be the first column of the left exterior transfer and \((r_1,r_2)\) the first row of the right exterior transfer. If \(t=t_{i_m}\), the terminal first coordinate is exactly
\[
 \frac{r_1}{t}\big((E-V_m)A x-L(V)x-D y\big)+r_2 t A x.
 \tag{3}
\]
The left exterior is resonant iff \(x=0\), and the right iff \(r_1=0\). Both vectors are nonzero as their matrices are invertible. Formula (3) gives all three alternatives, including that each coefficient is nonzero when \(r_1 x\ne0\). Since eigenvalues of the real symmetric \(H\) are real, no complex energy needs an additional probability bound. For real \(E\) condition again on independent fair-component labels and residual values. With \(a\) active variables, fixing an affine sum with nonzero real coefficients is an antichain of the Boolean cube after flipping negative directions; by Sperner its probability is at most \(\binom{a}{\lfloor a/2\rfloor}2^{-a}\). The binomial \(a\) has mean \(2\eta m\), giving \(C_\eta/\sqrt m\). A sharp example has \(2m-1\) sites, unit hoppings, fair \(\{\pm1\}\) values on odd sites and zero on even sites. At \(E=0\) all internal spacers resonate, exterior spacers are empty, and (3) becomes \(\sum_{j=1}^m V_j=0\); for even \(m\) this has the central binomial probability.

Finally, (1) prevents any fixed eigenvalue for all realizations as soon as one spacer is nonresonant. In total resonance the exact formula shows that the common eigenvalues are precisely the common spacer eigenvalues. All Jacobi eigenvalues are simple because the recursion determines an eigenvector from its first component, which cannot vanish; hence the stated gcd identity also holds for the family of characteristic polynomials.

## 3. The small-factor consequence

Assume now the coefficients are integers bounded in absolute value by \(B\). All eigenvalues have absolute value at most \(3B\) by the row-sum bound. Any degree-\(d\) monic irreducible factor over \(\mathbb Q\) is integral, and, since all its conjugate roots are eigenvalues, each coefficient is bounded by \((1+3B)^d\). There are at most \(\exp(C_B d^2)\) candidates, and at most \(\exp(C'_B D^2)\) candidates of degrees \(1\) through \(D\).

For any candidate \(Q\), choose one root \(E\). The number of resonant interior spacers is exactly the number of their characteristic polynomials divisible by \(Q\). Thus the probability that \(Q\) occurs, if at least \(K\) of the interior spacer characteristic polynomials are not divisible by \(Q\), is at most \(e^{-c_\eta K}\) by (1). A union bound implies that for \(D\le c_{B,\eta}\sqrt K\) the probability of **any** such factor of degree at most \(D\) is at most \(e^{-c_\eta K/2}\). In particular if the spacers have length at most \(h\), every factor of degree \(>h\) is nonresonant in all \(m-1\) interior spacers. This yields the stated decimated-matrix window without ERH. Low degrees appearing in many spacers (possibly all) cannot be included unconditionally by the nonresonant argument, as the example in §2 demonstrates.
