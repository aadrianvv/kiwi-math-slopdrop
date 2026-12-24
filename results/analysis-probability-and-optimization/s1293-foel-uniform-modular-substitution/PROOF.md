# Ferromagnetic energy ordering under uniform module substitution

Research draft. **Scope:** weak (not necessarily strict) ferromagnetic ordering of energy levels (FOEL) for substitution into any uniformly spin-FOEL quotient. In particular this proves weak FOEL for arbitrarily iterated weighted path substitutions with arbitrary mixed site spins and interacting or disconnected modules. It does not prove FOEL on arbitrary graphs.

## 1. Statement

For each site v take the spin-s_v irreducible SU(2) space V_(s_v), where s_v is a nonnegative half-integer. For an SU(2)-invariant self-adjoint operator K on a tensor product of such spaces, let E_K(S) denote its lowest eigenvalue in the whole spin-S isotypic sector, whenever that sector exists. Weak FOEL says E_K(S) is nonincreasing with S on the nonempty sectors.

Partition the sites into nonempty modules A. In A use any self-adjoint SU(2)-invariant Hamiltonian H_A with weak FOEL (it need not be pairwise). Write T_A := Σ_(v∈A) S_v for the vector of module spin operators. For nonnegative real coefficients J_AB, define the unshifted Hamiltonian
\[
 H=\sum_A H_A-\sum_{A<B}J_{AB}\,\mathbf T_A\cdot\mathbf T_B .
\]
In a pairwise spin model this means every cross-edge between A and B has the same coefficient J_AB. For each tuple of nonnegative half-integers j_A let the effective quotient Hamiltonian H_(J,j) on ⊗_A V_(j_A) be the same intermodule spin interaction with T_A now the irreducible spin-j_A operator. Assume that H_(J,j) has weak FOEL for every such tuple, including a spin zero.

**Theorem.** H has weak FOEL. It is sufficient to assume weak FOEL of the quotient for the finite set of tuples admissible in the given modules. In particular the weighted interaction class whose quotient property holds for all choices of physical spins is closed under substitution.

## 2. Proof

**Consecutive spins.** For any finite tensor product of irreducibles, the admissible spins form one interval on a unit-spaced lattice, with maximum the sum of the factors' spins. The singleton case is immediate. When appending spin s, each previously admissible spin q contributes the Clebsch–Gordan interval [|q−s|,q+s] in steps of 1. All these intervals lie in one parity class modulo 1. For consecutive q and q+1, the lower endpoint of either interval is at most one lattice step above the upper endpoint of the other: |q+1−s|≤|q−s|+1≤q+s+1 and |q−s|≤q+s≤q+1+s. Thus the intervals' union is consecutive, and its maximum is the old maximum plus s. This includes spin zero and uses only tensor factors, not connectivity of their interactions.

**Decomposition.** On each module write
\[
 \mathcal H_A=\bigoplus_j (M_{A,j}\otimes V_j),\qquad
 H_A=\bigoplus_j (K_{A,j}\otimes I_{V_j}),\qquad e_A(j)=\lambda_{\min}(K_{A,j}),
\]
using SU(2) invariance. The operator T_A acts as the identity on M_(A,j) tensored with the spin-j generator on V_j. Thus at a fixed tuple j, the internal multiplicity Hamiltonians and the effective Hamiltonian act on separate tensor factors. In particular
\[
 E_H(S)=\min_{\mathbf j:\,V_S\text{ occurs in }\otimes_A V_{j_A}}
       \left\{\sum_A e_A(j_A)+E_{H_{J,\mathbf j}}(S)\right\}.
 \tag{1}
\]
The minimization is over all internal spins, not only the maximal module spins. There is no connectivity assumption.

Take consecutive admissible global spins S and S+1 and a minimizing tuple j for S. If S<Σ_A j_A, then S+1 occurs in the same tuple by consecutiveness. Weak quotient FOEL at this tuple and (1) give the result. Otherwise S=Σ_A j_A. Since S+1 is globally admissible and the global maximum is Σ_A Σ_(v∈A)s_v, at least one module is not at its maximum. Raise its spin by one, possible by consecutiveness. The new tuple has maximal total spin S+1. Its internal lowest energy cannot increase by weak FOEL of H_A.

The effective energy in a maximal-total-spin sector is
\[
 E_{H_{J,\mathbf j}}\!\left(\sum_A j_A\right)=-\sum_{A<B}J_{AB}j_Aj_B.
 \tag{2}
\]
Indeed, the largest eigenvalue of T_A·T_B is j_A j_B, obtained from the Casimir identity 2T_A·T_B=(T_A+T_B)^2−T_A^2−T_B^2 in the pair's spin j_A+j_B. Because the weights are nonnegative, summing gives the lower bound in (2). The tensor of highest-weight vectors is globally of maximal spin and attains all pair bounds simultaneously. Consequently (2) cannot increase when one of the j_A is raised. Apply (1) to the new tuple to finish.

The zero quotient has weak FOEL for every tuple, so the same proof gives closure under disjoint union. A path with positive weights and positive spins has strict FOEL by Nachtergaele–Starr, [A Ferromagnetic Lieb–Mattis Theorem, Theorem 1 and equation (1)](https://arxiv.org/pdf/math-ph/0408020#page=1). Their spin normalization is equivalent to ours by multiplying each quoted positive bond parameter by the product of the two endpoint spin magnitudes and then dropping the additive scalar. A zero spin or zero path bond splits the effective interaction into disjoint shorter paths; zero-spin tensor factors are trivial. Thus all nonnegatively weighted paths qualify as quotients. Induction gives the recursive weighted path-substitution class, including binary uniform joins and disjoint unions as special cases.

For an explicit example beyond both cotrees and chains of independent blocks, replace each vertex of a P₄ by two sites, place a positive internal bond in the second module, and place complete cross-bonds of weights J₁,J₂,J₃>0 between consecutive modules only. Choosing one vertex per module gives an induced P₄ in the positive-weight support, while both second-module sites and either first-module site form a triangle. The triangle excludes every chain of independent blocks (which is bipartite), and the induced P₄ excludes every cotree decomposition. The theorem applies with arbitrary site spins and positive values of the four indicated kinds of bonds.

## 3. Exact scope and prior

- Nachtergaele, Spitzer and Starr [introduced FOEL and proved the spin-1/2 chain case in 2003/2004](https://arxiv.org/abs/math-ph/0308006). The sentence after Nachtergaele–Starr Theorem 1 explicitly proposes FOEL on all finite graphs. Spitzer, Starr and Tran [2011/2012](https://arxiv.org/abs/1107.1266) give general-graph counterexamples via even spin rings. Here the claimed contribution is a closure principle and a positive class, not a solution of that general conjecture.
- Steinigeweg and Schmidt, [Heisenberg-Integrable Spin Systems](https://arxiv.org/abs/math-ph/0504009), Theorems 2–3 and §5.3, describe recursive binary uniform/disjoint coupling and its exact quantum spectrum in their partition-tree formalism. For equal nonzero bond weights their Heisenberg-integrable spin graphs are precisely those without an induced P₄. Their spectral formula is a direct antecedent for the binary/cograph case; do not treat its spectral reduction as new. The present closure allows effective quotients with actual adjacent noncommuting spin interactions and, in particular, induced P₄.
- Mendonça [Exact eigenspectrum of the symmetric simple exclusion process on the complete, complete bipartite, and related graphs, §§4–5.2](https://arxiv.org/pdf/1207.4106#page=11) obtains collective-spin formulas for the complete/multipartite examples, and explicitly interprets the chain of independent blocks as a mixed-spin path and mentions FOEL around equation (25) on PDF pp. 11–12. This is antecedent for the independent-block path geometry. In that passage the effective spins are written at their maxima; a full-sector comparison such as (1) must in general also allow reduced module spins. No priority is asserted for ordinary paths, plain independent-block blowups, or recursive binary sector formulas.
- One cannot replace “weak” with “strict”: the unweighted C₄ = K₂,₂ of spin-1/2 sites has exact unshifted minima E(0)=E(1)=0 and E(2)=−1 (also falling under the four-site ring literature). In its two independent size-two modules one has j_A,j_B∈{0,1}. If a spin is zero the energy is zero, whereas the tuple (1,1) gives energies 2,1,−1 for S=0,1,2. That example also shows why a minimization restricted to maximal module spins would be incorrect.
- Focused primary searches for FOEL with graph or module substitution, cographs, recursive coupling and lexicographic product, including the separate public solved-conjectures corpus, found the antecedents above but not an exact general module-substitution theorem. This is bounded priority evidence only.
