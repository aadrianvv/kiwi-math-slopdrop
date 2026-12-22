# Exact uniform alpha sequences: Felsner–Trotter Problem 2.2 (1995)

Felsner and Trotter's [1995 paper, printed pp. 26–27, Problem 2.2](https://trotter.math.gatech.edu/papers/96.pdf#page=5), [DOI](https://doi.org/10.1016/0012-365X(94)00283-O), asks for the maximum length \(t(n,k)\) of a \(k\)-uniform alpha sequence on \([n]\). Thus the \(k\)-sets \(C_1,\ldots,C_t\) are distinct, and for \(1\le i<i+1<j\le t\) one has \(C_j\not\subseteq C_i\cup C_{i+1}\). The distinct-start convention is explicit in the author's [later paper, p. 5, before Problem 4.5](https://trotter.math.gatech.edu/papers/100.pdf#page=5): \(C_2\not\subseteq C_1\); the consecutive-pair condition then takes care of every later repetition. This is also the convention of the 1995 paper's known \(k=2\) and \(k=n-1\) cases. The new ingredient is an upper bound by one simplex boundary rank. The lower bound, including the stronger adjacent-intersection property, is their Lemma 2.1.

**Theorem.** For integers \(n\ge1\) and \(0\le k\le n\),
\[
t(n,k)=\binom{n-1}{k}+1
\quad(1\le k\le n),
\qquad t(n,0)=1.
\]
In particular the bound holds without requiring adjacent \(k\)-sets to intersect in \(k-1\) elements.

## 1. Triangular boundary certificate

Work over any field in the exterior algebra on \(e_1,\ldots,e_n\). The basis indexed by \(k\)-sets is \(e_A=e_{a_1}\wedge\cdots\wedge e_{a_k}\), with increasing indices. Let \(D\colon\bigwedge^{k+1}\to\bigwedge^k\) be contraction by the linear functional \(\ell(e_a)=1\) for every \(a\). Thus \(D e_U\) is the alternating sum of the \(k\)-subsets of a \((k+1)\)-set \(U\), with coefficient \(+1\) or \(-1\) on each.

For each \(1\le i<t\) choose \(x_i\in C_i\setminus C_{i+1}\), which is possible by equal cardinality and distinctness. Put \(U_i=C_{i+1}\cup\{x_i\}\). The vector \(D e_{U_i}\) has coefficient \(\pm1\) at \(C_{i+1}\), and coefficient zero at every \(C_j\) with \(j>i+1\): any such nonzero coefficient would mean
\[
C_j\subseteq U_i\subseteq C_i\cup C_{i+1}.
\]
Project the \(t-1\) vectors to the \(t-1\) columns indexed by \(C_2,\ldots,C_t\) in that order. This gives a triangular matrix with unit diagonal up to signs, so the vectors are independent, in characteristic two as well.

Writing \(W=\ker\ell\) and \(V=\langle e_1\rangle\oplus W\), the map \(D\) kills \(\bigwedge^{k+1}W\) and takes \(e_1\wedge w\) to \(w\) for \(w\in\bigwedge^k W\). Its image therefore has dimension \(\binom{n-1}{k}\). This proves \(t-1\le\binom{n-1}{k}\).

## 2. Matching construction (Felsner–Trotter Lemma 2.1)

For \(k=1\) use the \(n\) distinct singletons in any order; for \(k=n\) use the unique set. Inductively, for \(2\le k<n\), take a sequence \(A_1,\ldots,A_s\) of \(k\)-sets on \([n-1]\) and a sequence \(B_1,\ldots,B_u\) of \((k-1)\)-sets there, both of the claimed lengths and with neighboring sets differing by one element exchange. Here \(u\ge2\). Relabel the second sequence so \(A_s=B_1\cup B_2\). Append \(B_2\cup\{n\},\ldots,B_u\cup\{n\}\) to the first sequence. Within each portion, the alpha condition is inherited. An early union omits \(n\); at the join its union is exactly \(B_1\cup B_2\cup\{n\}\), so no later appended set is contained by the alpha condition for \(B_1,B_2\). Adjacent exchanges persist, and Pascal's identity gives length \(s+u-1=\binom{n-1}{k}+1\).

## 3. What the argument does and does not settle

More generally, in a distinct-set alpha sequence of mixed sizes, for each fixed \(k\) there are at most \(\binom{n-1}{k}\) transitions \(C_i\to C_{i+1}\) with \(|C_{i+1}|=k\) and \(C_i\not\subseteq C_{i+1}\). Use the same \(U_i\) only for those transitions, and the same triangular restriction to their endpoint columns. In a simplicial complex the bound is the rank of the span of the particular allowed boundaries whenever one can make every such choice \(U_i\) a face. In the uniform equality case the chosen boundaries form an integral basis of the cycle lattice: they project by a unimodular triangular matrix, and projection is an isomorphism over the rationals by the rank count. Thus no torsion obstruction is hidden by the field argument.

This settles the uniform Problem 2.2, not their distinct Problem 3.2 about the maximum when all sizes may occur, nor the order-preserving Hamiltonian path conjecture. If one instead deletes the distinct-start condition from the formulation and allows \(C_1=C_2\), the maximum is exactly one bigger: no later repetition is permitted, and deleting the first copy produces a distinct-start sequence. Conversely one can duplicate the first set in any such sequence. The later author source and the 1995 stated tight cases use the distinct-start interpretation.

Directed searches for the uniform formula, Problem 2.2, and alpha sequences combined with simplicial rank or boundary methods turned up the original lower bound and later discussions of the different mixed-size and Hamiltonian questions, not this upper bound. The exterior-algebra rank identity and the lower construction are classical; only their application to obtain the exact upper bound is asserted here.