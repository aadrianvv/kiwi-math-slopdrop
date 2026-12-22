# Ciucu's cubical grid problem: weighted graph decompositions in every dimension

## 1. Statement and scope

Let \(G_n^{(d)}=P_n^{\square d}\) be the ordinary \(d\)-dimensional grid of side \(n\). Graph similarity means similarity of adjacency matrices. For every \(n,d\ge1\), there are explicitly specified nonnegative, weighted, undirected, loopless graphs \(B_{n,e}\), \(1\le e\le d\), with \(B_{n,1}=P_n\), such that
\[
 G_n^{(d)}\ \sim\ \bigsqcup_{e\mid d}\ \bigsqcup_{i=1}^e (d/e) B_{n,e},
 \qquad |B_{n,e}|=\frac1e\sum_{m\mid e}\mu(m)n^{e/m}.                         \tag{1}
\]
Here \(aB\) multiplies every existing edge weight by \(a\); a zero matrix entry means no edge. The same formulas give nonnegative rational weights if directed graphs are allowed. Empty components cause no difficulty.

In particular the cube splits into three copies of \(B_{n,3}\) on \((n^3-n)/3\) vertices and the path with edge weights 3. The four-dimensional grid splits into four copies of \(B_{n,4}\) on \((n^4-n^2)/4\) vertices plus the square grid with edge weights 2. More generally, for \(d=p^k\) the residual after the \(d\) equal copies is \(pG_n^{(d/p)}\); for any \(d\), (1) specifies the entire residual.

These are the precise orders and similarities asked for in [Ciucu (2007), §7, PDF p.34](https://arxiv.org/pdf/0710.4500#page=34). His convention allows weighted directed graphs (see [§1, PDF p.2](https://arxiv.org/pdf/0710.4500#page=2)); his two-dimensional theorem already uses a doubled-weight path. We get undirected nonnegative weights and no loops. An ordinary simple-graph repeated component cannot always work (last paragraph). The free Lie and Gelfand–Tsetlin identities below are classical; the claim is the explicit realization of the grid blocks by nonnegative adjacency matrices. Focused searches on the literal §7 question, the grid-copy counts and free Lie/grid spectra located no exact prior realization.

## 2. Rotation periods and the free Lie blocks

On \(V=\mathbb C^n\) write \(A=A(P_n)\). For an endomorphism \(M\) put
\[
 D_e(M)=\sum_{j=1}^e I^{\otimes(j-1)}\otimes M\otimes I^{\otimes(e-j)}.
\]
The action of \(D_d(A)\) in the standard tensor basis is precisely the grid adjacency. Extend \(A\) to a derivation of the tensor algebra, acting on degree \(e\) by \(D_e(A)\). It respects brackets by \(D([v,w])=[Dv,w]+[v,Dw]\); therefore the degree \(e\) part \(L_e(V)\) of the free Lie algebra inside the tensor algebra is invariant. Define the block operator on this subspace to be \(D_e(A)|_{L_e(V)}\).

Choose an ordered eigenbasis \(z_1,\ldots,z_n\) of \(A\), of respective eigenvalues \(\lambda_j\). The classical Lyndon basis (see [Reutenauer, Free Lie Algebras, Chs. 5 and 8](https://djvu.online/file/nbRaButjp7ffB)) brackets exactly one word in each orbit of length-\(e\) words of least cyclic period \(e\): their unique lexicographically least rotations. Every bracket is multihomogeneous in the letters of its word, so by the derivation identity its eigenvalue is their sum \(\sum_{j=1}^e\lambda_{i_j}\). This argument counts multiplicities, including coincident sums. By contrast, in \(V^{\otimes d}\) every word is taken, and for least cyclic period \(e\mid d\) its orbit has \(e\) words, each obtained by repeating the length-\(e\) primitive word \(d/e\) times. It thus contributes \(e\) occurrences of \((d/e)\sum\lambda_{i_j}\). This proves the spectral equality of (1) once the block is realized as adjacency. The size follows by Möbius inversion counting primitive words. The same comparison, restricted to periods dividing \(d/p\), identifies the prime-power residual.

## 3. Positive weighted adjacency, not just a spectral list

The tensor action of \(GL(V)\) preserves \(L_e(V)\). Decompose that polynomial representation into irreducibles, equipped with their \(U(n)\)-invariant norms; its derivative at \(M\) is \(D_e(M)|_{L_e(V)}\). If desired, the irreducible multiplicities are explicitly the Schur coefficients of
\[
 \frac1e\sum_{m\mid e}\mu(m)(x_1^m+\cdots+x_n^m)^{e/m},
\]
by the same primitive-word count, now recording the monomial of every word. For each irreducible with highest weight \(\lambda\), take one copy of its integral Gelfand–Tsetlin patterns with top row \(\lambda\); the entries \(\lambda_{ki}\) obey \(\lambda_{k+1,i}\ge\lambda_{ki}\ge\lambda_{k+1,i+1}\). Different summands, including multiplicity copies, give disjoint vertex classes of the graph.

Write \(l_{ki}=\lambda_{ki}-i+1\). The standard raising and lowering formulas in [Molev, Thm. 2.3, (2.6)–(2.7), and Prop. 2.4](https://arxiv.org/pdf/math/0211289#page=11) give the following outgoing coefficients for valid single-entry moves from a pattern \(\Lambda\):
\[
 \begin{split}
 c^+_{ki}(\Lambda)&=-\frac{\prod_{j=1}^{k+1}(l_{ki}-l_{k+1,j})}
                            {\prod_{j\ne i}(l_{ki}-l_{kj})},
      & E_{k,k+1}:\ & \Lambda\longrightarrow\Lambda+\delta_{ki},\\
 c^-_{ki}(\Lambda)&=\frac{\prod_{j=1}^{k-1}(l_{ki}-l_{k-1,j})}
                            {\prod_{j\ne i}(l_{ki}-l_{kj})},
      & E_{k+1,k}:\ & \Lambda\longrightarrow\Lambda-\delta_{ki}.
 \end{split}
\]
Invalid output patterns are omitted. Shifted entries strictly decrease along each row, so each denominator has exactly \(i-1\) negative factors. For a valid raise, \(\lambda_{k+1,i}\ge\lambda_{ki}+1\) makes the factors \(j\le i\) strictly negative; those \(j>i\) are strictly positive by interlacing and the shift \(j-i>0\). Thus the numerator has \(i\) negative factors, and the prefactor minus gives positivity. For a valid lower, \(j<i\) gives \(\lambda_{k-1,j}\ge\lambda_{k,j+1}\ge\lambda_{ki}\); if \(i\le k-1\), every \(j\ge i\) gives \(\lambda_{k-1,j}\le\lambda_{k-1,i}\le\lambda_{ki}-1\). These yield respectively strictly negative and strictly positive shifted factors. If \(i=k\) there is no second group. The \(i-1\) negatives then agree with the denominator. This proves the coefficients are positive rational on all moves present.

The path adjacency is \(A=\sum_{k=1}^{n-1}(E_{k,k+1}+E_{k+1,k})\), which has only the displayed off-diagonal moves. In the invariant norm the pattern basis is orthogonal (Molev, Prop. 2.4), and the two elementary operators are adjoints. Normalizing basis vectors by their positive norms gives positive equal weights in both directions of each move: the weight is the square root of the product of the two reverse outgoing rational coefficients. There is no diagonal entry. This is the promised undirected graph \(B_{n,e}\). If one merely wanted some real-weighted graph with the right spectrum, one could use one weighted edge for each opposite nonzero eigenvalue pair and isolated vertices for zeros: reversal of the eigenvalue labels of the path preserves primitive rotation orbits and negates their sums. The construction above instead identifies the blocks by local pattern moves with explicit weights (square roots of rationals), and admits the concrete low-dimensional models below. Both sides of (1) are now real symmetric, and equal eigenvalue multisets imply similarity (even orthogonal similarity).

## 4. Direct low-dimensional versions and the simple-graph boundary

For \(e=2\) the block is \(\wedge^2 V\): its graph is the two-token graph on the path (equivalently the quartered Aztec diamond in Ciucu), since a one-step move of one coordinate preserves the increasing order of a strict pair unless it creates a collision, which vanishes. For \(e=3\) one can use nonnegative integer directed edges without the pattern construction. The degree-three bracket map identifies \(L_3(V)\) with \(V\otimes\wedge^2 V\) modulo the Jacobi relations. Specifically, the map \(x\otimes(y\wedge z)\mapsto[x,[y,z]]\) is surjective, and on every distinct triple \(i<j<k\) its Jacobi relation removes the term \(e_j\otimes(e_i\wedge e_k)\) in favor of the sum of the lowest-singleton and highest-singleton terms. The other relations are only linear combinations of these: their number is \(\binom{n}{3}\), which is precisely the dimension difference by the size formula of (1). Retain the two extremes for every distinct triple, and the sole term for every repeated nonconstant multiset. Path moves preserve the wedge order or vanish on collision; every coefficient before and after the elimination is nonnegative integral, and cannot be diagonal because it changes the multiset.

For \(e=4\), \(\operatorname{ch} L_4(V)=(p_1^4-p_2^2)/4=\operatorname{ch}(\mathrm{Sym}^2 V)\operatorname{ch}(\wedge^2 V)\), where \(p_j=\sum_i x_i^j\). Thus one can take the Cartesian product of two especially simple factors: the symmetric-square weighted two-particle path (weakly ordered pairs, with weight \(\sqrt2\) at moves between a double site and a strict pair, and weight \(1\) at other moves), and the strict two-token path graph. These are the matrices of \(D_2(A)\) in the standard orthonormal symmetric and antisymmetric tensor bases. Their Cartesian product has the required sum spectrum with multiplicities.

For a simple-graph obstruction take \(n=2,d=4\). The 4-cube has eigenvalues \(4,2,0,-2,-4\) of multiplicities \(1,4,6,4,1\). Four identical repeated blocks on three vertices would force each to have eigenvalues \(2,0,-2\) (each multiplicity at most one and neither \(4\) nor \(-4\) available). Its squared-adjacency trace would be \(8\), but a simple graph on three vertices has squared-adjacency trace at most \(6\). Even allowing a weighted residual does not fix this obstruction to the unweighted reading.
