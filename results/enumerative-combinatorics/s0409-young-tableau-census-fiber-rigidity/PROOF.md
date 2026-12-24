# Equal-census rigidity for absolute-content fibers and Young-tableau siblings

A fixed standard Young tableau of shape \(\lambda\) has \(b_j(\lambda)=\sum_{|\mu|=|\lambda|+j}f^{\mu/\lambda}\) extensions by \(j\) entries. [Dale, MathOverflow 444983 (17 April 2023)](https://mathoverflow.net/questions/444983/does-counting-extensions-of-standard-young-tableaux-determine-its-shape) asks if the full census \((b_j)\) determines an arbitrary shape up to transpose. This remains unresolved here in full. We prove it on each fixed absolute-content multiset; in particular **different nonmirror siblings in the standard Young tableau tree have different rank censuses**, hence non-isomorphic descendant trees. By [Turcotte, Theorem 3.7](https://github.com/hturcotte1/syt-tree-automorphisms/blob/main/for_worley/manuscript.md#L157-L171), this proves the full corrected automorphism conjecture in [Worley's Problem 3](https://theworld.com/~worley/Math/problem-notebook.pdf#page=1). Turcotte had found why whole-subtree transposes do not suffice, identified pair transposes as the correct generators if sibling rigidity holds, and verified this gate through 75 boxes. The proof below has no finite-size restriction. Mayeul Degans independently proves the stronger arbitrary-subtree isomorphism rigidity and automorphism conclusion in [arXiv:2612.31679](https://arxiv.org/abs/2612.31679), submitted 18 December 2026 at 21:34:14 UTC. Our exact draft blob was committed at 15:45:12 UTC that day (commit 89ba4f1a7048e5ab816242953094bfcc20c6e4da), not by itself evidence of first public accessibility. We retain the independent analytic proof but rank the distinct equal-census and absolute-content-fiber theorem only, not a claim of priority for the full automorphism result.

**Theorem.** If partitions \(\lambda,\mu\) have equal extension censuses and their multisets of absolute cell contents \(|j-i|\) agree, then \(\mu\in\{\lambda,\lambda^t\}\). If \(\lambda=\nu+c\) and \(\mu=\nu+d\) for distinct addable corners of \(\nu\), equality of the extension censuses alone implies \(\nu=\nu^t\) and \(d=c^t\).

## 1. Character data accessible from the census

Put \(n=|\lambda|\), \(f=f^\lambda\), and \(D_i=\sum_{|\nu|=n-i}f^{\lambda/\nu}\). The known census identity [Stanley (2003), Theorem 2.2](https://arxiv.org/pdf/math/0106115#page=7) is
\[
 \sum_{j\ge0}b_j\frac{t^j}{j!}=e^{t+t^2/2}\sum_{i=0}^nD_i\frac{t^i}{i!}.
\]
Since \(D_n=f>0\), the census recovers \(n,f\) and every \(D_i\). For \(\rho\) a cycle type on \(k\) letters, put \(\mathrm{Ch}_\rho=(n)_k\chi^\lambda(\rho1^{n-k})/f\), defined as zero for \(k>n\); write \(X_k=\mathrm{Ch}_{(k)}\). For a no-fixed-point type \(\rho\), let \(r_\rho\) be the number of square roots of a permutation of that type on its moving letters and \(z_\rho=\prod_j j^{m_j(\rho)}m_j(\rho)!\). Define
\[
 A_k=\sum_{\substack{\rho\vdash k\\m_1(\rho)=0}}\frac{r_\rho}{z_\rho}\mathrm{Ch}_\rho,\qquad A_0=1.
 \tag{1}
\]
The \(A_k\) are determined by the census. Indeed the branching rule and the Frobenius–Schur square-root count (all symmetric-group irreducibles are of real type) give
\[
 \frac{D_{n-m}}{f}
 =\frac1{m!}\sum_{g\in S_m}\#\{h:h^2=g\}\,\frac{\chi^\lambda(g1^{n-m})}{f}
 =\sum_{k=0}^m\frac{I_{m-k}}{(m-k)!}\frac{A_k}{(n)_k}
 \qquad(0\le m\le n),
\]
where \(I_l\) counts involutions on \(l\) letters. A square root commutes with its square and hence preserves the fixed and moving sets separately, giving the second equality, and the system is triangular. Here and below \(A_k=0\) for \(k>n\). This is the classical character formula in [Stanley, Theorem 2.1](https://arxiv.org/pdf/math/0106115#page=3) and [Turcotte, Lemma 4.5](https://github.com/hturcotte1/syt-tree-automorphisms/blob/main/for_worley/manuscript.md#L227-L241), in normalized coordinates.

Assign weight \(j\) to \(X_j\) (\(j\ge2\)) and regard the fixed parameter \(n\) as a scalar. The top-weight term of \(\mathrm{Ch}_\rho\) for a no-fixed-point type is \(\prod_i X_{\rho_i}\); the terms of weight \(|\rho|-1\) are
\[
 -\sum_{i<j}\rho_i\rho_j X_{\rho_i+\rho_j-1}\prod_{l\ne i,j} X_{\rho_l}.
 \tag{2}
\]
To see this, realize \(\mathrm{Ch}_\rho\) as the normalized trace of the central sum of an ordered, labelled permutation of type \(\rho\) transported by all injections of its support into \([n]\). In a product of the single-cycle sums, disjoint images give the sum for \(\rho\). Exactly one identified pair of labels, one from each of two cycles, gives \(\rho_i\rho_j\) choices and merges them into a cycle of length \(\rho_i+\rho_j-1\). All other identifications drop support by at least two. Induction on support inverts the triangular relation and proves (2). If a product fixes some of its identified labels, removing \(l\) distinguished fixed labels replaces \(\mathrm{Ch}_{\sigma\cup1^l}\) by \((n-|\sigma|)_l\mathrm{Ch}_\sigma\); this cannot raise moving weight. The algebraic identities hold also above size \(n\). Every term respects transpose parity, since \(X_j\) acquires \((-1)^{j-1}\) and permutation sign is multiplicative. The top part of \(A_k\) has only monomials in which **each even index** has even multiplicity: these are exactly the possible square types.

## 2. The first even cross term in shifted power sums

Use the shifted power sums
\[
 P_k(\lambda)=\sum_i\big[(\lambda_i-i+\tfrac12)^k-(-i+\tfrac12)^k\big].
\]
Transpose takes \(P_k\) to \((-1)^{k-1}P_k\); equivalently \(P_k\) is the sum over boxes of \((c+\tfrac12)^k-(c-\tfrac12)^k\), with \(c=j-i\). In particular \(P_1=n\), and the odd \(P_k\) are determined by the absolute-content multiset. With weight \(k\) for \(P_k\) (including \(P_1\) in this formula), the classical single-cycle Frobenius formula yields
\[
 X_k=P_k-\frac{k}{2}\sum_{\substack{i,j\ge1\\i+j=k-1}}P_iP_j+
             \text{terms of weight at most }k-2 .
 \tag{3}
\]
For precision, let \(l_i=\lambda_i+L-i\) for \(L\ge\ell(\lambda)\). The Frobenius formula is \(X_k=-k^{-1}[z^{-1}] (z)_{\downarrow k}\prod_i (z-l_i-k)/(z-l_i)\) (see [Lassalle (2007), Theorem 1, \(r=0\)](https://arxiv.org/abs/0707.2732), after shifting the variable). At the vacuum \(l_i=L-i\) the product including the falling factorial telescopes to \((z-L)_{\downarrow k}\). Set \(w=z-L+1/2\) and then \(t=w-k/2\). The remaining ratio has logarithm
\[
 -\sum_{j\ge1}\frac{P_j}{j}\big[(t-k/2)^{-j}-(t+k/2)^{-j}\big]
 =-\sum_{j\ge1}k P_j t^{-j-1}+\sum_{j\ge1}P_j O(t^{-j-3}).
\]
The prefactor is \(\prod_{a=0}^{k-1}(t+(k-1)/2-a)\), with leading coefficient one and no \(t^{k-1}\) term. The weight \(k\) and \(k-1\) terms of the coefficient of \(t^{-1}\) are consequently the linear and quadratic terms in (3); translations preserve the Laurent coefficient of \(z^{-1}\). For \(k>n\) the same Frobenius expression is zero: a residue at \(l_i\) vanishes if \(l_i<k\), and otherwise vanishes because \(l_i-k\) must equal another \(l_j\). Indeed if it did not, replacing \(l_i\) by \(l_i-k\) would leave \(L\) distinct nonnegative integers summing to \(n+L(L-1)/2-k<L(L-1)/2\). In the remainder of the proof \(P_1=n\) may be treated as a scalar, which only decreases weights.

For even \(e<r\), set \(s=e+r\). The coefficient of \(X_e X_r\) of weight \(s\) in \(A_{s+1}\) is \(-1\). Indeed (2) merges two cycles and leaves a third of length \(e\) or \(r\). Root admissibility forces the unmerged even cycle to have the same length as the other even cycle in the original type. The only possible type is \((e,e,r-e+1)\); the unmerged cycle of length \(r\) would force the new even cycle to be larger than \(r\). Its weight in (1) is \(1/[2e(r-e+1)]\) (there are \(e\) square roots for the even pair, and one for the isolated odd cycle), and either even cycle can merge with the odd one, each contributing \(-e(r-e+1)\). On substitution of (3), there is just one additional contribution to \(P_eP_r\): the single cycle \(X_{s+1}/(s+1)\) contributes \(-1\). Indeed only a weight-drop-one correction to a top-weight monomial can contribute, and (3) replaces one factor by two, so to get exactly two factors the starting monomial must be a single factor. Thus in \(P\)-coordinates the first mixed coefficient is
\[
 [P_eP_r]\,A_{e+r+1}=-2
 \quad\text{at weight }e+r .
 \tag{4}
\]
There is no top-weight term involving \(P_1P_eP_r\): the top monomials in (1) have no fixed points, and the one-identification terms in (2) create no fixed points. More generally in this weight range the fixed scalar \(P_1\) introduces no additional contributions to (4), since the only drop-one terms in (3) introducing it have a two-factor product with \(P_1\) as one of the factors.

## 3. Recover the shape on each absolute-content fiber

Suppose the censuses and all odd shifted power sums agree. If all even \(P_j\) in both shapes are zero, all shifted power sums agree directly. Otherwise let \(e\) be the least even index nonzero in either shape. Any transpose-invariant monomial involving nonzero even-indexed variables needs at least two, of total weight at least \(2e\). At this weight the only possible differing term in \(A_{2e}\) is \(P_e^2/(2e)\), from the original type \((e,e)\). Thus magnitudes of \(P_e\) agree; transpose one shape if needed to match signs. If the even sequences differ, let \(r>e\) be their first differing index. In \(A_{e+r+1}\) a difference can come only from \(P_eP_r\): all odd variables agree, another differing even index is at least \(r+2\), any extra nonconstant odd factor would weigh at least 3, and a fourth even factor would weigh too much. The only prospective extra weight-one factor \(P_1\) was excluded just after (4). The nonzero coefficient (4) contradicts equality of the censuses.

Hence all the shifted power sums, and therefore all normalized single-cycle characters by (3) and the Frobenius formula, agree. The triangular product inversion in §1 gives equality of every normalized character value, so \(\lambda=\mu\) after the possible transpose. Equivalently all \(P_j\) determine the rational function \(\prod_i (z-(\lambda_i-i+1/2))/(z-(-i+1/2))\) by its logarithmic series, and hence determine the Frobenius coordinates.

## 4. Siblings, and the automorphism group

The small weights give \(A_3=X_3/3\) and \(A_4=\mathrm{Ch}_{(2,2)}/4\), where \(\mathrm{Ch}_{(2,2)}=X_2^2-4X_3-2n(n-1)\). The last identity counts respectively disjoint, one-point overlapping, and identical pairs of transpositions, with ordered labels. Thus equal censuses force equal \(X_3\) and equal \(X_2^2\). By (3), \(X_3\) determines \(P_3\) at fixed \(n\): its lower terms involve only \(P_1\), by parity. The change in \(P_3\) on adjoining a box of content \(c\) is \(3c^2+1/4\). Distinct addable corners of a partition have distinct contents, so two siblings with equal censuses must have opposite contents and therefore the same absolute-content multiset. The theorem applies. If \((\nu+c)^t=\nu+d\), their diagram intersection is \(\nu\), so \(\nu=\nu^t\) and the corners are mirror partners.

It follows, by Turcotte's exact Theorem 3.7, that every automorphism is a unique depth-ordered convergent product of the local pair transposes \(\theta_{T,p}\): at a vertex \(T\) of symmetric shape fix everything except a chosen off-diagonal mirror pair of child subtrees, and exchange them by transpose of the added boxes. Indeed after correcting the action down to a given level, a residual automorphism at that level may permute only mirror siblings. Correct all these independent swaps at that level and iterate. This is a full result for the **unshifted** tableau tree and the correctly formulated local generators, not an affirmation of the original whole-subtree-transpose claim, already refuted in the cited work.

Priority: Dale asked the direct census question in 2023; Sam Hopkins commented the equivalent skew-tableau formulation, and Richard Stanley pointed to EC2 supplementary Problem 107. The notebook separately records the unshifted automorphism/census problem by 2024. Stanley's census equivalence/character weights and Turcotte's corrected theorem conditional on sibling rigidity, finite computations, and prior restricted census classes are all credited. The new ingredient is the first mixed-term separation (4). Targeted queries and direct Kiwi/Cinna code searches for MO444983, rank census and tableau tree did not find an independent same-scope proof. No assertion on the shifted tree or general census injectivity is made.