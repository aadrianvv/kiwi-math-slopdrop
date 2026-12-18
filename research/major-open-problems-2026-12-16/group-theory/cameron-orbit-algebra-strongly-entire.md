# Cameron's strongly-entire orbit-algebra conjecture

**Theorem.** Let \(G\) be any permutation group on an infinite set \(X\), let \(A[G]\) be its orbit algebra over \(\mathbb C\), and let \(e\) be the degree-one function constant 1. Then \(A[G]/(e)\) is an integral domain if and only if every \(G\)-orbit on \(X\) is infinite. In particular, no oligomorphic or finite-profile hypothesis is needed.

**Exact question and prior.** This is the stronger of the two conjectures arising from [Cameron, *Orbits of permutation groups on unordered sets, II*, JLMS 23 (1981), 249–264](https://doi.org/10.1112/jlms/s2-23.2.249), stated explicitly in [Cameron's problem page, Problem 2](https://webspace.maths.qmul.ac.uk/p.j.cameron/pgprob.html), [Gilbey, *Permutation group algebras*, Conjecture 1.1, p. 1](https://arxiv.org/pdf/math/0112173#page=1), and [Pouzet, *When is the orbit algebra of a group an integral domain?*, Conjectures 1.1, published p. 84](https://numdam.org/item/10.1051/ita%3A2007054.pdf#page=2). Pouzet proved the weaker integral-domain conjecture in that paper, Theorem 1.2, using the more general finite-transversal theorem 1.3. The proof here uses his theorem 1.3 as a black box, but applies it after a signed pullback that kills \(e\). This is a proof of the original group-orbit formulation, not a claim for arbitrary age algebras. Searches for the strongly-entire conjecture, the primeness of \(e\), later Camer\-on/Pouzet/Thiéry work, and signed-pair methods did not locate this implication in the literature.

## 1. Orbit algebra and a finite witness of nondivisibility

Let \(\mathcal S(X)_m\) consist of all complex-valued functions on the \(m\)-element subsets of \(X\). The full set algebra is \(\bigoplus_{m\ge0}\mathcal S(X)_m\), with convolution
\[
        (fg)(Q)=\sum_{A\subseteq Q} f(A)g(Q\setminus A)
\]
for homogeneous functions extended by zero to other degrees. Its \(G\)-invariants form \(A[G]\). For \(h\in\mathcal S(X)_{m-1}\), multiplication by \(e\) is the inclusion operator
\[
                     (eh)(Q)=\sum_{x\in Q}h(Q\setminus\{x\}),\qquad |Q|=m.
\]

This multiplication is injective on the full algebra of any infinite ground set, not only its \(G\)-invariants. Indeed on an \(N\)-point ground set write \(U_t\) for the inclusion operator from \(t\)-sets to \((t+1)\)-sets and \(D_{t+1}=U_t^*\) for its adjoint (standard Hermitian counting inner products). With \(D_0=0\), direct counting of the diagonal and of sets differing by one replacement gives
\[
                  D_{t+1}U_t-U_{t-1}D_t=(N-2t)I .
\]
Hence \(\|U_t v\|^2=\|D_t v\|^2+(N-2t)\|v\|^2\), so \(U_t\) is injective when \(N>2t\). An infinite-ground-set kernel element restricts to zero on every sufficiently large finite set, proving the assertion.

Consequently if \(f\) is invariant and \(f=eh\) in the full set algebra, then \(h\) is invariant: \(e(gh-h)=0\) for all \(g\in G\). Therefore a homogeneous \(f\in A[G]_m\setminus (e)\), \(m\ge1\), is not divisible by \(e\) even in the full set algebra. There is a finite \(F\subset X\) such that \(f|_F\notin \operatorname{im}U_{m-1}\) on \(F\), and \(F\) may be enlarged to have \(N=|F|\ge2m\). To justify the finite witness, view each equation for \(h\) as specifying a linear functional on a finitely supported row vector \(\sum_{x\in Q}\mathbf e_{Q\setminus\{x\}}\) in the space with basis the \((m-1)\)-sets of \(X\). If every finite subsystem were consistent, the prescribed values on these rows would extend linearly to their span and then to the full vector space, giving a global \(h\). Enlarge the union of variables' ground points if needed; solvability on a larger set would restrict to solvability on a smaller one.

## 2. A paired source of finite witnesses

For \(N\ge2m\), the orthogonal complement of \(\operatorname{im}U_{m-1}\) is spanned by the real vectors
\[
 \prod_{i=1}^m(x_{a_i}-x_{b_i}) ,
 \tag{1}
\]
viewed as coefficient vectors indexed by \(m\)-sets, over all lists of pairwise disjoint pairs of points of \(F\). Here \(x_{i_1}\cdots x_{i_m}\) denotes the basis vector of that subset. Each vector (1) is in \(\ker D_m\): for an \((m-1)\)-set in the support after removing a point, the two ways of completing the missing pair cancel.

For spanning, order the \(N\) points as \(1,\ldots,N\). For each \(B=\{b_1<\cdots<b_m\}\) with \(b_i\ge2i\), choose greedily \(a_i<b_i\) outside \(B\) and all earlier \(a\)'s. Such a point exists because at most \(i-1\) earlier \(b\)'s and \(i-1\) previous \(a\)'s are below \(b_i\). The resulting vector (1) has leading \(m\)-set \(B\) in colex order: whenever one or more \(b_i\)'s are replaced by their \(a_i\)'s, the greatest changed point is a removed \(b_i\). Thus these vectors are independent. The ballot reflection count of \(B\)'s is \(\binom Nm-\binom N{m-1}\): record selecting an element as a down-step and not selecting it as an up-step, and reflect through the first prefix with more down-steps for every bad \(B\). The result has \(m-1\) down-steps, and the inverse reflects through the first prefix with more up-steps. This count equals \(\dim\ker D_m\) by the injectivity in §1.

It follows that any homogeneous \(f\notin(e)\) of positive degree has a finite family of disjoint ordered pairs \((a_i,b_i)_{i=1}^m\) with nonzero signed endpoint evaluation:
\[
           \sum_{\epsilon\in\{0,1\}^m}
                 (-1)^{|\epsilon|} f(\{x_{i,\epsilon_i}:1\le i\le m\})\ne0,
           \qquad x_{i,0}=a_i,\quad x_{i,1}=b_i. \tag{2}
\]

## 3. Signed pullback and Pouzet's finite-transversal theorem

Suppose all point orbits are infinite. Then for any finite \(C,F\subset X\) there is some \(g\in G\) with \(gF\cap C=\varnothing\). Indeed the maps taking a prescribed \(x\in F\) to a prescribed \(y\in C\), when nonempty, form a coset of the infinite-index point stabilizer \(G_x\); a finite union of such cosets cannot cover \(G\) by [B. H. Neumann's finite-coset covering lemma](https://doi.org/10.1112/jlms/s1-29.2.236).

Suppose that homogeneous \(f,g\) both have nonzero image in \(A[G]/(e)\), but \(fg\in(e)\). The case of a nonzero constant factor is immediate, so assume their degrees \(m,n\) are positive. Take a witness (2) for each, then use the disjoint-translate property to choose infinitely many mutually vertex-disjoint copies of each witness, alternating the two types. Orient each pair by transporting its witness order. The evaluations remain nonzero by invariance. Let \(I\) index all pairs in all copies.

For \(u\in\mathcal S(X)\) and a finite \(J\subset I\), define
\[
       (\Phi u)(J)=\sum_{\epsilon:J\to\{0,1\}}
                 (-1)^{|\epsilon|} u(\{x_{i,\epsilon_i}:i\in J\}).
\]
This is a graded unital ring homomorphism \(\mathcal S(X)\to\mathcal S(I)\). Indeed, fix an endpoint choice on \(J\). A convolution split of the selected vertices is determined by a split \(J=L\sqcup(J\setminus L)\); disjointness of all pairs gives the one-to-one correspondence. Summing the signed weights over choices on those two parts separately yields \((\Phi u)(L)(\Phi v)(J\setminus L)\) and proves \(\Phi(uv)=\Phi(u)\Phi(v)\). The two signs cancel for each singleton pair, so \(\Phi e=0\).

Thus \((\Phi f)(\Phi g)=0\). Yet \(\operatorname{supp}(\Phi f)\) contains one subset of \(I\) for each copy of the \(f\)-witness, and those infinitely many subsets are pairwise disjoint; the same holds for \(g\). In particular both factors are nonzero and no finite subset of \(I\) meets the union of their supports in every member. This contradicts exactly [Pouzet 2008, Theorem 1.3, published p. 86](https://numdam.org/item/10.1051/ita%3A2007054.pdf#page=4): when a product of two nonzero homogeneous functions on finite subsets is zero in characteristic zero, the union of their supports admits a finite transversal. Hence there is no homogeneous zero-divisor pair in the quotient. Since it is graded with degree-zero algebra \(\mathbb C\), taking the highest nonzero homogeneous parts of putative zero divisors also rules out inhomogeneous pairs.

Finally, if \(X\) has a finite orbit \(O\), its singleton indicator \(u_O\in A[G]_1\) is not proportional to \(e\) because \(X\) is infinite. It gives a nonzero class with \(u_O^{|O|+1}=0\), so the quotient is not a domain. This proves both directions.
The result extends to every field of characteristic zero. The finite inclusion matrices have integer entries, so their full rank over the complex numbers gives a nonzero integer maximal minor and hence the same rank over such a field. In the finite-witness argument use the transpose pairing instead of the Hermitian pairing; all the ballot vectors are integral and the other steps, including Pouzet’s theorem, hold over the chosen field. The subsidiary product-closure question on Cameron’s problem page follows as well: in the intransitive product action on the disjoint union, the point orbits are just those in the two factors, so a product of two strongly entire actions is strongly entire.
