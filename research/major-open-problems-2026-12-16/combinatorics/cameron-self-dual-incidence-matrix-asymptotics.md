# Exact asymptotics for transpose-self-dual incidence matrix classes

Same-package companion to the part-preserving unlabelled incidence-matrix theorem, 18 December 2026. This note is self-contained apart from the elementary Bell saddle estimates recalled in §3. It treats the rare self-dual classes, not merely their disappearance in the leading all-class count.

Let \(S_{01}(n)\) count the \(0\)-\(1\) matrices with \(n\) ones and no zero row or column, up to independent permutations of rows and columns, whose class is fixed under transposition. Let \(S_{00}(n)\) further require all rows and all columns distinct. Write \(B_n\) for the Bell number, \(A_n\) for the number of involutions on \([n]\) including the identity, and \(w=W(n)\) for \(we^w=n\).

**Theorem.** As \(n\to\infty\),
\[
 S_{00}(n)\sim S_{01}(n)\sim
 \frac{B_n A_n}{n!}\exp\!\left(-W(n)-\frac{W(n)^2}{4}\right).                     \tag{1}
\]
Almost every self-dual class has a representative that is literally a symmetric matrix. More precisely, under a uniform self-dual class followed by a uniform part-interchanging automorphism of that class, the probability that it is not an involution is \(O(\log^3(n+2)/\sqrt n)\).

**Source scope.** These are the two unlabelled self-dual counts in [Cameron–Prellberg–Stark, EJC 13 (2006), R85, §4, printed p.13](https://webspace.maths.qmul.ac.uk/t.prellberg/papers/pub051.pdf#page=13), who provided a separate asymptotic (Proposition 4.2) for the ordered-row/column \(S_{11}\), and proposed \(S_{ij}=o(F_{ijij})\) in all four cases. Here (1) determines the two unlabelled \(S_{0j}\) themselves. The diagonal/off-diagonal saddle is the factorial-padding version of their geometric-padding computation for \(S_{11}\); the extra step is the all-support bound for non-involutive interchanges. Related finite product-action cycle-index constructions are in [Cameron–Gewurz–Merola 2008](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/product.pdf). Targeted searches by exact class, authors, and transpose count did not locate an earlier equivalent for \(S_{00}\) or \(S_{01}\).

## 1. Normalize an interchange before padding

A transpose-self-dual class is a simple bipartite graph admitting an automorphism that exchanges its two distinguished parts. Their occupied sizes must coincide. The group \(G\) of part-preserving automorphisms has the same size as the coset of part-interchanging automorphisms, when that coset exists. Weight each interchange by \(1/|G|\) within its class, so the entire coset contributes one. For a class with two equal sizes \(r\) there are \((r!)^2/|G|\) ordered matrix representatives, giving the same weighted count by assigning mass \(1/(r!)^2\) to each pair (representative, interchange).

On the labelled \(r\times r\) box, an interchange consists of bijections \(f\) from rows to columns and \(g\) from columns to rows; on cells its action is \((i,j)\mapsto(g(j),f(i))\). For each choice of \(f\), relabel columns by \(f^{-1}\), leaving it in the form
\[
 T_\pi(i,j)=(\pi(j),i),\qquad \pi=g f.
\]
All \(r!\) choices give the same normalized count. In a \(T_\pi\)-invariant cell set the occupied row and column labels coincide (the image column labels are the original row labels). The common occupied subset is \(\pi\)-invariant. Extend to any \(k\ge r\) by requiring \(\pi\) to fix all unused labels. Let \(N_n(k,\pi)\) be the number of \(n\)-cell subsets of \([k]^2\) satisfying these requirements. For a fixed occupied size \(r\), \(\binom{k}{r}\) choices of occupied labels contribute from size \(k\), and \(e^{-1}\sum_{k\ge r}\binom{k}{r}/k!=1/r!\). Our exact identity is therefore
\[
 S_{01}(n)=e^{-1}\sum_{k\ge0}\frac1{k!}\sum_{\pi\in S_k}N_n(k,\pi).                \tag{2}
\]
Its identity-permutation part is
\[
 J_n=e^{-1}\sum_{k\ge0}\frac{1}{k!}
 \sum_{j=0}^{\lfloor n/2\rfloor}
       \binom{k(k-1)/2}{j}\binom{k}{n-2j}.                                      \tag{3}
\]
The inner sum enumerates symmetric matrices by choosing \(j\) off-diagonal pairs and \(n-2j\) diagonals. Since \(\pi=\mathrm{id}\) exactly when the interchange squares to the identity, \(J_n\) is also the sum, over all self-dual classes, of the fraction of their interchanges that are involutions.

## 2. The non-involutive portion is negligible

Fix \(\pi\) with \(a\) fixed and \(s\) moved labels. The \(a^2\) fixed-label-square cells form the usual transpose orbits. All other cells form \(T_\pi\)-orbits of length at least three: \(T_\pi^2(i,j)=(\pi(i),\pi(j))\), which fixes a cell only if both labels are fixed. Suppose \(b\) of these other cells are selected in an admissible set. Each moved label is occupied, and there are \(b\) such selected cells, so \(s\le b\). A nonidentity term has \(b\ge3\). The number \(D\) of those other cells is \(2as+s^2\le b(2a+b)\). The number of unions of their orbits of total size \(b\) is at most \((eD/b)^{b/3}\) (zero if \(D<b\)). Indeed at \(z=(b/D)^{1/3}\le1\) the orbits' choice polynomial is at most \(\exp(Dz^3/3)\), and dividing by \(z^b\) bounds the coefficient. Independently choose a symmetric \((n-b)\)-cell set inside the fixed square. The permutation count with the given support size is at most \(k!/a!\). Consequently, summing the at most \(b+1\) support sizes,
\[
 0\le S_{01}(n)-J_n\le\sum_{b=3}^n(b+1)(Cn)^{b/3}J_{n-b}.                      \tag{4}
\]
To see the bound on the \(a\)-moment explicitly, the probability law normalizing (3) at \(m=n-b\) has \(a=r+Z\), where \(r\) is the occupied size in the chosen symmetric matrix and \(Z\) is independent Poisson of mean 1. This follows by summing \(\binom{a}{r}/a!=1/(r!(a-r)!)\). Hence \(2a+b\le2n+2Z\). For each \(p=b/3\le n/3\) its \(p\)-moment is at most \((Cn)^p\), since \((2n+2Z)^p\le(4n)^p+(4Z)^p\), \(Z^p\le(p/e)^p e^Z\), and \(\mathbb E e^Z<\infty\). This proves (4) without restricting the fixed-size square to a probable range.

## 3. Saddle for the involutive portion, and ratio control

Put \(T_n=B_n A_n/n!\). Let independent \(K\) and \(L\) be given by
\[
 \mathbb P(K=k)=e^{-1}k^n/(k!B_n),\qquad
 \mathbb P(L=\ell)=\frac{n!}{A_n\,\ell!\,J!\,2^J},\quad J=(n-\ell)/2,
\]
where \(0\le\ell\le n\) has the parity of \(n\). Thus \(L\) is the fixed-point count in a uniform involution. By (3), \(J_n/T_n\) is the mean under this product law of
\[
 \left(1-\frac1K\right)^J
 \frac{(\binom K2)_{\underline J}}{\binom K2^{\,J}}\,
 \frac{(K)_{\underline L}}{K^L}.
\]
Here a zero-order falling-factorial ratio is one, and when \(K<2\) and \(J>0\) the entire expression is zero. This follows by dividing each term of (3) by \(K^n/(J!L!2^J)\), and the expression is between zero and one.

The Stirling saddle for \(K\) gives \(|K/(n/w)-1|\le n^{-1/4}\) except with probability at most \(e^{-c\sqrt n}\). For completeness its exponent is \(F(x)=n\log x-x\log x+x\), maximized at \(n/w\); on \([n/(2w),2n/w]\) the curvature \(-F''\) is comparable to \(w^2/n\), and outside this interval the concave tangent-line bounds give geometric tails. The one term at the integer nearest the maximum gives an adequate Stirling lower bound for normalization. This proof works with any fixed polynomial in \(K/(n/w)\) multiplying the tail, so also \(B_{m+1}/B_m=\mathbb E K^{(m)}\sim m/W(m)\).

The corresponding involution estimate is \(|L/\sqrt n-1|\le n^{-1/8}\) except with probability at most \(e^{-c n^{1/4}}\). The consecutive parity-step likelihood ratio is \((n-\ell)/((\ell+1)(\ell+2))\), decreasing through one within bounded distance of \(\sqrt n\). On \([\sqrt n/2,2\sqrt n]\) its logarithmic derivative in \(\ell\) is \(\le-c/\sqrt n\). Relative distance \(n^{-1/8}\) means displacement \(n^{3/8}\), and summing log ratios from a mode gives an exponential loss \(e^{-c n^{1/4}}\) up to a polynomial factor. Outside the interval monotonicity gives no bigger terms. Normalizing by a mode term proves the estimate, with a change of constant.

On the common typical event apply the expansion \(\log((N)_{\underline h}/N^h)=-h(h-1)/(2N)+O(h^3/N^2)\) to the two factors. Then the displayed product has logarithm
\[
 -J/K-\frac{J(J-1)}{K(K-1)}-\frac{L(L-1)}{2K}+o(1)=-w-w^2/4+o(1)
\]
uniformly. Indeed \(J=n/2+O(\sqrt n)\), \(L^2=n(1+O(n^{-1/8}))\), and \(K=(n/w)(1+O(n^{-1/4}))\); the errors in the falling products are \(O(w^4/n+w^2/\sqrt n)=o(1)\). The complement is negligible against \(e^{-w-w^2/4}\) by the exponential tail estimates. Thus
\[
 J_n\sim T_n e^{-w-w^2/4},\qquad J_n\le T_n.                                   \tag{5}
\]

For all \(m\ge1\), the adjacent involution ratio satisfies
\(\sqrt m\le A_m/A_{m-1}\le1+\sqrt m\). This holds at \(m=1\), and the recurrence \(A_m=A_{m-1}+(m-1)A_{m-2}\) with the previous bounds gives an upper bound \(1+\sqrt{m-1}\) and the lower bound
\(\sqrt{m-1}+1/(1+\sqrt{m-1})\ge\sqrt m\). From the Bell ratio and \((n)_{\underline b}\ge(n/e)^b\), it follows that \(T_{n-b}/T_n\le(C\log(n+2)/\sqrt n)^b\). By (5), this also bounds \(J_{n-b}/J_n\) up to a constant factor when \(b\le L_0\log n\) with \(L_0\) fixed, since \(W'(x)\le1/x\) makes the exponent difference \(o(1)\) in that range. For larger \(b\) an extra factor \(\exp(O((\log n)^2))\) suffices by \(J_{n-b}\le T_{n-b}\). In (4) the resulting geometric factor per \(b\) is \(C\log(n+2)/n^{1/6}\), eventually below \(n^{-1/7}\); take \(L_0\) large to beat the extra factor for larger \(b\). The small range sums from \(b=3\), giving
\[
 (S_{01}(n)-J_n)/J_n=O(\log^3(n+2)/\sqrt n).
\]
This proves (1) for \(S_{01}\) and the probability statement. A class with an involutive interchange has a symmetric representative by the normalization in §1.

## 4. Distinctness restrictions and the four ratios

If a self-dual class has two identical rows, fix the part-preserving automorphism \(\sigma\) that swaps those two vertices and fixes every vertex in the other part. For each involutive interchange \(\tau\), the map \(\tau\mapsto\tau\sigma\) is injective and yields a non-involutive interchange: \((\tau\sigma)^2=(\tau\sigma\tau^{-1})\sigma\) is a product of nontrivial permutations on disjoint parts. The same reasoning applies if columns repeat. Thus at least half of a repeated-slice class's interchanges are non-involutive, and
\[
 0\le S_{01}(n)-S_{00}(n)\le2(S_{01}(n)-J_n)=o(S_{01}(n)).
\]
This finishes the two equivalents.

Together with the companion asymptotic for \(F_{0j0j}\), this yields \(S_{0j}=o(F_{0j0j})\), \(j=0,1\). The two ordered ratios need no new saddle. Both \(F_{1010}\) and \(F_{1111}\) count all \(n!\) permutation matrices of size \(n\), and \(S_{10}\le S_{11}\). Symmetric ordered incidence matrices have size at most \(n\). Padding with zero rows and columns to \(n\times n\) bounds their number by
\[
 2^n \sum_{j=0}^{\lfloor n/2\rfloor} \binom{\binom n2}{j}
   \le \exp\bigl(\tfrac12 n\log n+O(n)\bigr).
\]
This also follows from the CPS \(S_{11}\) result. Therefore the full four-way expectation \(\Phi_{ij}\sim F_{ijij}/2\) holds. We claim no exact equivalent here for ordered distinct-row \(S_{10}\) or \(F_{1010}\).
