# Unlabelled sparse incidence matrices and fixed-fold symmetric product actions

Exact scoped draft, 18 December 2026. A weighted form of the leading term is already due to Pittel; the new issue here is removing automorphism weights, with the leading symmetry defect.

## 1. Statement and source scope

Fix an integer \(d\ge2\). On \(d\) disjoint, distinguished parts, consider simple \(d\)-partite \(d\)-uniform hypergraphs with \(n\) edges, each edge taking one vertex of each part, with no isolated vertices. Let \(\mathcal U_{d,n}\) be their isomorphism classes under permutations within the parts, \(U_{d,n}=|\mathcal U_{d,n}|\), and
\[
 I_{d,n}=\sum_{C\in\mathcal U_{d,n}}\frac{1}{|\operatorname{Aut}(C)|}.
\]
Thus \(U_{d,n}\) is also the number of \(n\)-set orbits on \(\mathbb N^d\) for the direct product of \(d\) infinite symmetric groups in product action. Let \(B_n\) be the Bell number and \(w=W(n)\) the positive root \(we^w=n\).

**Theorem.** For each fixed \(d\ge2\), as \(n\to\infty\),
\[
 U_{d,n}\sim \frac{B_n^d}{n!}\exp\!\left(-\frac{W(n)^d}{2n^{d-2}}\right),\qquad
 \frac{U_{d,n}-I_{d,n}}{I_{d,n}}\sim \frac d2\,\frac{W(n)^{d+1}}{n^{d-1}}.                 \tag{1}
\]
A uniform class has a nontrivial part-preserving automorphism with probability asymptotic to \(dW(n)^{d+1}/n^{d-1}\). Conditional on nontrivial automorphisms, with probability tending to one the full part-preserving automorphism group consists of the identity and the single exchange of two leaves in one part whose unique incident edges coincide in every other coordinate.

If a fixed subgroup \(H\le S_d\) is also permitted to permute the parts, the count is asymptotic to \(U_{d,n}/|H|\). Requiring distinct nonempty slices in any specified parts leaves the part-preserving leading equivalent unchanged; the same statement for part-permuting isomorphism holds for \(H\)-invariant such requirements.

For \(d=2\), \(U_{2,n}=F_{0101}(n)\) of Cameron–Prellberg–Stark (CPS), also [OEIS A049311](https://oeis.org/A049311). Their other three \(F_{0j0\ell}\) differ only by forbidding identical nonempty rows and/or columns, so all four have the leading equivalent in (1). Their \(\Phi_{00}\) and \(\Phi_{01}\) additionally identify global transposition and have half that equivalent. In particular \(S_{0j}(n)=o(F_{0j0j}(n))\), \(j=0,1\), for their numbers \(S_{0j}\) of self-dual classes. This is the unlabeled half of the expectation in [CPS 2006, §4, printed p.13](https://webspace.maths.qmul.ac.uk/t.prellberg/papers/pub051.pdf#page=13); see also the rough lower bound only in their §7, p.18. We do not identify independently flipped components or claim anything here about the two labelled \(S_{1j}\).

**Priority.** [Pittel, EJC 7 (2000), R5, Theorem 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r5/pdf/) gives the exact leading probability that \(d\) independent uniform partitions have singleton common refinement. Since such a tuple is exactly an edge-labelled member of \(\mathcal U_{d,n}\), this is already the leading equivalent for \(I_{d,n}\). We include a direct box-collision argument to give the tail and uniformity used below. [Canfield, EJC 8 (2001), R15, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v8i1r15/pdf/) gives its generating-function identity; related product-action cycle-index identities are in [Cameron–Gewurz–Merola 2008](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/product.pdf). [Cameron's 2000 paper, §4.1](https://cs.uwaterloo.ca/journals/JIS/VOL3/groups.html#direct) names this unlabelled orbit sequence. We do not claim novelty for its exact computation by the known finite cycle-index formula (see A049311 and Cameron's Problem 3), the weighted asymptotic, or the CPS asymptotics for row/column-labelled matrices. A targeted search by the sequence, authors, unlabelled enumeration, and both comparison repositories did not locate the unweighted asymptotic or the symmetry law in (1).

## 2. Poisson padding and the old weighted term

Write \([k]=\{1,\ldots,k\}\), allowing \(k=0\). Given a set \(M\) of \(n\) distinct cells in \(\prod_{i=1}^d[k_i]\), write \(\operatorname{Aut}^*(M)\) for its stabilizer of coordinate permutations that fix every unused coordinate label individually. For a class \(C\) with occupied part sizes \(r_i\), the number of representatives in this box is \(\prod_i(k_i)_{\underline{r_i}}/|\operatorname{Aut}(C)|\), and each has \(|\operatorname{Aut}^*(M)|=|\operatorname{Aut}(C)|\). Since \(\sum_{k\ge r}(k)_{\underline r}/k!=e\),
\[
 \begin{split}
 U_{d,n}&= e^{-d}\sum_{k_1,\ldots,k_d\ge0}\frac1{\prod_i k_i!}
               \sum_{|M|=n}|\operatorname{Aut}^*(M)|,\\
 I_{d,n}&= e^{-d}\sum_{k_1,\ldots,k_d\ge0}\frac{\binom{\prod_i k_i}{n}}{\prod_i k_i!}.
 \end{split}                                                               \tag{2}
\]
In the second formula's probability law (divide by \(I_{d,n}\)), the class has law proportional to \(1/|\operatorname{Aut}|\). Independently of that class, \(k_i-r_i\) are independent Poisson variables of mean 1, by the same factorial calculation. This holds also for \(n=0\).

For \(n\ge1\), put \(T_{d,n}=B_n^d/n!\). The elementary identity \(B_n=e^{-1}\sum_{k\ge0}k^n/k!\) follows by summing \(k^n=\sum_{r=0}^n S(n,r)(k)_{\underline r}\). Let independent \(K_1,\ldots,K_d\) have law
\[
 \mathbb P(K_i=k)=e^{-1}k^n/(k!B_n).
\]
With \(P=\prod_iK_i\) and \(\chi_n(P)=(P)_{\underline n}/P^n\) (zero if \(P<n\)), equation (2) gives \(I_{d,n}=T_{d,n}\mathbb E\chi_n(P)\). The box-size law in (2) is the independent law tilted by \(\chi_n\).

We record elementary saddle bounds. Put \(k_*=n/W(n)\), \(\delta_n=n^{-1/4}\), \(F(x)=n\log x-x\log x+x\); \(F'(k_*)=0\). On \([k_*/2,2k_*]\), \(-F''(x)\) lies between \(c n/k_*^2\) and \(C n/k_*^2\), since \(F''=-n/x^2-1/x\). Outside this interval concavity gives tangent-line decay of slope at least \(cW(n)\) away from it, and the endpoint gaps from the maximum are at least \(cn\). Stirling bounds the unnormalized mass at \(k\ge1\) above and below by constant multiples of \(e^{F(k)}/\sqrt k\). Summing these estimates and using the single \(k=\lfloor k_*\rfloor\) term for a lower bound proves, for each fixed \(p\ge0\),
\[
 \mathbb E[(1+K_i/k_*)^p;\ |K_i/k_*-1|>\delta_n]\le e^{-c_p\sqrt n}
\]
for all large \(n\): in the middle interval the gap is \(\Omega(n\delta_n^2)\), and the outside geometric sums absorb any fixed power of \(k/k_*\). Summing instead the \(\asymp k_*/\sqrt n\) terms within \(k_*/\sqrt n\) of the maximum gives
\[
 \sup_k\mathbb P(K_i=k)=O(\sqrt n/k_*).
\]
These estimates also give \(B_{m+1}/B_m=\mathbb E K^{(m)}\sim m/W(m)\) as \(m\to\infty\).

On the event that all \(K_i/k_*\) lie in \(1\pm\delta_n\), \(P\gg n\) and
\[
 \log\chi_n(P)=-\frac{n(n-1)}{2P}+O_d(n^3/P^2)
 = -\frac{W(n)^d}{2n^{d-2}}+o(1)
\]
uniformly: the largest possible error order among these fixed \(d\) is \(O(n^{-1/4}W(n)^2+W(n)^4/n)\) at \(d=2\). Since \(0\le\chi_n\le1\), the exponentially small complement cannot affect this equivalent, even at \(d=2\). Thus
\[
 I_{d,n}\sim T_{d,n}\exp[-W(n)^d/(2n^{d-2})].                                  \tag{3}
\]
The tilted box-size law is within \(o(1)\) in total variation of the independent law: on the indicated event the likelihood ratio is uniformly \(1+o(1)\), and its complement has probability tending to zero under both laws. For any fixed subset \(J\subseteq[d]\), in the tilted law,
\[
 \mathbb E\prod_{i\in J} K_i \sim k_*^{|J|}.                                    \tag{4}
\]
For the complement, independence plus the weighted saddle bound gives \(e^{-c\sqrt n}k_*^{|J|}\) before tilting; division by the normalizer in (3) remains negligible.

## 3. Global positive estimate for the nonidentity terms

Split the first sum in (2) by the number \(j\) of *selected cells* moved by a stabilizer element. Its identity term is exactly \(I_{d,n}\). No nonidentity restriction to occupied coordinates can fix every selected cell: a fixed cell fixes its \(d\) coordinate labels, and all occupied labels occur in cells. Also no permutation of cells moves exactly one. Denote the contributions with \(j\ge2\) by \(R_j\).

For each coordinate permutation, let \(a_i\) be its count of fixed labels and \(s_i=k_i-a_i\) its support. In any admissible pair there are no unused moved labels, so \(0\le s_i\le j\). There are at most \(k_i!/a_i!\) permutations with this support size. The ambient cell permutation has \(\prod a_i\) fixed cells. The number \(D\) of other cells satisfies
\[
 D=\prod_i(a_i+s_i)-\prod_i a_i\le d\,j\bigl(\textstyle\sum_i a_i+j\bigr)^{d-1}.
\]
This follows by telescoping the product, as every factor other than the increment is at most \(\sum_i a_i+j\). Nonfixed cells form cycles of lengths at least two. The number of unions of their cycles of total size \(j\) is at most \((eD/j)^{j/2}\): it is zero for \(D<j\); otherwise for \(z=\sqrt{j/D}\le1\), the generating polynomial for unions is at most \(e^{Dz^2/2}\) because each cycle contributes \(1+z^\ell\) and there are at most \(D/2\) cycles. Divide by \(z^j\). Independently choose the \(n-j\) fixed cells. Summing over the at most \((j+1)^d\) support vectors, and discarding only the requirement that each moved label be occupied in the resulting upper bound, yields
\[
 R_j\le (j+1)^d I_{d,n-j}\,(C_d n)^{(d-1)j/2}.                                 \tag{5}
\]
Indeed the weighted sum over the \(a_i\) before the final estimate is \(I_{d,n-j}\) times the expectation of \([ed(\sum a_i+j)^{d-1}]^{j/2}\) in the second law of (2) with \(n-j\) cells. There \(\sum a_i+j\le dn+Y\), \(Y\sim\operatorname{Pois}(d)\), because each occupied size is at most \(n-j\). For \(p=(d-1)j/2\le (d-1)n/2\), \((dn+Y)^p\le (2dn)^p+(2Y)^p\), and \(Y^p\le(p/e)^p e^Y\); the bound follows with a constant depending only on \(d\). Thus even the very far off-saddle boxes are included in (5).

Here are the ratio bounds that sum (5). From the Bell ratio in §2, adjusted at small indices, \(B_m/B_{m-1}\ge c\,m/\log(m+2)\) for all \(m\ge1\). Consequently
\[
 \frac{T_{d,n-j}}{T_{d,n}}\le
   \left(\frac{C_d\log^d(n+2)}{n^{d-1}}\right)^j,\qquad 0\le j\le n.             \tag{6}
\]
In this calculation the denominator product of the largest \(j\) integers at most \(n\) is at least \((n!)^{j/n}\ge(n/e)^j\). For \(j\le L\log n\) with fixed \(L\), (3) shows the \(I\)-ratio obeys (6) up to one constant factor: the exponent difference is \(o(1)\), using \(W'(x)\le1/x\) if \(d=2\), and the exponents themselves tend uniformly to zero if \(d\ge3\). For larger \(j\), \(I_{d,n-j}\le T_{d,n-j}\) and (3) give at most the additional factor \(2\exp((\log n)^2/2)\) for all large \(n\). Put \(b_n=C_d\log^d(n+2)/n^{(d-1)/2}\); it is eventually less than \(n^{-1/3}\). In (5), the sum for \(3\le j\le L\log n\) is \(O_d(b_n^3) I_{d,n}\) by summing the polynomial times geometric series. For \(j>L\log n\), the extra factor \(2\exp((\log n)^2/2)\) is swallowed by \(b_n^j\) with fixed sufficiently large \(L\): for example the sum is at most \(2n(n+1)^d e^{(\log n)^2/2} n^{-(L/3)\log n}I_{d,n}\). We have proved
\[
 \sum_{j\ge3} R_j/I_{d,n}
 =O_d\!\left(\frac{\log^{3d}(n+2)}{n^{3(d-1)/2}}\right)
 =o_d\!\left(\frac{W(n)^{d+1}}{n^{d-1}}\right).                                  \tag{7}
\]

## 4. The exact two-cell term and typical symmetries

When \(j=2\), the nonempty set \(J\subseteq[d]\) of moving coordinates has exactly one transposition per coordinate in \(J\) and identity elsewhere. In the chosen two-cell orbit all transposed labels must be occupied. Hence in each moved coordinate the pair uses both labels, and in each fixed coordinate it uses one common label. There are \(2^{|J|-1}\prod_{i\notin J}a_i\) choices of such orbits. The support permutation count divided by each \(k_i!\) is \(1/(2a_i!)\) in the moved coordinates, \(1/a_i!\) elsewhere. Thus the exact formula is
\[
 R_2=\frac12\, I_{d,n-2}\,
      \mathbb E_{n-2}\left[\sum_{\varnothing\ne J\subseteq[d]}\prod_{i\notin J}K_i\right],        \tag{8}
\]
where the expectation uses the box law in (2) at \(n-2\). By (4) the expectation is asymptotic to \(d(n/W(n))^{d-1}\); all \(|J|\ge 2\) terms have smaller order. By (3) and the adjacent Bell ratios, \(I_{d,n-2}/I_{d,n}\sim W(n)^{2d}/n^{2(d-1)}\). Combining (7) and (8) proves both equivalents in (1).

For the probability statement, write \(A=|\operatorname{Aut}(C)|\), \(t\) for the number of its elements acting on edges as transpositions, and \(u=A-1-t\). The action on edges is faithful by the argument at the start of §3. If \(t\ge2\), the product of one fixed transposition with any other transposition is a distinct element moving at least three edges, whence \(u\ge t-1\). If \(A\ge3\), then also \(u\ge1\) when \(t\le1\), so in all cases \(t+u\le3u\) for \(A\ge3\). The count of such classes is at most \(\frac92\sum_{j\ge3}R_j\), because \(1\le\frac32(A-1)/A\le\frac92 u/A\) for them. Classes of order 2 whose involution moves \(\ge3\) edges are at most \(2\sum_{j\ge3}R_j\). Classes of order 2 whose involution moves two edges in at least two coordinates contribute negligibly by the corresponding terms of (8). The remaining classes with automorphisms have order 2 and a transposition in just one part. Its two moved labels have each exactly one selected cell, which coincides in every other coordinate. Each such class contributes exactly \(1/2\) to \(R_2\). This proves the probability and conditional description, including both coefficients in (1).

## 5. Quotienting the parts and forbidding repeated slices

The uniform class law and the law proportional to \(1/A\) differ by at most \((U_{d,n}-I_{d,n})/U_{d,n}=o(1)\) in total variation: the former dominates \(I_{d,n}/U_{d,n}\) times the latter pointwise. In the weighted law, extend the occupied part sizes \(r_i\) by the independent Poisson padding of (2). If \(r_i=r_\ell\), then \(|K_i-K_\ell|\) is at most the sum of their two Poisson paddings. Given \(L\) fixed, the chance of \(|K_i-K_\ell|\le L\) in the tilted law is \(o(1)\), since it is so in the independent law by the anti-concentration bound of §2 and the two laws are \(o(1)\) apart. Thus \(\limsup\mathbb P(r_i=r_\ell)\le\mathbb P(\operatorname{Pois}(2)>L)\); let \(L\to\infty\). A class fixed by a nonidentity part permutation has equal occupied sizes in two parts, so the number of classes with nontrivial stabilizer in \(H\) is \(o(U_{d,n})\). Finite Burnside gives \(U_{d,n}/|H|\) to leading order.

Finally, two identical nonempty slices in a part can be swapped, fixing the other parts and the graph. Thus every part-preserving rigid class passes every corresponding distinctness restriction; the restricted class sets differ by \(o(U_{d,n})\), as do their \(H\)-quotients when the restriction is \(H\)-invariant. This proves all the incidence-matrix consequences stated above.
