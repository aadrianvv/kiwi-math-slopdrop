# Typical fibers of the Hamming weight enumerator in every rank

Fix a prime power \(q=p^h\). Let \(C\) be uniform among the \(r\)-dimensional subspaces of \(\mathbb F_q^n\), and write \(W_C(t)=\sum_{c\in C}t^{\mathrm{wt}(c)}\). We identify codes by coordinate permutation, independent nonzero coordinate scalings, and a common field automorphism. The length and alphabet are fixed. Let \(\mathcal N(C)\) be the number of such equivalence classes with the same \(W_C\), and put \(d=\min(r,n-r)\).

**Theorem.**
1. For \(d\le1\), or \(d=2\) and \(q\in\{2,3,4\}\), \(\mathcal N(C)=1\) for every code.
2. For \(d\ge3\), or \(d=2\) and \(q\ge5\), \(\mathcal N(C)>1\) with probability \(1-o_q(1)\), uniformly over those dimensions. If \(d\to\infty\), the number of inequivalent companions tends to infinity in probability. If \(d\ge\eta n\) for fixed \(\eta>0\), it is at least \(q^{c_{q,\eta}n^2}\) with probability \(1-o_{q,\eta}(1)\), for some \(c_{q,\eta}>0\).
3. At fixed \(d=2\) the generic number is exactly \((q+1)!/(h\,q(q^2-1))\), including the three cases where this equals one.

The exact prior target is [E. J. Cheon, *Equivalence of linear codes with the same weight enumerator*, 2006, pp. 567–576](https://www.jams.jp/scm/contents/e-2006-6/2006-52.pdf), which studies when a code is determined by this invariant, gives families of unique or nonunique weight enumerators, and proves the binary and ternary dimension-two uniqueness (Theorem 2.3). It does not pose a numbered random-model conjecture; the result here answers the typical form of that older classification question in every dimension. Congruence collisions at fixed small rank and information loss at positive rate are rather different mechanisms. Neither the original invariant nor existence of collisions is new.

## 1. Duality and projective occupancy

The usual MacWilliams identity makes the enumerator of the dual a deterministic function of the enumerator and conversely. Duality exchanges \(r\) and \(n-r\), preserves uniform subspace laws, and preserves the equivalence convention (inverse transpose on linear monomial matrices, and the same field automorphism). Thus assume \(r=d\le n/2\). The cases \(r=0,1\) are immediate.

Sample a random \(r\times n\) generator matrix with independent uniform columns, conditioned on full rank. This gives the uniform code law since every row space has the same number of ordered bases. The unconditioned rank failure is less than \(q^{r-n}\) by a union bound over nonzero annihilating functionals. Let \(z\) be the number of its zero columns and \(N=n-z\). Conditional on \(z\), the multiplicities \(a_P\) at the \(P_r=(q^r-1)/(q-1)\) points of the projective space \(PG(r-1,q)\) have the uniform-category multinomial law with \(N\) trials. The zero-column count and the vector \(a\) modulo the projective semilinear group determine its code equivalence class exactly: invertible row maps, common field automorphisms, and the coordinate operations give precisely the semilinear multiset action; matching projective columns after such an action can independently be rescaled. The group has size at most \(h q^{r^2}\). The zero count itself is given by the enumerator because each nonzero coordinate contributes \(q^r-q^{r-1}\) to the total weight over the code.

Write \(U\) for the square hyperplane-by-point incidence matrix, and \(b=Ua\) for the sums of multiplicities on each hyperplane. A nonzero functional with hyperplane \(H\) gives weight \(N-b_H\), so \(W_C\) consists of its constant 1 and \(q-1\) copies of each weight in this multiset. Write \(K=(q^{r-1}-1)/(q-1)\), the number of points in a hyperplane, also the number of hyperplanes through a point. In particular \(\sum_H b_H=KN\) holds exactly.

## 2. Fixed dimensions: modular companions

Suppose first \(r=2\). Here hyperplanes are just projective points, so the enumerator recovers the unordered multiplicity vector. The group \(P\Gamma L_2(q)\) acts faithfully on the \(q+1\) points and has order \(h q(q^2-1)\). For \(q=2,3,4\) this equals \((q+1)!\), hence every code is determined. For fixed \(q\), with probability \(1-o(1)\) all projective multiplicities are positive and pairwise distinct (multinomial law with finitely many categories of positive size; the pairwise difference has atom probability \(O_q(n^{-1/2})\)). All \((q+1)!\) assignments of the multiset to the points then span and are realized, and the group acts freely, giving the exact generic number in the theorem. It is strictly larger than one for \(q\ge5\), since \((q-2)!>h\).

For fixed \(r\ge3\), let
\[
m=q^{r-2},\qquad \lambda=\frac{q^{r-2}-1}{q-1}.
\]
Two distinct hyperplanes meet in exactly \(\lambda\) projective points, and two distinct projective points lie together in exactly \(\lambda\) hyperplanes. Hence
\[
U^{\mathsf T}U=UU^{\mathsf T}=mI+\lambda\mathbf 1\mathbf 1^{\mathsf T}.
\]
All hyperplane sums are pairwise distinct with probability \(1-o(1)\): the difference of two of them, conditional on \(z\), is a sum of iid steps in \(\{0,1,-1\}\) with both signed step probabilities equal and positive constants depending only on \(q,r\). Its atom at zero is \(O_{q,r}(N^{-1/2})\), for example by conditioning on the number of nonzero summands and applying the central binomial bound, and there are finitely many pairs. With the same high probability all coordinates of \(a\) are \(N/P_r+O_{q,r}(n^{2/3})\), and all \(b_H\) are \(KN/P_r+O_{q,r}(n^{2/3})\), by elementary multinomial concentration. We may restrict to \(N\ge n/2\), an event of probability tending to one.

Since \(P_r>m\), two distinct hyperplane sums have the same residue modulo \(m\). Transpose them to obtain \(b'\), and set \(a'=a+U^{\mathsf T}(b'-b)/m\). This is an integer vector with the same total \(N\), since the sum of \(b'-b\) is zero; it differs from \(a\) by \(O_{q,r}(n^{2/3})\) in each entry and is therefore positive. The formula for \(UU^{\mathsf T}\) gives \(Ua'=b'\). Add the same \(z\) zero columns; the new generator spans and has the same enumerator. It is inequivalent: because the original \(b_H\) are all different, an equivalence must induce on the projective dual the single transposition of those two hyperplanes. No projective collineation can transpose two dual points and fix the others when \(r\ge3\). Choose a dual line through one moved point and not the other; it has at least two fixed points, forcing invariance of the line, which the swap contradicts.

## 3. Diverging sublinear dimensions: occupancy information exceeds spectrum information

Suppose \(r\to\infty\) and \(r=o(n)\). Set \(P=P_r\) and condition on \(z\), with \(N=n-z\ge n/2\). This restriction holds with probability \(1-o(1)\), e.g. by Markov since \(\mathbb E(z/n)=q^{-r}\). The following bounds are uniform in \(N\in[n/2,n]\).

Each \(b_H\) is \(\operatorname{Bin}(N,K/P)\) under the independent-column experiment conditional on \(z\), even before full-rank conditioning. Hoeffding and a union bound show that, with probability \(1-o(1)\), all \(P\) values lie in a deterministic interval of \(L=O(\sqrt{N\log P})\) integers, centered at \(KN/P\). Take specifically \(L\) from radius \(2\sqrt{N\log P}\), up to rounding, so \(L\asymp\sqrt{N\log P}\). Their multiset cardinality and total are fixed. Deleting the largest entry is injective on these multisets, since the omitted value is recovered from \(KN\). Thus the number \(B\) of possible typical profiles satisfies
\[
B\le {L+P-2\choose P-1}.
\tag{1}
\]
In particular \(\log B\le (P-1)\log(e(1+L/(P-1)))\) and \(\log B\le L\log(e(1+P/L))\).

Let \(p_{\max}\) be the maximum probability of one occupancy vector in the multinomial law. For \(P\le N\), regard this law as independent \(\mathrm{Pois}(N/P)\) variables conditioned on their sum \(N\). The conditioning denominator is at least \(c/\sqrt N\), and each Poisson peak is at most \(C/\sqrt{N/P}\) by Stirling. It follows that
\[
-\log p_{\max}\ge \frac{P-1}{2}\log(N/P)-O(P)-\tfrac12\log P .
\tag{2}
\]
When \(N/P\) stays in \([1,K_0]\) for fixed \(K_0<\infty\), every Poisson peak is at most a fixed \(\theta_{K_0}<1\); the same conditioning gives \(-\log p_{\max}\ge c_{K_0}P-O(\log N)\). When \(P\ge N\), the maximum occupancy mass is attained with only zero and one entries (these minimize the product of entry factorials), and is \(N!/P^N\). Thus in that range \(-\log p_{\max}\ge N(1+\log(P/N))-O(\log N)\).

Define the available information gap
\[
\Delta=-\log p_{\max}-\log B-\log(h q^{r^2}).
\]
We verify \(\Delta\to\infty\) uniformly in the stated \(N\)-range; in fact it grows at least a fixed positive constant times \(P\) in the first three cases below, and at least a fixed positive constant times \(N\) in the last.
- If \(P\le L\), use the first bound in (1) and (2). Since \(L=O(\sqrt{N\log P})\), subtraction cancels the \(\frac{P-1}{2}\log N\) terms and leaves
\[
\Delta\ge \frac{P-1}{2}\big(\log P-\log\log P\big)-O_q(P+r^2),
\]
which grows faster than \(P\).
- If \(L<P\le N/K_0\), use \(B\le 2^{P+L}\le 2^{2P}\) and (2). Choose the fixed \(K_0\) sufficiently large; then (2) less \(2P\log2\) and the \(O_q(r^2)\) group cost exceeds a positive multiple of \(P\), since \(r^2=o(P)\).
- If \(N/K_0<P\le N\), the bounded-mean Poisson estimate gives a positive constant times \(P\); the second bound in (1) is \(O(\sqrt N(\log N)^{3/2})=o(P)\), and \(r^2=o(P)\).
- If \(N\le P\le N^2\), the last multinomial bound gives at least \(N-O(\log N)\), and again the profile and group terms are \(O_q(\sqrt N(\log N)^{3/2}+(\log N)^2)=o(N)\). If \(P>N^2\), the same lower bound is \(\Omega(N\log P)\); the profile bound is \(O(\sqrt{N\log P}\log P)=o(N\log P)\) and the group cost is \(O_q((\log P)^2)=o(N\log P)\), since \(\log P=O_q(r)=o(N)\).

For a fixed \(z\), one weight enumerator with at most \(R\) equivalence classes is supported on at most \(R h q^{r^2}\) occupancy vectors of full-rank generators. Therefore the probability of full rank, a typical enumerator, and fewer than \(e^{\Delta/2}\) equivalence classes is at most \(B e^{\Delta/2} h q^{r^2} p_{\max}=e^{-\Delta/2}\). Averaging over \(z\) and conditioning on full rank proves the desired diverging companion count. This counting step concerns the probability of having **any** inequivalent companion, not the chance that two independently sampled codes happen to match.

## 4. Positive rate: variance gives exponentially many companions

Now let \(\eta n\le r\le n/2\). Directly sample a uniform subspace \(C\) of dimension \(r\). For each \(j\ge1\), let \(X_j\) count one-dimensional subspaces of \(C\) of Hamming weight \(j\), so \(A_j=(q-1)X_j\). Each ambient projective line is included with probability \(t=(q^r-1)/(q^n-1)\). Two distinct lines are both included with probability \(t(q^r-q)/(q^n-q)\le t^2\). Thus \(\operatorname{Var}X_j\le\mu_j=\mathbb E X_j\) for every \(j\), and the means are
\[
\mu_j=t\,{n\choose j}(q-1)^{j-1}.
\]
By Chebyshev and a union bound, with probability \(1-O(n^{-3})\) all \(X_j\) differ from \(\mu_j\) by at most \(n^2\max(1,\sqrt{\mu_j})\). For all \(j\), \(\mu_j\le C_q q^r\). For a fixed positive fraction \(0<j\le t_q n\) with \(t_q>0\) sufficiently small, the binomial entropy bound gives \(\binom n j(q-1)^j\le q^{n/2}\), so \(\mu_j=O_q(1)\) there. Each integer \(X_j\) contributes at most the length of its prescribed interval plus two choices. The simultaneous number \(B_n\) of spectrum choices thus obeys
\[
\log_q B_n \le (1-t_q)\frac{rn}{2}+O_q(n\log n).
\]
There are at least \(q^{r(n-r)}\) uniform subspaces, and any semilinear monomial orbit has size at most \(h\,n!(q-1)^n=q^{O_q(n\log n)}\). Typical spectra with at most \(q^{c n^2}\) classes can therefore contain only
\[
q^{(1-t_q)rn/2+c n^2+O_q(n\log n)}
\]
subspaces. Since \(r(n-r)\ge rn/2\) and \(r\ge\eta n\), their fraction tends exponentially to zero for \(0<c<t_q\eta/2\).

Finally, for arbitrary dimensions outside the exact low-rank exceptions, a subsequence either has fixed \(r\), or \(r\to\infty\) with a further subsequence on which \(r/n\) converges. Sections 2–4 cover each such subsequence, giving the claimed uniform probability and the diverging count when \(d\to\infty\).

## 5. Scope and priority

Cheon’s paper treats nondegenerate codes by default. Zero coordinates here are accounted for explicitly, and can instead be excluded by conditioning \(z=0\) in the occupancy proof. In positive rate they are already absent with high probability. The projective-system representation and MacWilliams identity are classical, credited in Cheon §1. The paper provides chosen exact collisions, not their typical multiplicity; the high-rate claim is not just a pair of examples. [Overbeck–Sendrier, *Code-based cryptography*, 2009, p. 118](https://doi.org/10.1007/978-3-540-88702-7_4) informally calls inequivalent equal-spectrum comparisons a small-probability event, without specifying this existential conditional experiment. A small matching probability under **two independent random draws** is compatible with enormous fibers of a typical draw.

[Maynard–Siemons 1998](https://doi.org/10.1002/%28SICI%291520-6610%281998%296%3A4%3C285%3A%3AAID-JCD6%3E3.0.CO%3B2-B) ask reconstruction from a collection of full puncture or residual codes, which supplies different data. No arbitrary puncture-deck conjecture is claimed here. Targeted primary searches for a typical or asymptotic classification of weight-enumerator equivalence fibers did not locate an exact predecessor; this is not a guarantee of priority.