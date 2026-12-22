# Sharp asymptotic enumeration of interval graphs

Let \(A_n,B_n\) count unlabelled and labelled interval graphs on \(n\) vertices, respectively. Let \(F_n,\ell_n\) count unlabelled and labelled interval **orders** on \(n\) elements, respectively; \(F_n\) is the \(n\)-th Fishburn number. Then
\[
\boxed{\displaystyle
 A_n\sim \tfrac12 F_n
 \sim\frac{6\sqrt3\,e^{\pi^2/12}}{\pi^{5/2}}\,
        n!\sqrt n\left(\frac6{\pi^2}\right)^n,\qquad
 B_n\sim \tfrac12\ell_n
 \sim\frac{6\sqrt3}{\pi^{5/2}}\,
        (n!)^2\sqrt n\left(\frac6{\pi^2}\right)^n .}
\tag{1}
\]
In fact the reductions \(2A_n/F_n,\ 2B_n/\ell_n\) have error \(O(\log n/n)\) from 1. The multiplicative factor \(1/2\) arises because almost every graph in either model has exactly two compatible orders on its vertex set, reverses of one another, and almost all the compatible unlabelled orders are not self-dual.

**Original question and priority.** [Hanlon, *Counting interval graphs* (1982), §8, p. 420](https://doi.org/10.1090/S0002-9947-1982-0662044-8) explicitly asks for the asymptotic number of interval graphs, after deriving recursive generating functions in Theorems 3 and 4. This is his general interval-graph question, not the unit-interval case already treated in his §7. [Yang–Pippenger](https://doi.org/10.1090/bproc/27) answer Hanlon’s separate ordinary generating function radius question; [Acan, Remark 2](https://arxiv.org/abs/1810.02040) explicitly distinguishes that result from the asymptotic equivalent. [Bukh–Jeffs, *Enumeration of interval graphs and \(d\)-representable complexes*, Theorem 1 and §5](https://arxiv.org/pdf/2203.12063#page=2) (preprint 2022, version of record 2025, Israel J. Math. volume dated 2026) give the logarithmic asymptotics in both models with an \(O(\log n)\) error, via a comparison with interval orders at shifted sizes. [Fishburn (1985)](https://doi.org/10.1016/0012-365X(85)90042-1) and [Fiori-Carones–Marcone](https://arxiv.org/abs/2101.09111) characterize unique orderability (the latter also for infinite connected graphs); we do not claim that characterization. The new estimate is that the order-changing modules have negligible mass in the Fishburn model, giving sharp equivalents at the *same* size; focused searches located no previous such equivalents.

## 1. Inputs and the two counting models

An interval order \(P\) is defined by a finite list of nonempty intervals with \(u<v\) exactly when the interval of \(u\) lies wholly before that of \(v\). Its comparability graph \(C\) and its interval graph \(G\) are complements. Every interval graph occurs this way. Equivalently a finite order is an interval order if and only if it has no induced sum of two disjoint two-element chains (\(2+2\)). We use its canonical Fishburn matrix: an upper triangular matrix of nonnegative integers with no zero row or column, whose entry at \((i,j)\) is the number of copies of interval \([i,j]\). Each unlabelled interval order corresponds to one such matrix, and its dual corresponds to reflection in the antidiagonal. See [Jelínek, *Counting general and self-dual interval orders*, §1](https://arxiv.org/pdf/1106.2261#page=2).

We use [Zagier's Fishburn asymptotic, as stated in Brightwell–Keller Theorem 1](https://arxiv.org/pdf/1111.6766#page=1), and Brightwell–Keller Theorem 6 for labelled orders:
\[
 F_n\sim c_0 e^{\pi^2/12} n!\sqrt n\,\rho^n,\qquad
 \ell_n\sim c_0 (n!)^2\sqrt n\,\rho^n,\qquad
 c_0=\frac{12\sqrt3}{\pi^{5/2}},\quad \rho=\frac6{\pi^2}.
\tag{2}
\]
For any isomorphism-invariant exceptional set \(\mathcal E_n\) of orders, its number of labelled elements is at most \(n!\) times its unlabelled count. By (2), if that count is \(O(\varepsilon_n F_n)\), then its labelled fraction is \(O(\varepsilon_n)\). This transfers the exceptional bounds, not the main labelled/unlabelled ratio.

The graph-theoretic input is [Gallai's modular-decomposition theorem for transitive orientations, as stated at the end of §2 here](https://doi.org/10.1007/s00453-023-01188-y): a module is a vertex set with identical adjacencies from every outside vertex to all of it, and a strong module is overlapped by no other module (overlap means nonempty intersection and neither contains the other). The inclusion-maximal proper strong modules partition \(V(C)\). Between any two of these blocks with edges, every transitive orientation has all the cross-edges pointing the same way. The quotient is prime when both \(C\) and its complement are connected, since the two other quotient types are edgeless and complete. A prime comparability graph has precisely two transitive orientations, opposite to one another. Call a graph **good** if it and its complement are connected and all the maximal proper strong modules of its comparability complement \(C\) are independent sets in \(C\). This is a graph property. Then all orientations come precisely from the two quotient orientations, with no internal choices. For an interval graph, the two orientations are compatible interval orders, since one is the original order and the other its dual.

## 2. The two disconnected exceptions

If \(G\) is disconnected, the union of the representing intervals within any connected component is an interval and these unions are disjoint. Thus the original order has a nontrivial ordinal-sum cut, all of one part strictly before all of the other. The unlabelled count is at most \(\sum_{k=1}^{n-1}F_kF_{n-k}=O(F_n/n)\). Indeed by (2), after dividing by \(F_n\) the terms are bounded by \(C\sqrt{k(n-k)/n}/\binom nk\). For \(\min(k,n-k)=1,2\) the numerator is bounded and the total is \(O(1/n)\). Else the denominator is at least \(\binom n3\), the numerator at most \(\sqrt n\), and there are at most \(n\) terms.

If \(C\) is disconnected then at most one of its components contains an edge: two such edges would be an induced \(2+2\) in the order. Consequently \(C\) has an isolated vertex, which is an entirely incomparable element of \(P\). Removing such an element leaves an order on \(n-1\) elements and the removed element is recovered by taking the disjoint union with one isolated element. This accounts for at most \(F_{n-1}=O(F_n/n)\) unlabelled orders.

## 3. Collapse of proper modules

In a given order, call a subset autonomous if each outside element has one fixed relation to its entire set (below, above, or incomparable). By the orientation theorem in §1, each maximal proper strong module of \(C\) is autonomous in the given order. A graph fails the independence condition exactly when it has such a module containing a comparable pair. We upper bound the number of orders having *any* proper autonomous set of size at least three or a proper autonomous comparable pair.

For an autonomous set \(S\) of size \(k\), collapse it to one point \(v\). The quotient \(Q\) is the induced suborder on an arbitrary representative of \(S\) plus all the outside points, so it is itself an interval order. The marked quotient \((Q,v)\) and the induced order on \(S\) determine the original order up to isomorphism: replace the marked point by the induced order, and give every outside point the same relation to each member as it had to \(v\). We are counting choices of data that cover the exceptional orders, not assuming their witness module is unique. Hence sizes \(3\le k\le n-1\) contribute at most
\[
 \sum_{k=3}^{n-1}(n-k+1)F_{n-k+1}F_k=O(F_n/n).
\tag{3}
\]
For clarity, put \(s=k-1\), so \(2\le s\le n-2\). By (2) the normalized summand is at most
\[
 C\,\frac{(n-s)(s+1)\sqrt{(n-s)(s+1)/n}}{\binom ns}.
\]
If \(\min(s,n-s)\in\{2,3,4\}\) the numerator is \(O(n)\) and the sum is \(O(1/n)\); this includes sizes arbitrarily near \(n\) in those endpoint ranges. For the rest the numerator is \(O(n^{5/2})\), the denominator is at least \(\binom n5\), and summing at most \(n\) terms gives \(O(n^{-3/2})\).

For \(k=2\) and \(S\) a comparable pair, the marked quotient vertex \(v\) must have pairwise incomparable neighbours in the order sense: the set of points incomparable to \(v\) is an antichain. Otherwise a comparable pair in that set, and the two comparable points of \(S\), would give an induced \(2+2\) before collapse. In the interval graph of \(Q\), this says precisely that \(v\) is simplicial, i.e. its neighbours form a clique. In the canonical Fishburn representation the simplicial points are precisely the diagonal points. An interval \([i,i]\) has all its neighbours meeting at \(i\). If \(i<j\), then nonempty column \(i\) and row \(i+1\) supply two disjoint intervals ending at \(i\) and starting at \(i+1\), respectively, both meeting \([i,j]\). Thus the number of possibilities for the mark is at most the diagonal sum \(D(Q)\).

For a uniform unlabelled \(m\)-element interval order \(Q\), [Hwang–Jin, Theorem 22 and its diagonal generating-function estimate](https://arxiv.org/pdf/1911.06690#page=33), with ordinary Fishburn entries \(\Lambda=\{0,1,2,\dots\}\), show \(\mathbb E D(Q)=O(\log m)\). To see the bound directly from their probability generating function, take a fixed real \(v>1\) sufficiently close to one: \(\mathbb E[v^{D(Q)}]=O(m^{2(v-1)})\), and Jensen gives the claimed mean. Their diagonal limit in distribution also suffices for the leading equivalent alone: since \(0\le D(Q)\le m\), it implies \(\mathbb E D(Q)=o(m)\). The comparable two-point order is unique up to isomorphism, so the total number of unlabelled orders with an autonomous comparable pair is at most
\[
 F_{n-1}\,\mathbb E D(Q)=O(F_n\log n/n),\qquad |Q|=n-1 .
\tag{4}
\]
Together §§2–3 show there are only \(O(F_n\log n/n)\) unlabelled orders with a non-good graph, and by §1 the corresponding labelled fraction is \(O(\log n/n)\). In each model the number of non-good graph objects is at most the number of such order objects, since every interval graph has an interval-order representation.

## 4. Dividing by orientation multiplicity

On a fixed labelled vertex set, a good graph has two distinct orders (its connected comparability graph has edges). For unlabelled orders the two can coincide only when the order is self-dual. The count of self-dual orders is superpolynomially negligible relative to \(F_n\). Indeed the corresponding size-\(n\) matrices are symmetric across the antidiagonal and have dimension at most \(n\). There are at most \(n^2\) pairs of reflected cells, and the total multiplicity put on those pairs is at most \(n/2\): a pair of entries with value \(s\) uses mass \(2s\). Ignoring the nonzero row/column condition, the number of off-antidiagonal assignments is at most \(\binom{n^2+\lfloor n/2\rfloor}{\lfloor n/2\rfloor}=\exp(\tfrac12 n\log n+O(n))\). The fixed antidiagonal has at most \(n\) cells and admits at most \(\binom{2n}{n}\) assignments with mass at most \(n\). Taking the additional factor \(n\) for the choice of dimension and comparing with (2) proves negligibility. This argument bounds all self-dual orders, whether or not good.

Therefore on good graph classes the factor is exactly \(1/2\) in the labelled model, and the same factor in the unlabelled model up to the negligible self-dual classes. Adding the bounds for non-good graphs proves (1) and the stated error. No assumption of typical absence of vertex automorphisms was used; in fact the labelled count divided by \(n!\) is asymptotic to \(e^{-\pi^2/12}\) times the unlabelled count.