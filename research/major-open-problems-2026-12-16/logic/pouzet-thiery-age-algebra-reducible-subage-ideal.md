# A subage whose complement ideal is reducible

## 1. Statement and priority

Pouzet and Thiéry ask in [Problem 2.12, p. 80](https://cdm.ucalgary.ca/article/download/69514/55829/229028#page=11) whether an arbitrary subage \(\mathcal A'\) of an age \(\mathcal A\) has irreducible complementary ideal \(J=K.(\mathcal A\setminus\mathcal A')\). Their proof of Theorem 2.11(ii) explicitly uses irreducible to mean meet-irreducible in the entire lattice of algebra ideals, not just among ideals spanned by sets of types. This is [Problem 1.11 on p. 8 of the 2018 arXiv revision](https://arxiv.org/pdf/0801.4404v2#page=8); the 2008 first arXiv version does not contain this problem. Pouzet's [2007 preprint, Proposition 0.16](https://arxiv.org/pdf/0704.1548#page=9) and the [2008 journal Proposition 1.16](https://www.numdam.org/item/10.1051/ita:2007054.pdf#page=10) give the one direction and the primality characterization, but do not pose this converse there. The final publication is Contributions to Discrete Mathematics 17 (2022), 70–108.

**The answer is no, over every characteristic-zero field, even when both ages are WQO graph ages of linear profile, and the subage is proper and infinite.** The subage is exactly the authors' own infinite-star-plus-isolates graph in [Example 3.2, pp. 84–85](https://cdm.ucalgary.ca/article/download/69514/55829/229028#page=15). That example already supplies the graph, its square-zero decomposition and its failure of finite generation, but neither an intersection decomposition of the zero ideal nor a reference back to Problem 2.12. The additional point is that its square-zero part has independent cyclic summands over the singleton algebra. A targeted search for the problem under both numbers and for this ideal calculation found no separate exact answer. Nothing here changes the authors' prior equivalence of primality with inexhaustibility.

## 2. The quotient computation and its two disjoint ideals

Let \(G=K_{1,\aleph_0}\sqcup I_{\aleph_0}\), with infinite leaf set \(L\), infinite isolated set \(D\), and single center \(c\). Put \(R=K.\operatorname{Age}(G)\). Multiplication of homogeneous functions on finite vertex subsets is disjoint subset convolution: evaluate \(fg\) on a set by summing \(f(U)g(V)\) over ordered decompositions into \(U\sqcup V\). In the larger algebra of functions depending only on the counts \(a,b,d\) from \(L,D,\{c\}\), send the indicator of the count vector to
\[
  \frac{x^a y^b z^d}{a!\,b!\,d!}\quad\text{in}\quad
  K[x,y,z]/(z^2),\qquad d\in\{0,1\}.
\]
This is an injective graded algebra map. When at most one center is used, choosing the subsets in each part gives exactly the binomial factors of these divided powers; if both factors require the center, the product vanishes. Each isomorphism-type indicator is the sum of count indicators of its type.

A type with an edge has exactly one count vector \((a,b,1)\) with \(a\ge1\): it is the join of the center with \(a\) leaves, plus \(b\) isolates. Consequently these types span
\[
  M=zxK[x,y],\qquad M^2=0.
\]
Write \(e=x+y+z\) for the singleton indicator. In degree \(n\), \(e^n/n!\) is the sum of *all* type indicators of degree \(n\). There is precisely one remaining (edgeless) type in each degree. Thus \(R=K[e]\oplus M\) as vector spaces, the intersection being zero by reduction modulo \(z\), since \(e\mapsto x+y\) is transcendental over \(K\). Multiplication by \(e\) on \(M\) is multiplication by \(x+y\).

Therefore \(I_1=zxK[x+y]\) and \(I_2=zx^2K[x+y]\) are nonzero \(R\)-ideals: \(M\) annihilates them and \(e\) preserves them. They have zero intersection, since \(x,t=x+y\) are independent polynomial coordinates and \(f(t)x=g(t)x^2\) in \(K[x,t]\) implies \(f=g=0\). In particular zero is reducible in \(R\), even as an intersection of graded ideals. In fact \(M=\bigoplus_{a\ge1}zx^aK[x+y]\) is a direct sum of infinitely many mutually independent ideals.

Now choose \(\mathcal A'=\operatorname{Age}(G)\), and let \(\mathcal A=\operatorname{Age}(G\sqcup K_3)\). Both graph ages are infinite and \(\mathcal A'\) is proper since it omits the triangle. By Theorem 2.11(i), or by restriction of the subset convolution to allowed isomorphism types, the quotient \(K.\mathcal A/J\) is \(R\). Under its quotient map \(\pi\), the ideals \(\pi^{-1}I_1,\pi^{-1}I_2\) both strictly contain \(J\), and their intersection is \(J\). This is the literal failure of irreducibility. More generally the same argument works in any ambient age containing \(\mathcal A'\) as a proper subage.

The two indicated ages are WQO: induced types arise from two unbounded counts for the leaf/isolated parts and two bounded counts for the center and triangle (omit the last count for \(G\)); coordinatewise comparison of counts always supplies an induced embedding, so Dickson's lemma applies. Their profiles are at most linear by the same count upper bound, and at least linear by the distinct types \(K_{1,a}\sqcup I_{n-a-1}\) for \(1\le a\le n-1\). Complementing all finite graphs preserves the product, so the two ages can alternatively be taken from connected countably infinite graphs.

## 3. A contrast within the same model

This is not just a nilpotent or zero-divisor certificate. For the infinite star **without** extra isolates, the identical computation gives \(R_0=K[e]\oplus zxK[x]\), with the square-zero part a free module of rank one over \(K[e]\). Any nonzero ideal intersects that part nontrivially: if a nonzero element has nonzero polynomial part, multiply it by \(zx\); otherwise it is already in the square-zero part. Any two nonzero submodules of a rank-one free module over the domain \(K[e]\) intersect, by multiplying any two nonzero coefficients. Hence zero in \(R_0\) is irreducible but not prime. In the counterexample, the independently variable isolated count raises the square-zero module's rank and genuinely changes irreducibility.
