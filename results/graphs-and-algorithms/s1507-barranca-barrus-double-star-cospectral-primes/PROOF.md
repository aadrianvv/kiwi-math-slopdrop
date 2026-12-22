# The complete adjacency cospectral class of a double star with comparable prime leaf counts

Let \(D(a,b)\) be the double star obtained by adjoining its two centers, whose respective numbers of pendant leaves are \(a,b\). Define \(r_2(t)=|\{(u,v)\in\mathbb Z^2:u^2+v^2=t\}|\), counting ordered and signed representations.

**Theorem.** If \(a,b\) are primes with \(5\le a\le b<2a\), put \(\Delta=(a-b)^2+2(a+b)+1\). The number of *nonisomorphic* adjacency-cospectral mates of \(D(a,b)\), excluding \(D(a,b)\) itself, is exactly
\[
 \frac{r_2(\Delta)}8+\mathbf 1_{\{b=2a-1\}}.
\]
In particular \(D(a,b)\) is determined by its adjacency spectrum if and only if \(\Delta\) is not a sum of two squares and \(b\ne2a-1\). Among pairs of primes \(a,b\) in a common dyadic interval \((X,2X]\), the proportion determined by their spectrum tends to one. The same density-one statement holds among the diagonal pairs \(a=b\) indexed by primes.

**Scope and prior.** [Barranca–Barrus (2025), arXiv:2506.06934, §1](https://arxiv.org/pdf/2506.06934#page=2) ask which double stars are determined by adjacency spectrum and classify actual mates for the special case \(D(1,n)\). Their Theorem 2.3(vi), credited to Barranca's [2024 thesis](https://doi.org/10.23860/diss-1678), already gives nonuniqueness at \(b=2a-1\); this known family is the second summand. The theorem here counts the entire cospectral class in the comparable-prime range; the density conclusion is not a statement about the proportion among *all* double stars. The rank-four bipartite shapes and spectral formulas are classical; see [Oboudi (2016)](https://doi.org/10.26493/1855-3974.749.264). The finite arithmetic allocation below uses the same normal form as the separate bipartition-extremum result, without relying on that result's extremal argument.

## 1. All mates

For a bipartite graph, the nonzero adjacency spectrum consists of both signs of the nonzero singular values of its biadjacency matrix. The two nonzero squared singular values for \(D(a,b)\) have sum \(S=a+b+1\) and product \(ab\) (the elementary doubled-center Gram calculation gives this directly). Their discriminant is \(\Delta=S^2-4ab\). It is not a square: positive integers with product \(ab\) are, up to order, \(a,b\) or \(1,ab\), neither of which has sum \(S\) in this range.

A cospectral graph is bipartite, since its symmetric spectrum makes all odd closed-walk counts zero. Its rank is four. There cannot be two nontrivial components: they would each have biadjacency rank one, hence be complete bipartite, making both nonzero squared singular values integers. Thus it is a connected rank-four bipartite component and possibly isolated vertices. After possibly swapping its sides, such a component has two row types of multiplicities \(p,q\ge1\) and three binary column types of multiplicities \(A,B,C\ge0\) for joining the first, second, or both row types. Here \(C\ge1,A+B\ge1\). For completeness, two independent binary rows give at most three nonzero basis patterns among columns. If all \(10,01,11\) occur, any binary linear combination has coefficients \(0,1\) and their sum at most one, so there are only two nonzero row types. Otherwise the full matrix has at most two column types, and we transpose.

Set \(u=A+C,\ v=B+C,\ P=pu,\ Q=qv\). The \(2\times2\) Gram matrix has diagonals \(P,Q\) and off-diagonal \(\sqrt{pq}\,C\), so the exact constraints are
\[
 P+Q=S,\qquad PQ-ab=pq C^2>0 .
 \tag{1}
\]
In particular \(pq\mid ab\). In this entire range, \(S^2<16ab/3\): writing \(x=1+1/a\le6/5\) and \(r=b/a\in[1,2)\), the convex expression \(S^2/(ab)=r+2x+x^2/r\) is at most the larger of its two endpoint upper bounds \(121/25,128/25\), both smaller than \(16/3\). Thus \(pq\le\Delta/4<ab\) and \(pq\) can only be \(1,a,b\).

First suppose \(b\le2a-3\). At \(P=2a\), the expression \(P(S-P)-ab\) is \(a(b+2-2a)<0\), and it decreases beyond \(2a>S/2\); hence both \(P,Q<2a\). If \(pq=a\), interchange types so \(p=a,q=1\). Divisibility forces \(P=a\) and \(Q=b+1\); then (1) gives \(C=1\). The column-exclusive counts are \(0,b\), making the component exactly the original \(D(a,b)\), with no isolates. The case \(pq=b\) is the same computation: \(P=b,Q=a+1,C=1\). 

The only remaining possibility for odd primes with \(b<2a\) is \(b=2a-1\). Here \(S=3a\), and at \(P=2a+1\) the expression \(P(S-P)-ab\) is \(-1\), so \(P,Q\le2a\). The case \(pq=b\) is unchanged, and \(pq=a\) additionally allows \(p=a,q=1,P=2a,Q=a\). Its \(C\) equals one and its column-exclusive counts are \(1,a-1\), giving a balanced component with equal parts \(a+1\), plus \(a-1\) isolates. This is one new mate relative to the original, exactly the type of nonuniqueness already known at these parameters.

Finally consider \(pq=1\). Equation (1) reads
\[
 (P-Q)^2+(2C)^2=\Delta .
\]
Conversely, in every representation of \(\Delta\) as two squares, exactly one coordinate is odd and the other even, by oddness of \(\Delta\), and neither is zero because \(\Delta\) is not a square. Take their positive values \(d,2C\) with \(d\) odd. Then \(P,Q=(S\pm d)/2\) are integers, since \(S\) is odd, and \(\min(P,Q)>C\): the earlier \(S^2<16ab/3\) is equivalent to \(S^2>4\Delta\), which gives \(S>d+2C\). The row type counts \(1,1\) and column counts \(P-C,Q-C,C\) are therefore valid. The connected component has \(2+S-C\) vertices and requires exactly \(C-1\) isolated vertices to reach the order \(S+1\) of \(D(a,b)\). It has smaller bipartition class two, so is neither the original nor the extra balanced component in the exceptional case. Different positive representations give different \(C\)'s and hence different numbers of isolates. Each such representation accounts for eight signed and ordered pairs counted in \(r_2\). This proves the exact count.

## 2. Density within prime-parameter pairs

Fix any finite set \(\mathcal Q\) of primes \(q\equiv3\pmod4\), and let \(M=\prod_{q\in\mathcal Q}q^2\). If \(\Delta\) is a sum of two squares then no \(q\in\mathcal Q\) divides it exactly once. On pairs of nonzero residues mod \(q\), put \(d=a-b,\ s=a+b\). The zero equation is \(d^2+2s+1=0\), equivalently
\[
 (a,b)=\left(-\frac{(d-1)^2}{4},-\frac{(d+1)^2}{4}\right).
\]
There are exactly \(q-2\) solutions, indexed by \(d\ne\pm1\). Each has \(q^2\) lifts mod \(q^2\), exactly \(q\) of which still solve the zero equation there, because the derivative in \(s\) is the unit \(2\). Thus the excluded fraction among pairs of reduced residues mod \(q^2\) is \((q-2)/(q(q-1))\).

By the Chinese remainder theorem and the prime number theorem in arithmetic progressions for fixed \(M\), the upper limiting fraction of prime pairs from \((X,2X]\) passing these necessary tests is at most
\[
 \prod_{q\in\mathcal Q}\left(1-\frac{q-2}{q(q-1)}\right).
\]
This tends to zero as the finite set exhausts the primes \(3\bmod4\), whose reciprocal sum diverges. The special pairs \(b=2a-1\), after sorting \(a,b\), are at most linear in the number of primes and have density zero among all pairs. This proves the claimed generic uniqueness on each dyadic prime square. On the diagonal \(\Delta=4a+1\), the corresponding excluded fraction among reduced classes modulo \(q^2\) is \(1/q\): of the \(q\) lifts of the unique nonzero root modulo \(q\), \(q-1\) give valuation one. The same fixed-modulus argument gives density one there.