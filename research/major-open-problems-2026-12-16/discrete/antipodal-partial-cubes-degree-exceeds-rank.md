# Minimum degree can exceed rank in antipodal partial cubes

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** The answer to Knauer and Marc's [Question 3 in *Corners and simpliciality in oriented matroids and partial cubes*](https://arxiv.org/html/2002.11403#S6.SS2) (2020 preprint; *European Journal of Combinatorics* 112, 2023, 103714) is negative: an antipodal partial cube can have minimum degree strictly greater than its rank.
1. There is an explicit example on \(224\) vertices of isometric dimension \(8\), minimum degree \(7\), and rank \(6\). Their [verified range through isometric dimension \(7\)](https://arxiv.org/html/2002.11403#S6.SS2) makes \(8\) the smallest possible dimension.
2. For every sufficiently large integer \(n\) there is an antipodal partial cube of isometric dimension \(n\), minimum degree \(n-1\), and rank \(n-1-\lfloor n/6\rfloor\). In particular the discrepancy can grow linearly even when the degree is only one below that of the entire ambient cube.

This refutes the proposed extension to **all antipodal partial cubes**, not the original Las Vergnas simplex conjecture for the tope graphs of oriented matroids. The complementary-cube strategy has a direct antecedent in [Rubinstein–Bartlett–Rubinstein, *Shifting: One-inclusion mistake bounds and sample compression* (JCSS 2009), Theorems 31 and 43 and Corollary 46](https://www.bipr.net/papers/RBR07-JCSS.pdf#page=27): for the unrestricted one-inclusion graph question, they used three separated 4-cubes in \(Q_{12}\) and amplified the resulting gap by products. Their complement family is not antipodal, and adjoining the antipodes of their deleted cubes destroys separation. The new conclusions here are the antipodal witnesses, the dimension-eight certificate, and the linear rank deficit with minimum degree \(n-1\). Searches by the exact Knauer–Marc question, minimum degree versus rank, and the antipodal and dimension-eight keywords did not locate an earlier solution of this scope.

## 1. Deleting separated faces

Use the standard binary cube \(Q_n=\{0,1\}^n\) with unit-coordinate edges. A coordinate \(k\)-cube is specified by its free-coordinate set \(I\subset[n]\), \(|I|=k\), and one fixed word on the complement. Delete a nonempty collection \(\mathcal C\) of such cubes, invariant under bitwise complementation, with the following two properties:
* distinct cubes in \(\mathcal C\) have Hamming distance at least three;
* every \(k\)-set \(I\) occurs as the free-coordinate set of some member of \(\mathcal C\).

Let \(G\) be the graph induced by the remaining vertices. Each remaining vertex \(v\) has at most one deleted neighbor. Indeed \(v\) has at most one neighbor in any single coordinate cube not containing \(v\): if it has a neighbor there, it disagrees with exactly one of that cube's fixed coordinates, which must be the coordinate flipped. Neighbors lying in two different deleted cubes would have distance at most two, which is excluded. Thus all degrees in \(G\) are at least \(n-1\). A neighbor of any removed cube obtained by flipping a fixed coordinate is retained by separation and has a deleted neighbor, so the minimum degree is exactly \(n-1\).

For two retained vertices \(v,w\) at distance at least two, there are at least two cube neighbors of \(v\) that decrease Hamming distance to \(w\); at least one is retained. Induction in the distance gives a path of Hamming length (distance one is an edge since the graph is induced). This proves isometry. Invariance under bitwise complement then gives antipodality, since the interval from \(v\) to \(\bar v\) contains every vertex; \(d(v,\bar v)=n\) also shows that the isometric dimension is \(n\).

Here **rank** is the largest dimension of a cube obtained by coordinate halfspace restrictions and coordinate-class contractions. For an isometric set, contraction is simply coordinate projection: any two retained preimages differing in the projected coordinates in one position have an isometric path using at most two bits, which projects to an edge. Hence arbitrary repeated contractions and restrictions only select and project subsets of the original sign vectors, and a \(Q_j\) minor requires the projection of the original vertex set onto the final \(j\) coordinates to be surjective. Conversely any surjective projection gives a cube minor just by contracting the discarded coordinates. For any projection keeping \(n-k\) coordinates, a deleted cube with the complementary \(k\) free directions removes one entire fiber, so no such projection is surjective. For any projection keeping \(n-k-1\) coordinates, every fiber is a connected \((k+1)\)-cube, too large to lie in one deleted component and necessarily meeting the retained set. The components of the removed set are indeed exactly the listed \(k\)-cubes, since they are separated. Thus the rank is exactly \(n-k-1\).

The deleted configuration with retained degree at least \(n-1\) is precisely a closed set for the usual two-neighbor bootstrap rule; the separated-subcubes characterization is recorded by [Balogh–Bollobás, Lemma 7(i)](https://link.springer.com/content/pdf/10.1007/s00440-005-0451-6.pdf#page=6).

## 2. An exact eight-coordinate witness

Index coordinates by \(x\in\mathbb F_2^3\), represented by integers \(0,\ldots,7\) in standard binary notation, with dot product over \(\mathbb F_2\). For each \(a\in\mathbb F_2^3\), let \(w_a(x)=a\cdot x\) be the length-eight Walsh word. Use the permutation
\[
 (\,\pi(0),\pi(1),\ldots,\pi(7)\,)=(0,1,3,6,7,4,5,2).
\]
Delete the edge with endpoint \(w_a\) free in coordinate \(\pi(a)\), together with its bitwise-antipodal edge. All eight free directions occur.

For distinct \(a,b\), the two bits \(\pi(a),\pi(b)\) lie on opposite sides of the binary partition \(x\mapsto(a+b)\cdot x\). The certificate is the exact finite identity
\[
 (a+b)\cdot(\pi(a)+\pi(b))=1\quad\text{for all }a\ne b.
\]
It can be checked by substituting the displayed table (or by the following replay):
~~~python
p = [0, 1, 3, 6, 7, 4, 5, 2]
assert sorted(p) == list(range(8))
assert all(((a ^ b) & (p[a] ^ p[b])).bit_count() % 2 == 1
           for a in range(8) for b in range(a))
~~~
Thus the Walsh centers \(w_a,w_b\) differ in four positions and exactly one of the two varying edge coordinates is in those positions. Complementing one word exchanges the mismatch positions and preserves this conclusion. Fixing or freeing these edge coordinates can decrease the distance by at most one, so every two distinct indexed edges, including all complement choices, are at distance at least three. For a single index the two antipodal edges are at distance seven. There are therefore \(16\) pairwise-separated deleted edges, removing \(32\) points from \(Q_8\). Section 1 with \(k=1\) proves the claimed \(224\)-vertex example. It is in fact 7-regular: each of the 32 removed vertices has seven retained neighbors, giving 224 incidences, and no retained vertex has two removed neighbors.

## 3. Antipodal packings in all sufficiently large dimensions

For each unordered stage of the construction, prescribe one of the \(\binom nk\) possible \(k\)-sets \(I\) of free coordinates. Suppose some earlier free-direction sets already have a chosen cube and its antipode, and the existing collection is therefore complement-invariant. For the next cube, choose the fixed bits outside \(I\) uniformly. Consider any one earlier cube with free-coordinate set \(J\). The distance between the new and the earlier cube is exactly the number of disagreements in the coordinates fixed by both cubes, namely in \([n]\setminus(I\cup J)\). To see equality, in every coordinate where at least one cube is free, choose the two endpoint bits to agree. There are \(L\ge n-2k\) common fixed coordinates. The distribution of their disagreement count is binomial \(\operatorname{Bin}(L,1/2)\); the probability of distance at most two is at most
\[
 (1+n+\tbinom n2)\,2^{-(n-2k)} .
\]
There are fewer than \(2\binom nk\) earlier cubes. If
\[
2\binom nk (1+n+\tbinom n2)<2^{\,n-2k},
\]
the union bound leaves a choice at distance at least three from every earlier cube. Its antipode also has that separation by invariance, and is at distance \(n-k\ge3\) from the new cube itself. Add both and repeat for every free-direction set.

With \(k=\lfloor n/6\rfloor\), the last sufficient condition holds for large \(n\): using binary entropy, \(\log_2 \binom nk\le nH_2(k/n)\le nH_2(1/6)\), and \(H_2(1/6)<2/3\) is equivalent to \(6^6<16\cdot5^5\). Thus the exponential saving dominates the polynomial prefactor. More generally any fixed fraction \(\alpha\in(0,1/2)\) with \(H_2(\alpha)+2\alpha<1\) works. Applying the rank and degree calculation of Section 1 proves the theorem.
