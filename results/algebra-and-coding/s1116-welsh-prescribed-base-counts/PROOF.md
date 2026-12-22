# Every prescribed base count on the quadratic rank–size scale

Dominic Welsh’s 1969 question asked whether every numerically possible base count \(1\le b\le\binom nr\) occurs in a rank-\(r\) matroid on \(n\) elements. Anna de Mier found the exception \((6,3,11)\), and [Mayhew and Royle, *Matroids with nine elements*, §8.2, Conjecture 1 (2007 preprint, 2008 journal)](https://arxiv.org/pdf/math/0702316#page=17) conjectured that this is the only exception.

**Theorem.** With \(\rho=\min\{r,n-r\}\), if \(n\ge12\rho^2\), then every integer \(1\le b\le\binom nr\) is the number of bases of some rank-\(r\) matroid on \(n\) elements. In particular the smaller rank may grow up to \(\lfloor\sqrt{n/12}\rfloor\), with no restriction on the requested base count. The unrestricted and the representable versions of the question are not asserted.

The main construction gives a stronger type restriction near the upper end: for \(r\ge4\) and \(m\ge4r^2\), every \(b\) in \([\binom{m-1}{r},\binom mr]\) is attained by a paving matroid of rank \(r\) on \(m\) elements with at most one hyperplane of size greater than \(r\).

## 1. One long hyperplane plus a constant-weight code

Let \(\mathcal H\) be a family of subsets of an \(m\)-element set, each of size at least \(r\), with pairwise intersections of size at most \(r-2\). Suppose some \(r\)-set lies in no member of \(\mathcal H\). The \(r\)-sets lying in no member of \(\mathcal H\) form the bases of a matroid. Indeed, for bases \(B_1,B_2\) and \(x\in B_1\setminus B_2\), at most one \(H\) contains \(A=B_1\setminus\{x\}\). If none does, any \(y\in B_2\setminus B_1\) works for basis exchange. Otherwise choose \(y\in B_2\setminus H\), which exists since \(B_2\) is a basis and is not in \(H\); then \(y\notin B_1\), and \(A\cup\{y\}\) cannot be contained in any member of \(\mathcal H\). If all the specified sets are proper subsets of the ground set, every \((r-1)\)-set extends to a basis by this same at-most-one calculation. The matroid is paving, and each specified set \(H\) is a hyperplane, since it has rank \(r-1\) and any point outside \(H\) extends a fixed \((r-1)\)-subset of \(H\) to a basis. Any hyperplane of size \(\ge r\) must be a specified set: choose an \(r\)-subset in it, which is a nonbasis contained in one specified hyperplane, so the two hyperplanes have at least \(r-1\) independent points in common and are the same.

Set \(N=\binom mr\). For the top interval it suffices to realize as nonbasis count any integer \(\delta\in[0,\binom{m-1}{r-1}]=[0,(r/m)N]\). Use the uniform matroid for \(\delta=0\). Otherwise choose the unique \(h\ge r\) with
\[
\binom hr\le\delta<\binom{h+1}{r}.
\]
We have \(h<m\). Declare a fixed \(h\)-element set \(H\) to be one of the hyperplanes. There remain \(\delta-\binom hr<D\) nonbases to designate, where \(D=\binom h{r-1}\). Eligible \(r\)-sets meet \(H\) in at most \(r-2\), and their number is
\[
E=N-\binom hr-(m-h)D.
\]
Label the ground elements by the different residues modulo \(m\); color each eligible set by its sum modulo \(m\). Two distinct sets in the same color cannot share \(r-1\) points, since their exchanged labels are distinct residues. This is the [Graham–Sloane constant-weight code coloring, Theorem 1 (1980)](https://fanchunggraham.ucsd.edu/ron/papers/80_05_constant_weight.pdf#page=1), here restricted to sets compatible with the long hyperplane. If \(E\ge mD\), one color has at least \(D\) eligible sets. Choose exactly \(\delta-\binom hr\) of them to be the other specified hyperplanes. Each of these is its own unique nonbasis outside \(H\); all pairwise intersection bounds required above hold, including between \(H\) and every new specified hyperplane. There are \(N-\delta>0\) bases.

For \(m\ge4r^2\) and \(r\ge4\), the needed inequality \(E\ge mD\) follows as follows:
* If \(h\ge m/2\), then \(h-r+1\ge7m/16\), using \(r/m\le1/16\). Hence \(D=\binom hr\,r/(h-r+1)\le(16r^2/7m^2)N\) and
  \[
  \frac{(2m-h)D}{N}\le \frac{24r^2}{7m}\le\frac67.
  \]
* If \(h\le m/2\), put \(s=h/m\). Comparing the factors of the two binomial coefficients gives \(D/N\le (r/m)(h/(m-1))^{r-1}\). Since \((2-s)s^{r-1}\) is increasing for \(s\in[0,1/2]\),
  \[
  \frac{(2m-h)D}{N}
  \le \frac{3r}{2^r}(1-1/m)^{-(r-1)}
  \le \frac{3}{4}\frac{16}{15}=\frac45.
  \]
  We used \(3r/2^r\le3/4\) for \(r\ge4\), and \((1-1/m)^{r-1}\ge1-(r-1)/m\ge15/16\).

In both cases adding \(\binom hr/N\le r/m\le1/16\) still gives a sum below one. This is exactly the sufficient inequality \((2m-h)D+\binom hr\le N\), proving the top interval.

## 2. Covering all counts by loops and coloops

By duality it suffices to prove the theorem for rank \(r=\rho\). Rank zero is trivial. For \(1\le r\le3\), the [Fan–Wong corank-at-most-three theorem](https://arxiv.org/html/1402.6048), applying matroid duality, gives the claim (the de Mier exception is outside our range).

Proceed by induction on \(r\ge4\) and assume \(n\ge12r^2\). Put \(t=4r^2\). For every \(m\in[t,n]\) the top interval on \(m\) elements is realized by §1, and adding \(n-m\) loops preserves its base count and rank. These intervals concatenate to cover all integers in \([\binom{t-1}{r},\binom nr]\).

By the induction hypothesis at \((n-1,r-1)\), since \(n-1\ge12(r-1)^2\), every \(b\le\binom{n-1}{r-1}\) is realized at rank \(r-1\). Add a coloop: every basis now contains it, so the count is unchanged and the new size and rank are \(n,r\). The intervals overlap, because \(n-1-j\ge3(t-1-j)\) for \(0\le j\le r-2\) and therefore
\[
\binom{n-1}{r-1}\ge3^{r-1}\binom{t-1}{r-1}
\ge (4r-1)\binom{t-1}{r-1}=\binom{t-1}{r}.
\]
The middle inequality holds at \(r=4\) and persists by induction. This proves the full stated range.

## 3. What the construction adds

[Fan–Wong, *Building matrices with prescribed size and number of invertible submatrices*, Theorems 1.8 and 3.4](https://arxiv.org/html/1402.6048), prove that for each fixed smaller rank all base counts are eventually realized even by representable matroids, and settle smaller rank at most three except for de Mier’s triple. Their threshold in Proposition 3.3 is at fixed smaller rank; their proof uses disjoint groups on hyperplanes and a greedy binomial decomposition with a threshold far larger than the quadratic scale. We do not claim the qualitative fixed-rank eventual result as new. The new ingredient here is to place a whole Graham–Sloane color of compatible size-\(r\) hyperplanes *around* one large hyperplane. It provides enough size-one corrections to make the top layer consecutive at a uniform quadratic scale, and the loop–coloop argument then reaches every count. We make no field representability claim for the constructed paving matroids. Focused literature and direct Kiwi/Cinna repository searches did not locate a prior all-count theorem on this quadratic scale.

For the top layer an explicit list of all bases is unnecessary. A standard inclusion/exclusion dynamic program on the ground labels tracks size, size of the intersection with \(H\), and residue; it chooses a largest residue class and can rank qualifying sets in lexicographic order. Taking the first \(\delta-\binom hr\) qualifying sets in the chosen residue thus specifies the extra hyperplanes by a polynomial-time basis-membership rule. This is only a succinct representation, not a polynomial-size explicit list of bases.