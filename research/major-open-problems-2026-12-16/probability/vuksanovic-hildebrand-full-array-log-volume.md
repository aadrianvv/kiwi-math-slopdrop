# Full pairwise comparison arrays: the sharp logarithmic volume rate

In [Vuksanović–Hildebrand, *On cyclic and nontransitive probabilities*, §6, “Prescribing all pairwise probabilities,” p. 20](https://arxiv.org/pdf/2012.05198#page=20), the authors ask for the probability that a uniformly chosen reciprocal array is the array of all pairwise comparisons of independent real random variables with no pair ties. Let \(K_n\subset[0,1]^N\) be the set of such arrays, with \(N=\binom n2\) free coordinates, and \(v_n=|K_n|\). Then
\[
 \boxed{\ \log v_n=-N\log n+O(N),\qquad
 v_n=\exp\!\big[-(\tfrac12+o(1))n^2\log n\big].\ }
\tag{1}
\]
Equivalently there are absolute \(c,C>0\) such that \((c/n)^N\le v_n\le(C/n)^N\) for every \(n\ge2\). We also give an exact factorial lower bound. The theorem determines the leading logarithmic rate, not the full realizability region, the finite-\(n\) volumes or the second-order coefficient. In contrast, specifying only the \(n\) entries around one cycle has realizability probability tending to one; see the [separate exact cycle-complement result](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/ca115a22b5562d74dbcf999dbfe93957e9437a81/research/major-open-problems-2026-12-16/probability/vuksanovic-hildebrand-cyclic-probabilities-exact-complement.md).

## 1. A compact pooled normalization

Use the coordinate \(p_{ij}=\Pr(X_i>X_j)\) for \(i<j\); this is the coordinatewise reflection of the source's convention and preserves volume. Given a realization, put \(H=\frac1n\sum_{i=1}^n F_i\) for the pooled cumulative distribution function. Map each independent \(X_i\) to
\[
 Y_i=H(X_i-)+V_i\bigl(H(X_i)-H(X_i-)\bigr),
\]
where \(V_1,\dots,V_n\) are fresh independent uniform variables, independent also of the \(X_i\). The equally weighted mixture of the \(Y_i\) laws is uniform on \([0,1]\) by the randomized probability-integral transform. In particular each \(Y_i\) law is absolutely continuous with density at most \(n\), so their independent draws do not tie. If \(x<x'\), then \(H(x)\le H(x'-)\); accordingly the transformation preserves the relative orders of distinct observations except for new ties, which have probability zero. The comparison array is unchanged.

The eligible normalized CDFs \(G_i\) on \([0,1]\) are nondecreasing, \(n\)-Lipschitz, with \(G_i(0)=0,\ G_i(1)=1,\ \sum_iG_i(t)=nt\). They form a compact family in the uniform metric and each family member defines independent variables with no ties. Changing one law in a comparison changes the probability by at most the Kolmogorov distance between its CDFs: condition on the other variable and use either \(G(y-)\) or \(1-G(y)\), according to which side is changed. The comparison map is thus continuous, and its image is exactly \(K_n\); \(K_n\) is compact and measurable.

## 2. Upper bound with a total-error cover

Split \([0,1]\) into \(k\) bins of length \(1/k\). Let \(a_{ib}\) be die \(i\)'s mass in bin \(b\), so \(\sum_i a_{ib}=n/k\). Replace each law by the law uniform on each bin conditional on that bin, without changing its bin masses. Couple the old and new draws within their selected bin, independently across dice. Comparisons can change only when the two selected bins coincide. Summing the absolute errors over all free coordinates gives at most
\[
 \sum_{b=1}^k\sum_{i<j}a_{ib}a_{jb}
 \le \frac12\sum_{b=1}^k\Big(\sum_i a_{ib}\Big)^2
 =\frac{n^2}{2k}.
\]
Round each of the piecewise linear CDFs down at the bin endpoints to multiples of \(1/k\), then interpolate linearly. The rounded CDF is nondecreasing with the same end values, has Kolmogorov error at most \(1/k\), and needs only its \(k\) nonnegative integer increments with sum \(k\). For \(n\) dice the number of code tuples is at most
\[
 \binom{2k-1}{k-1}^{n}\le4^{nk}.
\]
The rounding error adds at most \(2N/k\) in \(\ell^1\) by the comparison continuity estimate. The rounded laws need not have uniform pooled law; their arrays are just centers of a cover.

Set \(k=n\) and \(R=n/2+2N/n\). Then \(K_n\) is covered by at most \(4^{n^2}\) \(\ell^1\) balls of radius \(R\) in \(\mathbb R^N\). Their volume is \(2^N R^N/N!\le(2e R/N)^N\), obtained by integrating over the orthants. Since \(R=O(n)\), \(N\asymp n^2\), and \(4^{n^2}=\exp(O(N))\), this proves \(v_n\le(C/n)^N\).

## 3. Lower bound from a triangular product of simplices

Fix \(n\) disjoint ordered blocks on the real line. In block \(j\) put one anchor \(A_j\) and one visitor point \(b_{jk}\) below \(A_j\) for each \(k>j\); take all sites distinct. Die \(k\) puts mass \(w_{jk}\) at \(b_{jk}\) for \(j<k\), and the remaining mass
\[
 a_k=1-\sum_{j<k}w_{jk}
\]
at \(A_k\). Choose column \(k\) in the open simplex \(w_{jk}>0,\ \sum_{j<k}w_{jk}<1\); die 1 has just its anchor. All comparisons have zero tie probability. The map from the product of the simplices to the comparison coordinates has as many parameters as coordinates.

Order the inputs by column \(k\) and the outputs \(p_{jk}\), \(j<k\), by the same blocks. Since \(A_k\) exceeds every site of each earlier die,
\[
 p_{jk}=\sum_{i<k} w_{ik}\Pr(X_j>b_{ik})\quad(j<k).
\]
With previous dice fixed, this is a triangular linear map in column \(k\): the coefficient is zero when \(i>j\), and equals \(a_j>0\) when \(i=j\), since \(b_{jk}\) lies in block \(j\) below the unique site of die \(j\) in that block. Inductively the coordinate block determines column \(k\) once the earlier columns are known. Thus the full map is injective and its block triangular Jacobian has positive determinant \(\prod_{j=1}^n a_j^{n-j}\). Change of variables on the product of open simplices gives
\[
 v_n\ \ge\ \prod_{j=1}^{n}
  \int_{\sum w_{ij}<1,\ w_{ij}>0}
     \Big(1-\sum_{i<j}w_{ij}\Big)^{n-j}\prod_{i<j}dw_{ij}
 =\frac{\prod_{r=0}^{n-1}r!}{((n-1)!)^n}.
\tag{2}
\]
The simplex integral is the elementary Dirichlet integral \((n-j)!/(n-1)!\) (the zero-dimensional factor is one). By Stirling and summation,
\[
 \sum_{r=0}^{n-1}\log(r!)
   =\tfrac12 n^2\log n-\tfrac34n^2+O(n\log n),
 \qquad n\log((n-1)!)=n^2\log n-n^2+O(n\log n).
\]
Hence (2) gives \(\log v_n\ge-N\log n+N/2-O(n\log n)\). Together with the upper bound this proves (1).

## 4. Prior scope

[Suck (2002), *Independent random utility representations*](https://doi.org/10.1016/S0165-4896(02)00020-3) characterized the feasible set for three alternatives, gave general necessary conditions and developed a mixture construction; those antecedents are the exact same independence model. The available publisher abstract, introduction and section synopses, and targeted searches through the forward literature, did not yield the full-array volume asymptotic; the complete subscriber PDF was not available for a page-by-page screen. [De Loof–De Baets–De Meyer (2013)](https://doi.org/10.1007/s10288-012-0214-z) obtain a four-cycle necessary condition and an extendibility result for an admissible rational weighted four-cycle. These are not general-array volume bounds. Without independence, mixtures of order matrices give the larger linear ordering polytope; for example [Bruns (2022), §5.1.1](https://doi.org/10.1007/s40863-022-00317-9) computes volumes for that polytope through \(n=7\), not for \(K_n\). The source's own exact \(n=3\) volume and its cycle asymptotics are also distinct from (1).