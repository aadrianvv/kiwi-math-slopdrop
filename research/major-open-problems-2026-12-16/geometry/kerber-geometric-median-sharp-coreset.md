# The exact geometric-median affine-span coreset constant

17 December 2026. Main claim: Michael Kerber's [CCCG 2015 open problem, “Core set for median,” p. 3 of the PDF](https://research.cs.queensu.ca/cccg2015/open15.pdf#page=3) has an affirmative answer with the sharp dimension-free integer bound \(\lceil 1/(2\varepsilon+\varepsilon^2)\rceil\). The same bound holds for the \(\ell_\rho\) aggregate of Euclidean distances for every \(1\le\rho\le2\) and arbitrary positive point weights. The matching regular-simplex lower bound is already in [Kerber–Raghvendra, arXiv:1407.2063, Theorem 6](https://arxiv.org/pdf/1407.2063#page=7); only the sharp upper bound for the range \(\rho<2\) is claimed new.

## 1. Upper bound, including geometric medians at a data point

For an indexed finite nonempty family \(p_1,\ldots,p_N\) in a real Euclidean space, positive weights \(a_i\), and \(1\le\rho\le2\), set
\[
 F(y)=\sum_i a_i\|p_i-y\|^\rho .
\]
For every integer \(k\ge1\) there is a convex combination \(y\) of at most \(k\) data points with
\[
 F(y)\le (1+1/k)^{\rho/2}\min_x F(x). \tag{1}
\]
The convex combination can be taken to be an arithmetic mean of \(k\) not-necessarily-distinct data points.

A minimizer \(m\) exists by continuity and coercivity. If one minimizer is a data point, use it \(k\) times. This includes \(F(m)=0\), and handles every nonsmooth case at \(\rho=1\). Otherwise translate \(m=0\), write \(r_i=\|p_i\|>0\), \(U=F(0)=\sum a_i r_i^\rho\), and \(Z=\sum_i a_i r_i^{\rho-2}\). Differentiability and stationarity give \(\sum_i a_i r_i^{\rho-2}p_i=0\). For any \(y\), the concavity of \(t^{\rho/2}\) for \(t\ge0\), applied with weights \(a_i r_i^\rho/U\), therefore yields
\[
\begin{aligned}
 F(y)/U
 &=\sum_i(a_i r_i^\rho/U)
   \left(1-2\langle p_i,y\rangle/r_i^2+\|y\|^2/r_i^2\right)^{\rho/2}\\
 &\le (1+Z\|y\|^2/U)^{\rho/2}.
\end{aligned}
\]
The randomly chosen point \(X=p_i\) with probability \(a_i r_i^{\rho-2}/Z\) has mean zero and \(\mathbb E\|X\|^2=U/Z\). The arithmetic mean \(Y\) of \(k\) independent copies satisfies \(\mathbb E\|Y\|^2=U/(kZ)\), since mixed inner products have expectation zero. At least one mean has squared norm no bigger than this finite average. The displayed inequality gives (1). This is an existence proof: the sampling weights use a true minimizer and no input-independent optimization runtime is claimed.

## 2. Sharpness even for affine spans (prior)

For completeness take the unweighted points \(e_1,\ldots,e_N\in\mathbb R^N\), with \(N>k\), and let \(u=(1/N)\sum e_i\). For \(F\) convex and invariant under all coordinate permutations, averaging any competitor over them after projecting to \(\sum x_i=1\) proves \(u\) is optimal. The projection weakly decreases all distances because the \(e_i\) lie in that hyperplane. Given a subset \(S\) of size \(\ell\le k\), average any point of its affine hull over the permutations of the coordinates in \(S\). This holds even for negative affine coefficients: coordinates outside \(S\) vanish, those in \(S\) sum to one, and the result is \(u_S=(1/\ell)\sum_{i\in S}e_i\). Convexity and symmetry show \(u_S\) minimizes \(F\) on that whole affine hull.

Here \(F(u)=N(1-1/N)^{\rho/2}\), and
\[
 F(u_S)=\ell(1-1/\ell)^{\rho/2}+(N-\ell)(1+1/\ell)^{\rho/2}.
\]
For every fixed \(\ell\) the ratio tends to \((1+1/\ell)^{\rho/2}\) as \(N\to\infty\). Taking the minimum over the finite list \(1\le\ell\le k\) yields the limit \((1+1/k)^{\rho/2}\). Thus no smaller constant can be guaranteed for affine spans, and a fortiori not for convex combinations. This is the simplex construction underlying Kerber–Raghvendra Theorem 6; the averaging argument explicitly covers every \(\rho\) under discussion.

For the \(\ell_\rho\) aggregate \(F(y)^{1/\rho}\), (1) and sharpness give exactly the factor \(\sqrt{1+1/k}\). Therefore the least universal positive integer \(k\) for a \((1+\varepsilon)\) approximation is \(\lceil((1+\varepsilon)^2-1)^{-1}\rceil\) for every \(\varepsilon>0\). For \(\rho=1,a_i=1\) this is Kerber's exact affine-span question; the stronger convex-hull version follows from the upper proof.

## 3. Prior and meaning of coreset

The primary CCCG question explicitly asks for a subset whose **affine hull contains** an approximate geometric median; the then cited upper bound is \(O(\varepsilon^{-1}\log(1/\varepsilon))\). [Kerber–Raghvendra, Theorem 7](https://arxiv.org/pdf/1407.2063#page=7) gives that bound for their \(\ell_\rho\) cost, their immediately preceding Theorem 6 proves the sharp simplex lower bound, and Theorem 8 gives \(O(1/\varepsilon)\) for \(\rho=2\). At \(\rho=2\) the usual mean sampling variance argument is classical (compare [Inaba–Katoh–Imai, 1994, randomized variance based clustering](https://www.cs.princeton.edu/courses/archive/spring04/cos598B/bib/InabaKI.pdf#page=5)); here it is only an endpoint. For \(\rho=1\) the inverse-distance weights themselves are the classical Weiszfeld stationarity identity. The proof uses them specifically to transfer the sampling variance into a sharp aggregate-cost bound by concavity. Searches for an exact matching median affine-span result, including named Kerber and Weiszfeld/importance sampling variants, did not locate one. This is not a coreset that approximates the value of every query, nor one whose own unweighted median is guaranteed to work.
