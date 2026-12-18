# Projection mixability fails in every size: spectral characterization of 1-stable joint mixes

[Ruodu Wang, *Current open questions in complete mixability*, Probability Surveys **12** (2015), 1–20](https://doi.org/10.1214/14-PS250), [Open Problem 6, printed p. 15](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=15), asks whether a law on \(\mathbb R^d\), all of whose projections to proper (“essential” in the text) subspaces are \(n\)-completely mixable, must itself be \(n\)-completely mixable, and under what extra conditions. Definitions 1–3 impose no finite-moment hypothesis and do not require the projected centers to be prescribed. We answer the implication in the negative for **every \(n\ge2\)**, in dimension \(d=n\), even with every proper subspace covered. The examples have infinite first moments; no compactly supported, integrable or common-prescribed-center counterexample is claimed.

The main theorem is an exact angular-measure characterization of all joint centers for arbitrary multivariate \(1\)-stable marginals. It also yields the sharp worst-case threshold \(d+1\) for strictly \(1\)-stable laws on \(\mathbb R^d\). The \(d=2,n=2\) simplex distribution itself is classical: [Nolan, *Basic Properties of Multivariate Stable Distributions*, §1.2 and Problem 1.1(b)](https://edspace.american.edu/jpnolan/wp-content/uploads/sites/1720/2024/06/Book2Chapter1.pdf#page=34) explicitly exhibits a noncentrally symmetric law with symmetric line projections. [Puccetti–Rigo–Bin Wang–Ruodu Wang, Theorem 4.2](https://arxiv.org/pdf/1704.02660#page=10) already determines the standard scalar Cauchy center interval; we recover it, with attribution, as a one-dimensional specialization rather than a new solution of their theorem. Targeted searches by Wang’s exact problem number and by stable joint-mixability/constant-sum terminology did not locate the all-size all-proper-projection result or the angular joint-center characterization.

## 1. Exact constant-sum criterion

Write a \(1\)-stable law on \(\mathbb R^d\) with spectral measure \(\Lambda\) on the Euclidean unit sphere and location vector \(\delta\) in the convention
\[
 \log \widehat\mu(u)
 = i\langle u,\delta\rangle
 -\int \left(|\langle u,s\rangle|
      +\tfrac{2i}{\pi}\langle u,s\rangle\log|\langle u,s\rangle|\right)\,\Lambda(ds).
\tag{1}
\]
Set \(0\log0=0\); allow \(\Lambda=0\) for a point mass. This is the usual 1-parameterization ([Nolan, Theorem 1.2 and (1.8)](https://edspace.american.edu/jpnolan/wp-content/uploads/sites/1720/2024/06/Book2Chapter1.pdf#page=10)). The law is strictly \(1\)-stable if \(\int s\,\Lambda(ds)=0\), since scaling in (1) then causes no extra logarithmic translation.

For \(n\) specified laws with data \((\Lambda_i,\delta_i)\), put
\[
 \mathcal B_{n,d}=
 \left\{z=(z_1,\ldots,z_n)\in(\mathbb R^d)^n:
  \ \sum_i z_i=0,\quad\sum_i |z_i|=1\right\}.
\]
Here \(|\cdot|\) is the Euclidean norm on each block. A deterministic **sum** \(K\) is attainable by a coupling of the laws if and only if there is a finite positive measure \(\eta\) on \(\mathcal B_{n,d}\) such that
\[
 \Lambda_i=\int |z_i|\,\delta_{z_i/|z_i|}\,d\eta(z),\qquad i=1,\ldots,n,
 \qquad
 K=\sum_i\delta_i+\frac2\pi\int\sum_i z_i\log|z_i|\,d\eta(z).
\tag{2}
\]
A zero block contributes zero. In the homogeneous case the center is \(K/n\). One can average \(\eta\) over permutations and replace the first identities by their average with \(\Lambda_i=\Lambda\). In particular, if \(n\) identical \(1\)-stable marginals admit a constant sum, their law is strictly \(1\)-stable, since integrating \(s\) in the spectral identities and summing gives \(\sum_i\int s\,d\Lambda_i=0\). The entire set of attainable sums is compact and convex when nonempty: the measures in (2) have fixed mass \(\sum_i\Lambda_i(S^{d-1})\) on a compact space, and the integrands in both identities are continuous in their weak-measure tests, including at zero blocks.

### Sufficiency

On \((\mathbb R^d)^n\) define a joint \(1\)-stable law by
\[
 \log \mathbb E \exp\!\left(i\sum_i\langle u_i,W_i\rangle\right)
 =-\int_{\mathcal B_{n,d}}\left(|\langle u,z\rangle|
    +\tfrac{2i}{\pi}\langle u,z\rangle\log|\langle u,z\rangle|\right)\,d\eta(z),
\tag{3}
\]
where \(\langle u,z\rangle=\sum_i\langle u_i,z_i\rangle\). For a finite atomic \(\eta\), this is a sum of independent skew \(1\)-stable line variables with the indicated intensities; the general case follows by a finite-atomic approximation and the continuity theorem for characteristic functions (or directly by the Lévy formula). The block angular normalization in (3) is not required to be Euclidean. The vector is supported on \(\sum_i W_i=0\), because (3) vanishes when \(u_1=\cdots=u_n\). Its \(i\)-th marginal has spectral measure \(\Lambda_i\) and location \(-(2/\pi)\int z_i\log|z_i|\,d\eta\), by writing \(z_i=|z_i|s\) in the log. Translate each marginal to location \(\delta_i\); their total sum becomes exactly \(K\) in (2).

### Necessity

Suppose \(X_1,\ldots,X_n\) have the prescribed laws with sum \(K\). Set \(Y_i=X_i-K/n\), so that \(Y\) lives on the sum-zero hyperplane. For \(R>0\), define the measure \(M_R=R\,\operatorname{Law}(Y/R)\) on the punctured product, using block radius \(r(z)=\sum_i|z_i|\). The Lévy measure of (1), in Euclidean polar coordinates, is
\[
 \frac2\pi\, t^{-2}\,dt\,\Lambda_i(ds).
\tag{4}
\]
Indeed the compensated radial integral at a real scalar \(a\) has real part \(-\pi|a|/2\) and imaginary part \(a(C-\log|a|)\); a constant linear term is absorbed in the drift. This gives both the normalization and the angular measure in (4). By [Hult–Lindskog, *On regular variation for infinitely divisible random vectors and additive processes*, Proposition 3.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6B0DEEADAE0FF78914E27D3DE70E4247/S0001867800000847a.pdf/on-regular-variation-for-infinitely-divisible-random-vectors-and-additive-processes.pdf#page=3), a regularly varying Lévy measure is the marginal tail limit. Thus \(R\,\operatorname{Law}(Y_i/R)\) converges vaguely off zero to (4), with a uniform \(O(1/t)\) bound for the ordinary tail \(\mathbb P(|Y_i|>t)\) (a degenerate marginal is immediate). By a union bound,
\[
 M_R\{r(z)>a\}\le C/a
\tag{5}
\]
uniformly in \(R,a>0\), enlarging \(C\) at bounded tail arguments.

The joint vector need not be regularly varying. Instead take the logarithmic averages
\[
 \overline M_T=\frac1{\log T}\int_1^T M_R\,\frac{dR}{R}.
\]
Bound (5) gives a vaguely convergent subsequence on the punctured product, with limit \(M\) supported on the sum-zero hyperplane. In a compactly supported test away from zero, replacing \(z\) by \(z/b\), for fixed \(b>0\), shifts the averaging interval by \(\log b\) and multiplies by \(1/b\). The two end pieces are \(O_b(1/\log T)\) by (5). Thus \(M(bE)=b^{-1}M(E)\); in block polar coordinates it equals \((2/\pi)t^{-2}\,dt\,\eta(dz)\) for some finite positive \(\eta\) on \(\mathcal B_{n,d}\). Projection to any one block preserves the marginal tail limit (4): for a test compactly supported away from zero in that block, first truncate the full block radius and then use (5) to remove the truncation at infinity; there is no small-radius problem. The pushforward under \(tz\mapsto tz_i\) changes the \(t^{-2}dt\) factor by \(|z_i|\). This proves the spectral identities in (2). In particular \(\sum_i\int s\,d\Lambda_i(s)=0\), including if the individual marginals are not strictly stable.

To retain the deterministic sum, test instead against
\[
 F_u(z)=\sum_i\sin\langle u,z_i\rangle .
\]
Near zero, on the sum-zero hyperplane this is \(O_u(r(z)^3)\) since the linear terms cancel. It is bounded at infinity. By (5) its integrals converge along the averaged subsequence, since the small-radius omission is \(O_u(\epsilon^2)\) and the large-radius omission is \(O(1/L)\). On the original probability side the characteristic expansions in (1) give
\[
 \lim_{R\to\infty}R\sum_i\mathbb E\sin\langle u,Y_i/R\rangle
 =\left\langle u,\sum_i\delta_i-K\right\rangle
  -\frac2\pi\sum_i\int\langle u,s\rangle\log|\langle u,s\rangle|\,\Lambda_i(ds).
\tag{6}
\]
The potentially divergent \(\log R\) terms cancel by the just-proved total spectral barycenter identity, and the per-term expansion error is \(O_u(R^{-1}\log^2 R)\) after multiplication by \(R\). On the angular side, since \(\sum_i\langle u,z_i\rangle=0\),
\[
 \int_0^\infty\sum_i\sin(t\langle u,z_i\rangle)\,\frac{dt}{t^2}
 =-\sum_i\langle u,z_i\rangle\log|\langle u,z_i\rangle|.
\]
This follows by subtracting the same cutoff-linear compensator in each term, and the sum is absolutely integrable. Splitting each logarithm into the unit-direction part and \(\log|z_i|\), the spectral identities cancel the directional terms against (6). The remaining equality, for every \(u\), is precisely the center formula in (2).

## 2. Sharp stable dimension threshold and Wang’s exact question

Let \(\Lambda\) on the sphere of \(\mathbb R^k\) have zero barycenter. For a finite atomic measure with masses \(a_j\) at directions \(s_j\), the nonnegative weights \(a\) satisfying \(\sum_j a_js_j=0\) split into finitely many nonnegative balanced weight vectors, each supported on at most \(k+1\) directions. To see this, apply Carathéodory to the directions with positive residual weights, pick a balanced convex combination on at most \(k+1\) of them, and subtract the largest allowable nonnegative multiple. At least one coordinate disappears each time. Normalize each balanced vector by its total mass \(l\), form an angular tuple whose nonzero blocks are its weighted direction vectors divided by \(l\), and pad by zeros to \(n\ge k+1\) blocks. Give it mass \(nl\) and average over permutations. The resulting measure on \(\mathcal B_{n,k}\) supplies the spectral identities in (2). Equivalently for each finite balanced tuple one can cyclically permute \(n\) independent scalar skew \(1\)-stable variables with these coefficients; all tuples then sum to zero before a deterministic location correction.

For general \(\Lambda\), partition the sphere into cells of shrinking mesh and replace a cell by a vector \(b=\int_{\mathrm{cell}}s\,d\Lambda(s)\), with spectral mass \(|b|\) at \(b/|b|\), omitting zero. The new finite spectral measures have exactly zero barycenter and converge weakly to \(\Lambda\): in a small cell the mass error and the change in unit direction tend uniformly to zero relative to cell mass. Their representing balanced measures live on the fixed compact \(\mathcal B_{n,k}\), with bounded masses. Any weak subsequential limit keeps the commuting spectral tests, which are continuous also where a block is zero. The logarithmic location correction is continuous as well, so centers do not escape. This proves every strictly \(1\)-stable law in dimension \(k\) is \(n\)-CM for every \(n\ge k+1\).

Now take \(d+1\) vertices \(s_1,\ldots,s_{d+1}\) of a centroid-zero regular simplex on the sphere in \(\mathbb R^d\), and choose \(\Lambda=\sum_{j=1}^{d+1}\delta_{s_j}\), \(\delta=0\). This law is strictly \(1\)-stable, but if it were \(n\)-CM for \(n\le d\), then by (2), almost surely under its representing measure, each nonzero block would point in one of the simplex directions. Their balanced sum forces all \(d+1\) directions to appear: their only nonzero linear relation is proportional to the all-ones relation. A tuple with only \(n\) blocks cannot do this. Thus its exact mixability threshold is \(d+1\).

Projection of a strictly \(1\)-stable law is again strictly \(1\)-stable by the characteristic-function scaling identity, including the case of a lower-dimensional support. Taking \(d=n\), every proper subspace has dimension \(k\le n-1\) and hence the projected simplex law is \(n\)-CM by the upper result; the original law is not. Each projected line is a symmetric Cauchy about its own location: in (1), for a fixed direction \(u\), the \(\log|t|\) skew term in the exponent of \(\langle u,X\rangle\) vanishes by zero barycenter, leaving a linear location term. Those locations need not vary linearly with \(u\).

## 3. Scalar check, and the known Cauchy result

For \(d=1\) and identical scalar Cauchy laws of scale \(\sigma\), the spectral masses are \(\sigma/2\) at each sign. In every normalized balanced angular tuple the positive and negative masses are each \(1/2\). Writing their normalized weights as \(p\) and \(q\), the log term in (2) is \((H(q)-H(p))/2\), where \(H\) is Shannon entropy. Its extrema are \(\pm\frac12\log(n-1)\), attained when one sign has a single block and the other has \(n-1\) equal blocks. Any such tuple has the correct average spectral masses after permutation averaging, and the representing measure has total mass \(n\sigma\). Thus the allowed per-coordinate center interval is
\[
 \delta+\big[-\sigma\log(n-1)/\pi,\ \sigma\log(n-1)/\pi\big] .
\]
This is precisely the earlier Puccetti–Rigo–Wang–Wang scalar theorem. It also independently checks the simplex normalization: at \(u=s_j\), the scale is \(2\) and the scalar location is \(-2\log(d)/\pi\). For \(n\le d\) the allowed centers in all these \(d+1\) directions are strictly negative, so none can be the projections of a common vector center, since \(\sum_j s_j=0\).
