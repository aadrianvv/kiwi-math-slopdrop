# The sparse scan constant is Schneider's mixed translative functional

**Research draft, 19 December 2026.** This is a short identification for the growing-cluster scan in the [accompanying Aldous H1/H3 notes](./aldous-growing-sparse-cluster-arbitrary-convex-windows.md). The deterministic oriented determinant integral below is **prior**: [Schneider, *Mixed Functionals of Convex Bodies* (2000), equations (18), (29)–(30)](https://link.springer.com/content/pdf/10.1007/s004540010054.pdf#page=9). The contribution here is to identify exactly the newly obtained simultaneous sparse-scan intensity, equivalently the inverse-volume mean of its directed Poisson cell, with that integral. No new geometric formula or lower-bound claim for Schneider's difference bodies is intended.

Let \(B\) be any fixed \(d\)-dimensional convex window and \(C\) its local directed cell from the arbitrary-window scan theorem, with outward normal–offset intensity \(S_B(-du)\,ds/|B|\), \(s\ge0\). Let \(D^m B=\{(x_i):B\cap\bigcap_{i=1}^m(B+x_i)\ne\varnothing\}\) and write \(\beta(B,\ldots,B)\), with \(d\) arguments, for Schneider's mixed translative functional \(V^{(0)}_{d-1,\ldots,d-1}\). Then
\[
 \boxed{\quad
 \chi_B=\mathbb E|C|^{-1}
      =\frac{\beta(B,\ldots,B)}{d!\,|B|^d}
      =\lim_{k\to\infty}\frac{|D^{k-1}B|}{k^d |B|^k}.
 \quad} \tag{1}
\]
In particular, writing \(\omega(\operatorname{pos}(\cdot))\) for the spherical solid angle normalized to total sphere mass one, the scan constant is the explicit integral
\[
 \chi_B=\frac1{d!\,|B|^d}\int_{(S^{d-1})^d}
     \omega(\operatorname{pos}(u_1,\ldots,u_d))
     |\det(u_1,\ldots,u_d)|\prod_i S_B(du_i).
 \tag{2}
\]
One may replace the angle by the indicator that a generic fixed direction belongs to the positive hull, by Schneider's (29). Reflecting all normals does not change the angle average. For symmetric \(B\), signs make that angle average \(2^{-d}\) in the integral, recovering the determinant normalization of the symmetric scan. For a planar centrally symmetric window, Schneider's [1970 difference-body formula, quoted in Putterman's report, Theorem 1](https://publications.mfo.de/bitstream/handle/mfo/4274/OWR_2024_58.pdf#page=38) moreover gives \(|D^{k-1}B|=k^2 |B|^{k-1}\) exactly; in the disk this is the deterministic coefficient underlying Aldous's fixed-\(k\) planar constant. The uniform growing-\(k\) probabilistic limit is a different statement.

## 1. Fixed-size cluster count and the diagonal bridge

Use a Poisson sample of intensity \(n\) on the unit torus and first fix \(k\ge2\). The expected number of unordered \(k\)-point subsets contained in some translate of \(rB\) is, for small \(r\),
\[
 \frac{n^k}{k!}\,r^{d(k-1)}\,|D^{k-1}B|.
\]
Indeed anchor one point and take relative coordinates: the admissible vectors are a reflected \(rD^{k-1}B\) and local torus coordinates introduce no wrapping ambiguity. Choose \(r\) by setting \(\mu=n|B|r^d\) and \(n|B|\,k^d\mu^{k-1}/k!=s>0\). For fixed \(k\), \(\mu\to0\), and the mean of this count is exactly \(s|D^{k-1}B|/(k^d|B|^k)\). Its void probability tends to the exponential of minus that mean. To see the Poisson approximation, expand every fixed factorial moment. A connected group of overlapping labeled \(k\)-subsets on \(q\) distinct points has every point within \(O_{k,\ell}(r)\) of one anchor, since each subset fits inside one \(rB\). Its integrated contribution is \(O_{k,\ell,B}(n^q r^{d(q-1)})\). For any group of at least two distinct subsets, \(q\ge k+1\), and this is \(O((n^k r^{d(k-1)})(nr^d)^{q-k})=o(1)\). The groups consisting of a single subset factor and give the Poisson factorial moments. Bonferroni (or the method of moments) gives the asserted void limit.

For each \(k\) pick \(n=n(k)\) so large that this fixed-\(k\) void estimate has error at most \(1/k\) and \(\mu\le1/k\). The exact scanning parameter \((k/r)^d\Pr(\operatorname{Poi}(\mu)\ge k)\) is then \(s(1+o(1))\), since the ratio of the tail to the \(k\)-point mass tends to one and \(e^{-\mu}\to1\). This is also a valid array for the **proved** simultaneous sparse scan theorem; its void probability tends to \(e^{-s\chi_B}\). Comparing the limits gives the last identity of (1). The use of a diagonal requires no fixed-\(k\) estimate uniform in \(k\).

## 2. Selecting the known leading translative coefficient

For completeness the passage from Schneider's mixed functionals to the limit is elementary. Apply his (18) to the \(k\) copies of \(B\). The exponents of their individual scale parameters are at most \(d\) and sum to \(d(k-1)\), so their deficits from \(d\) sum to \(d\). An index with full scale degree \(d\) can be removed, extracting \(|B|\): by the symmetry of the translative functional, integrate that shape's translation against the fixed intersection \(A\) of the other translates. The resulting volume is \(|A-\lambda B|\), whose degree-\(d\) coefficient in \(\lambda\) is \(|B|\) if \(A\ne\varnothing\), and zero if empty. Thus the remaining translation integral is exactly the corresponding one with that body removed.

The leading multiplicity comes from \(d\) deficient indices all of deficit one. Their contribution is \(\binom{k}{d}|B|^{k-d}\beta(B,\ldots,B)\). All other patterns have at most \(d-1\) deficient indices, hence multiplicity \(O_d(k^{d-1})\), and have fixed reduced functionals after extracting all full-degree indices. Dividing by \(k^d|B|^k\) gives the middle expression of (1). Formula (2) is then exactly Schneider's prior (30). This completes the evaluation of the new scan constant using the known geometry.
