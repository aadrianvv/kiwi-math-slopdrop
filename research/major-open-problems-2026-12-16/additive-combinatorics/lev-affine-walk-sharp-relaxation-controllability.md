# Sharp relaxation for addition–multiplier walks

Research manuscript. Independently checked internally; not externally refereed.

**Theorem A (prime-order optimum).** On \(\mathbb F_p\), give the four maps \(x\mapsto x+1,x-1,ax,a^{-1}x\) equal probability, where \(a\in\mathbb F_p^\times\). Let \(\Delta(p,a)=1-\lambda_2\) be the ordinary reversible spectral gap (not the absolute gap). Then
\[
 \max_{a\in\mathbb F_p^\times}\Delta(p,a)
 \asymp \left(\frac{\log\log p}{\log p}\right)^2.
\tag{1}
\]
An explicit choice such as \(a=\lfloor(\log p)^{1/3}\rfloor\) attains the order. More precisely, for an integer representative \(a\ge2\), put \(L=\lceil\log p/\log a\rceil\). Along every regime \(L\to\infty,\ a^2=o(L)\),
\[
 \Delta(p,a)\sim\frac{\pi^2}{4L^2}.
\tag{2}
\]
In particular (2) holds for each fixed integer \(a\ge2\).

**Theorem B (arbitrary linear multiplier in fixed characteristic).** Let \(V\ne0\) be a finite-dimensional vector space over \(\mathbb F_p\), \(S\in\operatorname{GL}(V)\), and \(e_1,\ldots,e_r\in V\) with \(r\ge1\). Choose uniformly among \(S,S^{-1}\) and translations by \(\pm e_i\) (with multiplicities, including \(p=2\)). Set
\[
 L=\min\bigl\{m:\operatorname{span}_{\mathbb F_p}\{S^j e_i:0\le j<m,\ 1\le i\le r\}=V\bigr\},
\]
with \(L=\infty\) if the list does not span. The walk is irreducible if and only if \(L<\infty\). In the irreducible case, if \(m_p=\lceil(1-\cos(2\pi/p))^{-1}\rceil\), then for \(L\ge2\)
\[
 \frac{1-\cos(\pi/(L+2m_p))}{r+1}
 \le \Delta
 \le \frac{1-\cos(\pi/L)}{r+1}.
\tag{3}
\]
The lower bound holds also at \(L=1\). Thus, for fixed \(p\) and \(L\to\infty\) (more generally \(p^2=o(L)\)), \(\Delta\sim \pi^2/[2(r+1)L^2]\), uniformly in \(S\) and the vectors. For one translation on \(\mathbb F_{p^n}\) and multiplication \(Sx=ax\), connectedness means \(\mathbb F_p(a)=\mathbb F_{p^n}\); then \(L=n\). In Elkies's characteristic-two example, if choosing uniformly among the three listed moves rather than counting the additive involution twice, the asymptotic is instead \(\pi^2/(3n^2)\).

**Source and novelty scope.** [Croot–Lev, *Open Problems in Additive Combinatorics*, 2007, §7.9, p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24) asks whether a multiplier provides uniform expansion for the directed union of \(A,A+1,aA\). The answer is negative, but this qualitative answer is not claimed new: [Noam Elkies's 2013 MathOverflow answer](https://mathoverflow.net/a/125418) presents the Fourier orbit method for \(\mathbb F_{2^n}\), gives an \(O(1/n)\) gap upper bound there, and explicitly poses the prime-order nonexpansion as an exercise. [His subsequent 2013 answer](https://mathoverflow.net/questions/110077/showing-non-expansion-for-x-rightarrow-x1-x-rightarrow-2x/141286#141286) settles that prime-order nonexpansion for any fixed finite list of multipliers and translations using the simultaneous pigeonhole argument and a step-function test. The sharp squared rate below replaces that step test by a sine mode and supplies a matching lower bound. The new quantitative targets here are the sharp best prime-order gap, the full small-integer-multiplier asymptotic, and the controllability-length gap law. The [Chung–Diaconis–Graham process](https://fanchung.ucsd.edu/mypaps/fanpap/88walks.pdf) and [Hildebrand's multiplicatively symmetrized variant](https://arxiv.org/abs/2007.09126) apply a multiplication and a random addition within each time step; they concern a different kernel. Targeted searches of the reversible affine walk, the primary question, the orbit method and the controllability index did not locate (1)–(3). This is not a sharp claim about the vertex-isoperimetric constant, nor an assertion of exhaustive novelty.

## 1. A one-dimensional Fourier energy

Use the orthonormal additive characters indexed by \(v\in V^*\). The dual multiplier \(S^*v\) acts by \(x\mapsto v(Sx)\). Translation acts by the phase determined by \(v(e_i)\). If \(g\) is the vector of Fourier coefficients of a mean-zero function, the quadratic form of \(I-P\) is
\[
 c_r\sum_{v\ne0}|g(S^*v)-g(v)|^2
  +2c_r\sum_{v\ne0}\sum_{i=1}^r
       (1-\cos(2\pi v(e_i)/p))\,|g(v)|^2 ,
 \qquad c_r=\frac1{2(r+1)} .
\tag{4}
\]
Thus each nonzero dual orbit is a cycle with fixed nearest-neighbor kinetic coefficient and a nonnegative diagonal potential. Complex Fourier test functions are allowed in the Rayleigh infimum of this real self-adjoint matrix, or take an appropriate real or imaginary part.

We use the following elementary interval comparison. Suppose that on each cycle the flagged sites have potential at least \(2c\,\sigma>0\) and the number of steps between consecutive flagged sites is at most \(L\); the kinetic coefficient is \(c>0\). For every interval between consecutive flagged sites, count half the potential of each endpoint toward the block. If the orbit has only one flagged site, the two endpoints are copies of that same site. Pad the two ends by \(m=\lceil1/\sigma\rceil\) edges each, extending the endpoint value linearly to zero at the outer endpoint. The artificial kinetic energies are \(c|g|^2/m\) on each pad, covered by the respective half-potentials. The Dirichlet spectral gap of the extended path with \(d+2m\) edges (if \(d\le L\) is the original number) is \(2c[1-\cos(\pi/(d+2m))]\), by the sine eigenvectors of the finite difference matrix. The extended mass dominates the old mass. Summing over blocks proves a lower bound \(2c[1-\cos(\pi/(L+2m))]\) for the cycle Rayleigh quotient. Conversely, on any segment of \(k\) consecutive sites with potential at most \(H\), a Dirichlet sine test supported on that segment gives a quotient at most \(2c[1-\cos(\pi/(k+1))]+H\), as long as the segment is shorter than the cycle. If it covers the cycle and all its potentials are at most \(H\), the constant vector there gives the bound \(H\).

## 2. Prime moduli and their optimum

For the upper bound take \(m=\lfloor (\log p)/(2\log\log p)\rfloor\) for large \(p\). Place the \(p\) points
\[
 k(1,a,\ldots,a^{m-1})/p\pmod1,\qquad k\in\mathbb F_p,
\]
into \(m^m<p\) cubes of side \(1/m\) in \([0,1)^m\); fractions refer to integer representatives of the residues. Two in one cube give a nonzero difference \(k\) with every \(\|ka^j/p\|_{\mathbb R/\mathbb Z}\le1/m\), \(0\le j<m\). The potential in (4) with \(r=1\) is \(O(m^{-2})\) on this entire segment. If the multiplicative order is at most \(m\), use the whole orbit, and otherwise the sine test. Both give the universal \(\Delta(p,a)=O((\log\log p/\log p)^2)\).

For a positive integer representative \(a\), flag a nonzero frequency \(k\) if \(\|k/p\|\ge1/(2a)\). As long as an orbit remains unflagged, centered integer representatives are multiplied by \(a\) without modular wrap, and their absolute sizes start at least 1. An unflagged run has length less than \(L=\lceil\log_a p\rceil\), since \(L\) consecutive unflagged states would imply the absolute size after the next exact multiplication is at least \(a^L\ge p\) and strictly less than \(p/2\). Thus the flag gaps in steps are at most \(L\). Their potentials in (4) are at least \(2c_1\sigma\) with \(\sigma=1-\cos(\pi/a)\asymp a^{-2}\); the padding length is \(O(a^2)\). Consequently when \(a^2=o(L)\) the interval lower bound is \((1-o(1))\pi^2/(4L^2)\). This applies to \(a=\lfloor(\log p)^{1/3}\rfloor\) and proves the matching order in (1).

For the companion sharp constant in the regime \(a^2=o(L)\), examine the explicit frequencies \(1,a,\ldots,a^J\) up to \(a^J\le p/L^2\). They are distinct positive integer representatives. Their count is \((1-o(1))L\) (the fractional number of omitted scales is \(O(\log L/\log p)=o(1)\)), and their potentials are \(O(L^{-4})\). The preceding sine bound supplies \((1+o(1))\pi^2/(4L^2)\), proving (2); if the segment happens to cover its cycle use the even smaller constant-test bound.

For clarity on the original directed question, reversible conductance for the four moves on a set \(A\) equals \((|(A+1)\setminus A|+|aA\setminus A|)/(2|A|)\), since in and out boundary sizes agree for each permutation. The vertex gain in §7.9 is at most the numerator before dividing by \(2|A|\). Cheeger's inequality applied to the upper gap in (1) therefore gives, for each nonzero \(a\), a set \(0<|A|<p/2\) with gain ratio \(O(\log\log p/\log p)\). For \(a=0\), simply take an initial interval containing zero with cardinality \((p-1)/2\). This recovers the indicated qualitative nonexpansion without confusing the spectral optimum with an optimum vertex boundary estimate.

## 3. Controllability and long zero-potential runs

The orbit of zero under the affine generators is exactly \(\operatorname{span}_{\mathbb F_p}\{S^j e_i:j\in\mathbb Z,\ 1\le i\le r\}\): conjugating translations by \(S^j\) yields those translations, and the generators all preserve the span. Since \(S\) has finite order, \(j\ge0\) suffices; hence the irreducibility criterion. The uniform random walk has gap zero in the reducible case.

By (4), vanishing potential for \(m\) consecutive sites \(v,S^*v,\ldots,(S^*)^{m-1}v\) is exactly annihilation by \(v\) of the spanning list defining \(L\) at cutoff \(m\). Thus for \(L<\infty\) every \(L\) consecutive sites have a positive potential, and there exists a nonzero character with \(L-1\) consecutive zero sites if \(L\ge2\). The latter has orbit strictly longer than its zero segment because an entirely zero cycle would contradict \(L<\infty\). Flag all positive sites. The smallest positive potential is at least \(2c_r(1-\cos(2\pi/p))\). The padded lower bound and the sine upper bound in §1 give precisely (3). With characteristic fixed, the additive padding is fixed and the leading constant follows. For the characteristic-two three-move convention the kinetic weight in (4) is \(1/3\) and the positive diagonal weight is uniformly bounded below; the identical estimates give the stated \(\pi^2/(3n^2)\). This exact form is uniform in the choice of field generator and does not require a generator of the multiplicative group.
