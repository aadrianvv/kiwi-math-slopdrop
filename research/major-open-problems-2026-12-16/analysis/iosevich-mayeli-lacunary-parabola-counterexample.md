# A lacunary parabola disproves the pointwise collinearity and finiteness claims for approximate orthogonality

Research note, 19 December 2026. In [Iosevich–Mayeli, arXiv:2301.09144, (1.5), Theorem 1.7 and §7(iv)](https://arxiv.org/pdf/2301.09144#page=5), the unit-ball hypothesis (1.5) bounds every pair coefficient by a bounded positive measurable \(\phi(t)\) with \((1+t)^{(d+1)/2}\phi(t)\to0\). Theorem 1.7 says that such a set is collinear and, if \(d\ne1\bmod4\), finite. The corresponding finiteness claim for \(d\ne1\bmod4\), and collinearity for infinite sets when \(d\equiv1\bmod4\), are stated in the abstract of the [published Birkhäuser chapter (2026), pp. 219–233](https://link.springer.com/chapter/10.1007/978-3-031-95551-8_11); theorem numbers and displayed hypotheses below refer to the accessible arXiv version, not an inspected full publisher text.

**Counterexample.** For every \(d\ge2\) and \(0<\beta<1/2\) there is an infinite set \(A'\subset\mathbb Z^d\) having no three collinear points, and
\[
  |\widehat{1_{B_d}}(a-b)|\le C_{d,\beta}(1+|a-b|)^{-(d+1)/2-\beta}
   \qquad(a,b\in A',\ a\ne b).
\]
Here \(B_d\) is the Euclidean unit ball and the Fourier convention is \(e^{-2\pi i x\cdot \xi}\). The set is a subset of the exponential frame with frequency lattice \(\tfrac12\mathbb Z^d\) for \(L^2(B_d)\), by extending by zero to the cube \([-1,1]^d\) and applying Parseval. Thus it also satisfies the ambient-frame requirement in Remark 1.4 and, with the displayed monotone envelope, (1.3)–(1.4) for every \(1\le p\le\infty\). It does not contradict zero upper density. The companion provides a positive power bound for the full class, independently of this example. No claim is made against Iosevich–Rudnev's different result on exact orthogonality.

## 1. Distance phase and Fourier decay

Choose \(k\in\{1,2,3,4\}\) with \(k\equiv d-1\pmod4\) and let \(s=k/8\). The asymptotic zeros of the ball transform have leading phase \(s+\tfrac12\mathbb Z\): the standard Bessel asymptotic, also [their Lemma 3.1](https://arxiv.org/pdf/2301.09144#page=7), is
\[
 \widehat{1_{B_d}}(\xi)=c_d r^{-(d+1)/2}\sin(2\pi r-\pi(d-1)/4)
                      +O_d(r^{-(d+3)/2}),\qquad r=|\xi|\ge1,
\]
with \(c_d>0\). Choose an integer \(Q\ge2\) with \((1-1/Q)/2\ge\beta\), take \(m_1=4\), \(m_{j+1}=m_j^Q\), and set
\[
 n_j=8k m_j^2,\qquad
 a_j=(n_j/2,\sqrt{s n_j},0,\ldots,0)=(4k m_j^2,k m_j,0,\ldots,0).
\]
These points are uniformly separated and lie on a nondegenerate parabola.

For \(i<j\) put \(r=|a_j-a_i|\), \(X=(n_j-n_i)/2\), and \(u=\sqrt{n_i/n_j}\). Set \(Y=\sqrt{s}(\sqrt{n_j}-\sqrt{n_i})\). The identity \(Y^2=2sX(1-u)/(1+u)\) gives the exact formula
\[
  r-X=s\,\frac{1-u}{1+u}\,\frac{2X}{X+r}.
\]
In particular \(0\le r-X\le s\), and both multiplier factors are in \([0,1]\). The deficit is bounded by
\[
 0\le X+s-r\le 2su+\frac{s^2}{2X}.
\]
Indeed \(1-(1-u)/(1+u)\le2u\), and \(1-2X/(X+r)=(r-X)/(X+r)\le s/(2X)\). Since \(n_i\le (8k)^{1-1/Q}\,n_j^{1/Q}\) and \(X,r\asymp n_j\) uniformly in \(i<j\), the deficit is \(O_{d,Q}(r^{-(1-1/Q)/2})\). Now \(X\in\tfrac12\mathbb Z\), so the sine at \(X+s\) vanishes exactly. The sine is \(2\pi\)-Lipschitz in \(r\); the expansion gives the claimed envelope. Its dyadic \(L^p\) means obey (1.3) with \(c_j=O(2^{-\beta j})\) for \(j\ge0\), uniformly for every \(p\); enlarge finite-scale constants for \(j<0\).

For completeness, the section-6 implication matching two pinned distances at the smaller error scale does not follow from (1.5). Fix \(i\ne i'\), and let \(j\) grow. The same exact formula gives
\[
 r_{ij}-r_{i'j}=\frac{n_{i'}-n_i}{2}
        +\frac{2s(\sqrt{n_{i'}}-\sqrt{n_i})}{\sqrt{n_j}}+O_{i,i',d}(n_j^{-1}).
\]
The coefficient is nonzero, so the distance of this difference to \(\tfrac12\mathbb Z\) is of order \(n_j^{-1/2}\), not \(o(n_j^{-1})\) as in the implication (6.4)–(6.5) used in that section. The counterexample does not depend on diagnosing any particular proof step.

## 2. The preceding approximate-distance question also has a negative answer

Primary [§7(iv), pp. 13–14](https://arxiv.org/pdf/2301.09144#page=14) asks whether an infinite separated set must lie in a line if every Euclidean distance lies within \(O(D(t))\) of a fixed arithmetic progression \(c_1\mathbb Z+c_2\), where \(t\) is that distance and the normalized dyadic means of \(|D|^p\) tend to zero. The same parabola above refutes this even with a continuous monotone \(D(t)=C(1+t)^{-\beta}\), for all finite \(p\) and also in the supremum convention. If one wants a prescribed period \(c_1>0\) and shift \(c_2\), choose the representative \(s\in(0,c_1]\) of \(c_2\bmod c_1\) and put \(a_j=(c_1 n_j,\sqrt{2c_1 s n_j},0,\ldots,0)\) for any such lacunary positive integers \(n_j\). The same proof, with \(X=c_1(n_j-n_i)\), is unchanged and does not require the frequencies to remain integral. Even two parallel integer rows suffice for shift zero, but the parabola works for every shift and has no collinear triple.

**Priority scope.** The 2020 prequel only gives a zero-density/no-basis result under these approximately orthogonal assumptions, compatible with the example. Neither the negative answer nor a correction to the theorem appeared in a focused search. The exact-orthogonal results, which require actual Bessel zeros and not this first-order phase approximation, are unaffected.