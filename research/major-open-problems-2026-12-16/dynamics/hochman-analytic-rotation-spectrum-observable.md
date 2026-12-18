# Finite observability of the spectrum of a Hölder-coded irrational rotation

[Michael Hochman, *What can we learn by observing a stationary process?*, p. 2, second problem](https://math.huji.ac.il/~mhochman/problems/estimation-from-samples.pdf#page=2) asks for the finite observability of the spectrum under analytic observation of an irrational circle rotation. We use the usual circle convention \(x_n=f(x+n\alpha)\) on \(\mathbb T=\mathbb R/\mathbb Z\), with \(x\) Haar and \(\alpha\) irrational. The rotation parameter to be recovered is the generator, up to sign, of the **observed process's intrinsic eigenvalue group**. It is the underlying \(\alpha\) exactly when the observable generates the full rotation. A restriction merely excluding an individual monomial does not guarantee generation.

**Theorem.** There is a single Borel sequence of finite-observation rules \(s_n:\mathbb C^n\to[0,1/2]\) such that for every irrational \(\alpha\), every Hölder observable \(f:\mathbb T\to\mathbb C\) (no specified exponent or constant), and every starting point \(x\), \(s_n(f(x),\ldots,f(x+(n-1)\alpha))\) tends to the intrinsic rotation angle in \([0,1/2]\) of the observed process. Constants give the trivial system with estimated angle zero. Hence the answer for analytic generators, and more generally the intrinsic spectrum for all analytic observables, is affirmative, even with convergence at every starting phase.

**Scope and related work.** [Quinn–Thomson (1991)](https://doi.org/10.1093/biomet/78.1.65) study frequency estimation under a finite-harmonic oscillation model; [Lavielle–Lévy-Leduc (2005)](https://doi.org/10.1109/TSP.2005.849156) and [Lévy-Leduc–Moulines–Roueff (2008)](https://arxiv.org/abs/0801.0158) address semiparametric period estimation in other sampling regimes (vanishing spacing or irregular sampling). The question here is the intrinsic irrational rotation frequency under fixed unit spacing, with no finite-harmonic assumption or prior known Hölder bounds. [Rupniewski (2022), §§3 and 5](https://doi.org/10.1049/sil2.12086) reconstructs the period from a curve of sample trains and studies finite samples under additional covering-dimension and ordering information. Our single finite-prefix rule assumes neither that information nor a known Hölder exponent. Targeted exact-scope searches did not locate this observation theorem. We do not assert a noise rate or a finite-complexity estimation algorithm.

## 1. Intrinsic angle and single-orbit uniqueness

For a nonconstant \(f\), let \(r\ge1\) be the gcd of the integers \(k\ne0\) with \(\widehat f(k)\ne0\). The gcd is realized by some finite subset. Fourier uniqueness and continuity give \(f(t+1/r)=f(t)\), so \(f(t)=g(rt)\) for a Hölder \(g\) whose nonzero Fourier frequencies have gcd one. To see the Hölder assertion, take preimages of two arguments of \(g\) at the minimal circle distance divided by \(r\). Set \(\beta=r\alpha\) modulo 1; the observed sequence equals \(g(rx+n\beta)\). Conversely every such gcd-one \(g\) generates rotation by \(\beta\): if two starting points have the same one-sided coding, density of the \(\beta\)-orbit gives a translation period of \(g\) equal to their difference. A period \(a\) has \(ka\in\mathbb Z\) for every nonzero Fourier index, so the gcd-one condition gives \(a=0\). The continuous injective compact coding map implements the claimed isomorphism. In particular the spectrum is the cyclic group \(\langle \beta\rangle\subset\mathbb T\), and its generator is unique up to sign.

We will also use this deterministic uniqueness for an infinite word, since a fitted model could have a rational angle. For \(z_j=g(y+j\beta)\), \(\beta\) irrational, the Bohr coefficient at \(\xi\) is
\[
 \lim_{N\to\infty}\frac1N\sum_{j=0}^{N-1} z_j e^{-2\pi i j\xi}
   =\begin{cases}\widehat g(k)e^{2\pi i k y}, &\xi=k\beta\bmod 1,\\
                  0,&\text{otherwise}.\end{cases}
\]
For a trigonometric polynomial this is the geometric-sum formula, and uniform approximation proves it for continuous \(g\). Thus the word itself determines \(\langle\beta\rangle\) when the gcd is one. Such a nonconstant word is not periodic: one of its nonzero Fourier lines has irrational frequency. A competing rational angle yields a periodic word, so cannot represent it.

If instead the intended output were the parameter of an unobserved larger base rotation, recovery is impossible without a generating condition: any nonconstant analytic \(g\), with at least two nonzero frequency terms if desired, gives precisely the same observed process from \((t\mapsto g(2t),\alpha)\) as from \((g,2\alpha)\). For irrational \(\alpha\) these base angles are different even up to sign.

## 2. A compact finite-prefix rule

Absorb the unknown phase into the observable by translating \(g\), preserving its Hölder norm and Fourier magnitudes. It suffices to fit words of the form \(z_j=g(j\beta)\). For an integer \(M\ge1\), let \(\mathcal K_M\) consist of functions with uniform bound \(M\), \(1/M\)-Hölder constant at most \(M\) on the standard circle metric, and having some finite set of indices \(F\subset\{-M,\ldots,M\}\setminus\{0\}\) such that \(\gcd F=1\) and \(|\widehat g(k)|\ge1/M\) on \(F\).

Each \(\mathcal K_M\) is compact for the uniform norm. The uniform and Hölder bounds give Arzelà–Ascoli compactness; the Fourier condition is a finite union of closed conditions. The classes are increasing and every gcd-one Hölder function belongs to some class, by a finite gcd witness. For each \(n\) a word is compatible with \(\mathcal K_M\) if there exist \(\gamma\in\mathbb T\), **not** restricted to be irrational, and \(h\in\mathcal K_M\) with \(z_j=h(j\gamma)\) for \(0\le j<n\). The set of compatible words is compact, as the continuous image of \(\mathbb T\times\mathcal K_M\).

If a word is compatible with any class, use the first compatible \(M\), and output
\[
 \min\bigl\{\|\gamma\|_{\mathbb T}:
         \gamma,h\ \text{compatible at that }M\bigr\}.
\]
This minimum exists by compactness. At any fixed \(M\), the set of compatible words whose minimum is at most a prescribed bound is compact by the same projection with the extra closed restriction on \(\gamma\). Thus the minimum is Borel on the compact compatibility set; selecting the first class preserves Borel measurability. Return zero when no class is compatible. Also return zero on constant words, which is harmless for a sampled nonconstant continuous function on a dense orbit since some finite prefix is already nonconstant.

For a true nonconstant process, every prefix is compatible with some fixed \(M_0\) after the intrinsic reduction in §1. Candidate fits from the chosen classes therefore lie in the fixed compact space \(\mathbb T\times\mathcal K_{M_0}\). Every subsequence of these fits admits a convergent subsubsequence; since the data word grows, the limit represents *every* entry of the infinite observed sequence. Its angle is irrational and its gcd is one, so §1 forces its angle up to sign to equal \(\beta\). This proves convergence of the outputs to \(\|\beta\|_{\mathbb T}\), for every phase, without a uniform rate or a priori regularity bound.
