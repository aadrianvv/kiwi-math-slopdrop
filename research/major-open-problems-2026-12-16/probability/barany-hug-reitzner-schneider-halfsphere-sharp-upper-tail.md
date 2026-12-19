# Sharp upper tails for halfsphere hulls and the independent-row upper test

This is a companion to the [first-order halfsphere envelopes](barany-hug-reitzner-schneider-halfsphere-hausdorff-envelopes.md) for the spherical Hausdorff error studied by [Bárány–Hug–Reitzner–Schneider (2016), Theorems 8.4–8.7](https://arxiv.org/pdf/1505.04672#page=16). In the same notation let \(D_n\) denote the error for \(n\) uniform points on a closed hemisphere of \(\mathbb S^d\), \(d\ge2\), and \(D(t)\) its Poisson-sample version of mean \(t\). There are dimension-dependent constants and a sufficiently small fixed \(\delta_0>0\) such that uniformly for \(0<\delta\le\delta_0\),
\[
\begin{split}
 \Pr(D_n>\delta)
     &\asymp (1+n\delta)^{d-1}(1-\delta/\pi)^n,\\
 \Pr(D(t)>\delta)
     &\asymp (1+t\delta)^{d-1}e^{-t\delta/\pi}.                      \tag{1}
\end{split}
\]
The Poisson error on a totally empty sample may be set to \(\pi\), immaterial at these thresholds. This identifies the polynomial prefactor up to constants, not an asymptotic multiplicative constant. [Calka (2002), *The distributions of the smallest disks containing the Poisson–Voronoi typical cell and the Crofton cell in the plane*](https://doi.org/10.1239/aap/1037990949) treats the corresponding limiting planar-cell distribution, not the uniform finite-sample and pathwise statements here.

## 1. Sharp two-sided one-row estimates

The polar lune representation in the companion uses \(T=\tan(\text{latitude})\) and independent uniform \(U\in\mathbb S^{d-1}\), with \(T\) having positive bounded density near zero. Let \(W(u,\delta)=\{T<(\tan\delta)\langle U,u\rangle_+\}\), of exact mass \(\delta/\pi\). For any directions \(u,v\) and small \(\delta\),
\[
       \mu(W(v,\delta)\setminus W(u,\delta))\ge c\delta\,|u-v|.     \tag{2}
\]
Indeed the symmetric difference mass is bounded below by \(c\tan\delta\) times \(\mathbb E|\langle U,u\rangle_+-\langle U,v\rangle_+|\) using the positive lower density of \(T\). By antipodal symmetry this expectation is \(\tfrac12\mathbb E|\langle U,u-v\rangle|\), because \(|a_+-b_+|+|(-a)_+-(-b)_+|=|a-b|\). Rotational invariance makes it a fixed positive multiple of \(|u-v|\), and equal lune masses give half the symmetric difference for (2).

Let \(x=n\delta\) (or \(x=t\delta\)). An angular net of mesh \(c/(1+x)\) has \(O((1+x)^{d-1})\) directions. If a direction is empty, the net direction within the mesh has a trimmed empty lune with threshold \((\langle U,v\rangle-\eta)_+\) instead of \(\langle U,v\rangle_+\), where \(\eta=c/(1+x)\) (increase \(c\) by a fixed factor if needed for the covering radius). By the upper density bound the mass loss is \(O(\delta\eta)\), so the no-hit probability increases over the fixed-direction value by at most a constant factor: \(n\delta\eta\) and \(t\delta\eta\) are bounded. Union bound proves the upper sides of (1). The lune criterion is exact in the direction required: \(D_n>\delta\) produces an empty lune; a deterministic empty lune forces \(D_n>\delta\) except for a null boundary equality event.

For the lower bound \(x\le2\) is immediate from one lune. Otherwise choose a separated net of mesh \(1/x\) with \(M\asymp x^{d-1}\) directions, and let \(Y\) count its empty lunes. Write \(p\) for the fixed-dir no-hit probability. A pair \(u,v\) is jointly empty with probability at most \(p\,\exp(-c x|u-v|)\), by (2), either by Poisson independence or comparing \((1-\mu(W(u)\cup W(v)))^n\) to \(p=(1-\delta/\pi)^n\). Around one direction the number of grid points in each ball of radius \(k/x\) is \(O((1+k)^{d-1})\), by spherical packing. Therefore \(\mathbb EY^2\le C M p\), including the diagonal, while \(\mathbb EY=Mp\). Paley–Zygmund gives \(\Pr(Y>0)\ge c M p\), proving (1).

## 2. Full upper-envelope test in independent rows

Let row \(n\) consist of \(n\) independent uniform observations, with different rows independent, as in Assumption \((*)\) of the original paper. For any deterministic nonnegative \(a_n\to0\), \(D_n>a_n\) infinitely often has probability one or zero according as
\[
                       \sum_n(1+n a_n)^{d-1}(1-a_n/\pi)^n           \tag{3}
\]
diverges or converges, respectively. This is exactly (1) and the two Borel–Cantelli lemmas; no monotonicity of \(a_n\) is needed. In particular
\[
           \limsup_{n\to\infty}
                  \frac{nD_n/\pi-\log n}{\log\log n}=d
                           \qquad\text{a.s.}
\]
Indeed for \(a_n=\pi(\log n+\gamma\log\log n)/n\) each summand in (3) is comparable to \(n^{-1}(\log n)^{d-1-\gamma}\), since \(n a_n^2\to0\). The series diverges precisely when \(\gamma\le d\). This is separate from the [nested-model second-order envelope](barany-hug-reitzner-schneider-halfsphere-nested-second-order.md), which requires time-dependent rather than independent-row comparisons.
