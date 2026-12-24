# The signed planar single-crossing lemma

Technical dependency for [the Edrei–Fuchs proof](PROOF.md). This is the planar finite signed-log specialization of the stopping-scale argument in [*Single crossings of almost affine subharmonic functions*, §§2–4](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/eremenko-single-crossing/PROOF.md). Only this specialization is used here.

Write \(Q_b=(-b,b)^2\) with coordinates \(z=(x,y)\). Suppose \(w\) is harmonic plus a finite real linear combination of \(\log|z-a|\) in \(Q_1\), and
\[
 E=\|w-x\|_{L^1(Q_1)}+\|\Delta w\|(Q_1)
\]
is sufficiently small. There is a set of outer length \(O(E)\) in \(y\in[-1/2,1/2]\) such that, for every remaining \(y\), the slice of \(w\) is continuous on \([-1/2,1/2]\), with a zero \(g=g(y)\in(-1/4,1/4)\), and satisfies
\[
 \big|w(x,y)-(x-g)\big|\le \tfrac12 |x-g|\qquad(|x|\le1/2).
\]
In particular the zero and sign crossing are unique.

## Potentials and admissible rows

Let \(\Phi(z)=(2\pi)^{-1}\log|z|\), \(\mu=(\Delta w)|_{Q_{3/4}}\) (a signed finite atomic measure), \(\nu=|\mu|\), and \(v=\Phi*\mu\). Local log integrability gives \(\|v\|_{L^1(Q_1)}\le C E\). Thus \(w=x+h+v\) on \(Q_{3/4}\) off the singularities for a harmonic \(h\) with \(\sup_{\overline Q_{1/2}} (|h|+|\nabla h|)\le C E\), by the harmonic interior estimates. This uses the actual signed Laplacian in \(v\) and its variation in the bound.

Fix a small absolute constant \(\eta>0\). Discard \(y\) where the maximal density of the transverse projection of \(\nu\), measured on intervals \([y-s,y+s]\) and divided by \(s\), exceeds \(\eta\). The one-dimensional weak maximal inequality gives discarded length at most \(C E/\eta\). On each remaining (admissible) row \(\nu(B(z,s))\le\eta s\) at **every** \(z=(x,y)\), \(s>0\). In particular the row in \(\overline Q_{1/2}\) contains no atom of \(\mu\). Also \(|v|\le C\eta\) there: dyadic shells within radius \(1/2\) give the convergent series \(\sum_{j\ge0}\eta 2^{-j}(j+1)\) and the remaining log kernel is bounded, with mass \(O(\eta)\) on bounded balls. This also follows by taking the finite sum and noting all singularities in \(Q_{3/4}\) are avoided. For small enough \(\eta,E\), continuity and the signs at \(x=\pm1/4\) give the stated zero's existence.

## Truncated fields

Choose a smooth nondecreasing \(\chi\) equal to zero on \([0,1]\) and one on \([2,\infty)\). Define
\[
 F_s(z)=\int \chi(|z-a|/s)\nabla\Phi(z-a)\,d\mu(a).
\]
On a Lipschitz graph \(\Sigma\) of slope at most \(1/2\), the weak estimate
\[
 {\cal H}^1\{z\in\Sigma:\sup_{s>0}|F_s(z)|>\lambda\}\le C\|\mu\|/\lambda
\tag{A}
\]
follows from [Mas, *Variation for singular integrals on Lipschitz graphs*, Theorem 1.4](https://arxiv.org/pdf/1110.0633#page=3). Apply it to each component of the odd kernel \(\nabla\Phi\) and the signed ambient measure, with graph dimension one, ambient dimension two, and variation parameter \(3\). Hard truncations tend to zero at infinite scale, so their maximum is controlled by variation; smooth truncations here are averages of hard ones.

For \(z,z'\) on admissible rows, \(\ell=|z-z'|>0\), the shell estimates give
\[
 |v(z')-v(z)-(z'-z)\cdot F_{2\ell}(z)|\le C\eta\ell.
\tag{B}
\]
Indeed on \(|z-a|>4\ell\) the kernel error is at most \(C\ell^2|z-a|^{-2}\), summing to \(O(\eta\ell)\). On the complement the cutoff gradient term costs \(O(\nu(B(z,4\ell)))=O(\eta\ell)\). Subtract \((2\pi)^{-1}\log\ell\) from both potentials there; within radius \(5\ell\) of either endpoint the resulting log integral is \(O(\eta\ell)\) by the same dyadic summation. With only \(z\) on an admissible row, similarly
\[
 |F_s(z')-F_s(z)|\le C\eta\qquad (|z'-z|\le2s);
\tag{C}
\]
the translated kernels are bounded by \(C/s\) on \(|z-a|\le4s\) and their difference by \(Cs|z-a|^{-2}\) farther away.

## Choosing the last bad scale

Take \(\tau=1/10\) and \(\eta,E\) small enough that the errors in the gradient of \(h\), (B) divided by \(\ell\), and (C) are each below \(\tau/4\). For each bad zero \(z=(x,y)\) in \(\overline Q_{1/2}\) on an admissible row, meaning \(\sup_s|F_s(z)|>\tau\), let \(s_z\) be the largest scale with \(|F_{s_z}(z)|\ge\tau\). Such scales exist by continuity and uniformly vanish at large scales since \(|F_s|\le C\|\mu\|/s\).

From the transverse intervals \(B(y,s_z)\), the fivefold covering lemma chooses disjoint \(B(y_i,s_i)\) with associated zeros \(z_i=(x_i,y_i)\), covering all the bad parameters after fivefold enlargement. For two chosen zeros their distance \(\ell\) is at least \(s_i+s_j\), so \(|F_{2\ell}(z_i)|<\tau\). Subtracting the two equations \(w(z_i)=w(z_j)=0\) and applying (B) gives \(|x_i-x_j|\le (\tau+\tau/4+\tau/4)\ell\le \ell/4\). This yields a graph of slope at most \(1/\sqrt{15}<1/2\) on the selected transverse points. Extend to a global graph \(\Sigma\) of slope at most \(1/2\), for example by the infimum of the upward cones of that slope. Each point of \(\Sigma\) above the selected interval \(B(y_i,s_i)\) is within \(2s_i\) of \(z_i\) and has \(|F_{s_i}|>\tau/2\) by (C). Projecting (A) onto the transverse line bounds the total length of the disjoint intervals by \(C\|\mu\|/\tau\), so their fivefold enlargements cost \(O(E)\). The previously discarded rows also cost \(O(E)\) with fixed \(\eta\).

On every remaining row take a zero in \((-1/4,1/4)\). Its field is \(\le\tau\) at all scales. Apply (B) between that zero and any point of the row in \(\overline Q_{1/2}\), and use the bound on \(\nabla h\). The claimed comparison follows.
