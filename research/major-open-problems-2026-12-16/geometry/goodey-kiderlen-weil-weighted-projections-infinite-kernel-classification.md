# Exactly two infinite-kernel exceptions for weighted spherical projection means

Consider the Goodey–Kiderlen–Weil mean lift/projection operator \(\pi^{(k)}_{\infty,j}\) for \(d\ge3,\ 2\le k\le d-1,\ j>-k\). Equivalently, ignore its positive normalization constant and use the spherical convolution kernel
\[
 F_{k,s}(t)=\mathbf 1_{t>0}\,t^s(1-t^2)^{-b},\qquad s=k+j-1>-1,\quad b=(k-1)/2 .
\]
This is their literal kernel in [Theorem 6.4 and (6.6)](https://pure.au.dk/ws/files/34827990/imf_thiele_2007_11.pdf#page=27). The operator has only finitely many zero harmonic degrees except in exactly these two cases:

| Parameters | Exactly the zero degrees |
|---|---|
| \(d=2k-1,\ j=\tfrac12-k\) | \(n\equiv2,3\pmod4\) |
| \(d=4,\ k=2,\ j=-1\) | \(n\equiv3\pmod4\) |

Thus all other parameters have a finite-dimensional kernel, without asserting injectivity at each of them. The zeros in the displayed cases are infinite-dimensional even for smooth or analytic test functions, and they yield distinct smooth positively curved support functions with identical weighted data by small harmonic perturbations of a ball. This is a companion to [the unweighted projection mean](goodey-kiderlen-projection-means-finite-kernel-sharp-stability.md), with different exceptional parameter sets.

**Priority and literal scope.** The [2011 Goodey–Kiderlen–Weil article](https://doi.org/10.1515/ADVGEOM.2010.037), available in its [university-hosted author version](https://data.math.au.dk/publications/thiele/2007/imf-thiele-2007-11.pdf), already gives the integral multiplier formula in Theorem 8.1(b), and explicitly discusses that these weighted operators can fail to be injective. The two infinite-kernel scopes above are stated here for \(\pi^{(k)}_{\infty,j}\), not for \(\pi^{(k)}_{m,j}\) with finite \(m\), nor for the unweighted \(j=1\) operator. The author-draft positivity sentence immediately after (8.8) [printed p. 38](https://pure.au.dk/ws/files/34827990/imf_thiele_2007_11.pdf#page=42) asserts positivity for \(k\ge d/2\) and \(-k<j<\infty\); the explicit \(d=4,k=2,j=-1\) computation below is a counterexample to that literal sentence. This is not a claim about a correction in the inaccessible final typesetting, and does not by itself refute their two-operator Proposition 8.3.

## 1. The general transition and its only candidates

Put \(\alpha=(d-3)/2\) and normalize the zonal polynomial \(P_n^d(1)=1\). Work with the integral multiplier
\[
 a_n=\int_0^1t^s(1-t^2)^{\alpha-b}P_n^d(t)\,dt.
\]
The two explicit model coefficients (2)–(4) in the unweighted companion are valid for real \(s>-1\). Subtracting finitely many terms of the expansions at \(t=1\) and \(t=0\) separates the models exactly as there: the first family is the Taylor coefficients of \((1-v)^s(2-v)^{-b}\) times \(v^{-b}\) with \(v=1-t\), the second is \(t_+^s\) times the even Taylor expansion of \((1-t^2)^{-b}\). Each family is smooth at the other singularity, and the remaining kernel can be made \(C^{2H}\) on \([-1,1]\) for any desired \(H\). Repeated spherical Laplacian integration by parts bounds its multiplier by \(O(n^{-2H})\). Thus the leading pole order is \(d-k\) and the leading interface order is \(s+d/2\):
\[
 a_n=A n^{-(d-k)}(1+O(n^{-1}))
   + B_s\sin\frac{\pi(n-s)}2 \,n^{-(s+d/2)}(1+O(n^{-1})),
 \tag{1}
\]
where
\[
 A=2^{d-k-1}\frac{\Gamma((d-1)/2)\Gamma((d-k)/2)}{\Gamma((k-1)/2)},\qquad
 B_s=2^{d/2-1}\frac{\Gamma((d-1)/2)\Gamma(s+1)}{\sqrt\pi} .
\]
In each residue class where the sine is zero, all interface Taylor terms have zero coefficient for large enough \(n\); then the first term alone, with its own relative error, is the asymptotic. In the other residue classes each displayed term has its own relative error, by (2), (4) and the lower orders of the respective further Taylor terms. In particular different powers cannot cancel infinitely often.

A possibly cancelling transition therefore has \(s=d/2-k\). Such \(s>-1\) is either \(-1/2\) or at least zero. On the transition,
\[
 \frac{B_s}{A}
 =2^{-s}\frac{\Gamma(s+1)\Gamma((k-1)/2)}
                   {\sqrt\pi\,\Gamma(k/2+s)} .
\]
For \(s\ge0\), the gamma ratio in \(k\) is decreasing: it is the beta integral with first argument \((k-1)/2\) and second argument \(s+1/2\), divided by a fixed gamma factor. Its maximum at \(k=2\) gives \(B_s/A\le2^{-s}\). Thus the pole strictly dominates unless \(s=0,k=2\), the \(d=4\) case in the table. For \(s=-1/2\), necessarily \(d=2k-1\), \(B_s/A=\sqrt2\), and the sine equals \(+1/\sqrt2\) for \(n=0,1\pmod4\) and \(-1/\sqrt2\) for \(n=2,3\pmod4\). We next determine these cancellations exactly.

## 2. Exact degrees in the two exceptions

For \(d=4,k=2,s=0\) the integration weight in \(a_n\) is identically one. Here \(P_n^4(t)=U_n(t)/(n+1)\) and the first-kind Chebyshev polynomial satisfies \(T'_{n+1}=(n+1)U_n\). Thus
\[
 a_n=\frac{1-\cos((n+1)\pi/2)}{(n+1)^2},
\]
which vanishes precisely on \(n=3\pmod4\).

Now take \(d=2k-1,s=-1/2\), and write \(n=2r+p,\ p=0,1\), \(\lambda=(d-2)/2\), \(c=p/2+1/4>0\). The standard Gegenbauer polynomial formula is
\[
 P_{2r+p}^d(t)=C(-1)^r t^p
 {}_2F_1(-r,r+\lambda+p;p+\tfrac12;t^2),\qquad C>0 .
\]
After \(x=t^2\), integration against \(t^s(1-t^2)^{(d-k-2)/2}dt\) introduces the beta moment ratio \((c)_i/(D)_i\), with \(D=(k+p-\tfrac12)/2\). Hence \(a_n\) is a positive constant times
\[
 (-1)^r{}_3F_2(-r,r+\lambda+p,c;\,2c,D;\,1).
\]
Exchange the denominator parameters. Since \(D=(\lambda+p+1)/2\), this terminating sum is the expectation, under \(X\sim\operatorname{Beta}(c,c)\), of the symmetric Jacobi polynomial
\[
 {}_2F_1(-r,r+\lambda+p;D;X)
 =\frac{P_r^{(\eta,\eta)}(1-2X)}{P_r^{(\eta,\eta)}(1)},
 \qquad \eta=(\lambda+p-1)/2 .
\]
Its expectation is zero for odd \(r\). For even \(r=2q\), let \(\nu=\eta+1/2=(\lambda+p)/2>0\). With \(Y=1-2X\), the Gegenbauer even-power identity gives, up to a positive constant, this expectation as
\[
 (-1)^q\,{}_2F_1(-q,q+\nu;c+1/2;1)
 =\frac{(\nu-c+1/2)_q}{(c+1/2)_q}
 =\frac{((k-1)/2)_q}{(c+1/2)_q}>0 .
\]
The first step uses \(\mathbb EY^{2i}=(1/2)_i/(c+1/2)_i\), which cancels the denominator \(1/2\) in the even Gegenbauer polynomial; the equality is terminating Chu–Vandermonde. The prefactor \((-1)^r\) is positive when \(r\) is even. This proves precisely the first row of the table.

## 3. Interpretation of the finite-kernel part

The multiplier identity determines the kernel on \(L^2\) and on finite signed measures: vanishing data mean that the coefficients at all nonzero multipliers vanish, and harmonic polynomials are dense in the continuous sphere functions. When only finitely many multipliers vanish, such a measure is consequently a finite harmonic polynomial times spherical measure. In finite-defect cases the argument for singular mean-radius inputs in the unweighted companion applies unchanged, since \(a_0,a_1>0\) by the defining integral. A polytope is then unique among all convex inputs from these weighted data. No claim is made here about input polytopes at the two infinite-defect parameter sets.

For fixed \(d,k,n\) the normalized integral, after factoring out the beta moment of \(t^{n\bmod2}\), is a rational function in \(s\), with nonzero numerator because its normalized limit at \(s\to+\infty\) is \(P_n^d(1)=1\). Hence for fixed \(d,k\) there are only countably many noninjective weights \(j\). This last observation does not identify their individual finite defects. The restriction \(k\ge2\) is essential: for \(k=1\) the pole is absent and the single interface model is the classical half-power cosine kernel, with the distinct zeros read directly from (3) of the companion.
