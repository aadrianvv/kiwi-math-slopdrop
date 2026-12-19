# An isotropic disk counterexample to the Heveling–Reitzner estimator comparison

19 December 2026. Companion to [the cube and ellipsoid counterexamples](heveling-reitzner-voronoi-volume-estimator-variance-counterexamples.md), not a separate problem. Independent check requested.

There is a stationary isotropic planar hard-core point process of bounded covering radius and a sequence of arbitrarily high intensities of its dilates for which normalized point counting has strictly smaller variance than Voronoi volume estimation of the **unit disk**. The difference is at least \(c R^{-3}\) along the sequence of scales \(X/R\). The isotropic process below is a globally rotated mixture and is not asserted to be ergodic under translations. The translation-ergodic assertions in the companion do not need this mixture.

## 1. Fourier signs for an alternating-row process

Use planar rows at heights \(bj\), with \(b=3/5\). On even rows the horizontal period-1 motif is \(\{\pm a/2\}\) with \(a=1/100\), and on odd rows it is \(\{\pm1/4\}\). Translate by a uniform phase of the period lattice \(\operatorname{diag}(1,2b)\mathbb Z^2\). The two nearest possible rows between consecutive rows are those bounding the strip: one has a site of distance at most \(\sqrt{b^2/4+1/4}<b\), whereas all other rows have vertical distance at least \(b\). As in the companion, the boundary graph between adjacent row groups is
\[
 b(j+1/2)+(D_{j+1}(x)^2-D_j(x)^2)/(2b).
\]
It lies between them because \(|D_{j+1}^2-D_j^2|\le1/4<b^2\). The difference of the mean horizontal distance squares on the even and odd rows is \((a-1/2)^2/4=2401/40000\). Therefore the row mass in one horizontal period is \(b(1-\delta)\) on each even row and \(b(1+\delta)\) on each odd row, for \(\delta=2401/14400\). Reflection about the vertical axis interchanges the sites in each motif, so each has exactly half of its row mass. The normalized count mass per site is \(b/2\).

The dual frequencies are \((k,\ell/(2b))\), \(k,\ell\in\mathbb Z\). Write \(A_k=\cos(\pi ka)\) and \(B_k=\cos(\pi k/2)\). The count and Voronoi Fourier coefficients in the normalization of (3) in the companion are
\[
 c_C=\tfrac12(A_k+(-1)^\ell B_k),\qquad
 c_V=\tfrac12((1-\delta)A_k+(1+\delta)(-1)^\ell B_k).
\]
The squared difference therefore has the useful sign rule
\[
 g_{k,\ell}=|c_V|^2-|c_C|^2
       =\tfrac{\delta}{2}(B_k^2-A_k^2)
        +\tfrac{\delta^2}{4}\big((-1)^\ell B_k-A_k\big)^2.
\tag{1}
\]
It is nonnegative for even \(k\) because \(B_k^2=1\), and for odd \(k\) equals \(-c A_k^2\) with \(c=\delta/2-\delta^2/4>0\). At \(k=0,\ell=\pm1\), it equals \(\delta^2\).

## 2. A positive limiting phase and rigorous bounds

For \((k,\ell)\ne(0,0)\), set \(q_{k,\ell}=k^2+25\ell^2/36\). The disk Fourier–Bessel formula is \(\widehat{\mathbf1_{B^2}}(\xi)=J_1(2\pi|\xi|)/|\xi|\). The [large-argument expansion](https://dlmf.nist.gov/10.17#i) is uniform for our arguments \(R\sqrt q\to\infty\), since the minimum nonzero \(\sqrt q\) is \(5/6\). In the variance difference (3) for the fixed unit disk, it gives
\[
 \operatorname{Var}(\widehat V_{\rm Vor})-\operatorname{Var}(\widehat V_{\rm count})
 =\frac{R^{-3}}{\pi^2}F(R)+O(R^{-4}),\qquad
 F(R)=\sum_{(k,\ell)\ne(0,0)}
 \frac{g_{k,\ell}}{q_{k,\ell}^{3/2}}
 \cos^2\!\left(2\pi R\sqrt{q_{k,\ell}}-\tfrac{3\pi}4\right).
\tag{2}
\]
Indeed the error in each squared transform is \(O(R^{-4}q^{-2})\); this sums absolutely, and the leading series converges uniformly and absolutely in \(R\).

At the phase seed \(R_0=13/8\), the two modes \(k=0,\ell=\pm1\) alone contribute \(16b^3\delta^2\cos^2(\pi/24)>94/1000\), since \(\cos^2 x\ge1-x^2\) and \(\pi<22/7\). Discard all other positive contributions. To bound the magnitude from negative modes, replace \(A_k^2\) by 1. For the odd horizontal indices \(|k|\ge9\), sum over \(\ell\) using
\[
 \sum_{\ell\in\mathbb Z} q_{k,\ell}^{-3/2}\le |k|^{-3}+\frac{12}{5}|k|^{-2}.
\]
This follows from the value at zero and the integral on each half-line. The odd \(k\) sum is therefore at most
\[
 2c\!\left[9^{-3}+(4\cdot9^2)^{-1}
           +\tfrac{12}{5}\big(9^{-2}+(2\cdot9)^{-1}\big)\right]<26/1000,
\]
by bounding each positive odd-index tail by its first term plus a step-2 integral. For \(k=\pm1,\pm3,\pm5,\pm7\) and \(|\ell|\ge11\), use \(q_{k,\ell}\ge25\ell^2/36\): the sum is at most \(16c(6/5)^3/(2\cdot10^2)<11/1000\).

For the remaining 44 nonnegative-\(\ell\), positive-odd-\(k\) entries, the following rational interval certificate bounds the sum, including multiplicity from signs, by \(51/1000\). It uses the lower rational \(s\le\sqrt q<s+10^{-6}\). Reduce \(2R_0s-3/4\) modulo 1 to \([-1/2,1/2]\), which preserves the squared cosine, and evaluate the degree 12 cosine polynomial there using \(3.141593\) for \(\pi\). The perturbation in the angle from the square root is at most \(2R_0\pi\,10^{-6}\); from the rational \(\pi\) it is at most \(0.5\cdot10^{-6}\). The next cosine Taylor term has size \(<10^{-8}\) because the evaluation argument has absolute value \(<1.58\). Their sum is \(<1/50000\); adding this to the absolute polynomial value gives an upper bound on the absolute cosine. The denominator \(q s\) is a lower bound for \(q^{3/2}\).

```python
from fractions import Fraction as Q
from math import isqrt, factorial
D = 10**6
b, delta = Q(3,5), Q(2401,14400)
c = delta/2-delta**2/4
U = Q(0)
for k in (1,3,5,7):
    for l in range(11):
        N = 36*k*k+25*l*l
        q = Q(N,36)
        s = Q(isqrt(N*D**2)//6,D)
        t = Q(13,4)*s-Q(3,4)
        t -= (t+Q(1,2))//1
        x = Q(3141593,D)*t
        p = sum(Q((-1)**j,factorial(2*j))*x**(2*j) for j in range(7))
        U += (2 if l == 0 else 4) * c * (abs(p)+Q(1,50000))**2/(q*s)
assert U < Q(51,1000)
assert 16*b**3*delta**2*(1-Q(22,7)**2/24**2) > Q(94,1000)
assert 16*c*Q(6,5)**3/(2*10**2) < Q(11,1000)
assert 2*c*(Q(1,9**3)+Q(1,4*9**2)+Q(12,5)*(Q(1,9**2)+Q(1,2*9))) < Q(26,1000)
```

Consequently \(F(R_0)> (94-51-26-11)/1000=6/1000\).

## 3. Recurrence, fixed disk and isotropy

Enumerate the positive frequency norms \(\sqrt{q_{k,\ell}}\). There are integers \(n_j\to\infty\) whose products with each fixed frequency approach an integer modulo 1. In detail, for the first \(j\) frequencies look at the integer orbit in their compact torus; two arbitrarily far-separated indices of a convergent subsequence have phase difference within \(1/j\) in all coordinates. Take such a difference \(n_j\ge j\), increasing if desired. Set \(R_j=R_0+n_j\). The fixed finite-mode phases then converge to those at \(R_0\), and the absolutely summable uniform tail of (2) proves \(F(R_j)\to F(R_0)>0\). As the \(O(R_j^{-4})\) error is smaller order, the variance difference is at least \(c_0 R_j^{-3}\) for all sufficiently large \(j\). This is in the fixed unit disk for the scaled process, whose intensity is \((2/b)R_j^2\).

Finally apply an independent uniform global orthogonal transformation to the randomly translated pattern, before scaling. The result is stationary and isotropic, with the same deterministic intensity, hard core, and covering bound. Both estimates on the centered unit disk are unchanged under each global orthogonal transformation, so the exact comparison transfers without any conditional intensity or mixture error.
