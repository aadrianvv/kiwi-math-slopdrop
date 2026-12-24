# The symmetric slicing bound for polar zonoids

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r484.md). This is not peer review or formal verification.

 The finite rational replay [check_caps.py](check_caps.py) is part of the proof.

## 1. Statement and scope

For a convex body \(K\subset\mathbb R^n\), write
\[
 L_K=\frac{(\det\operatorname{Cov}Y)^{1/(2n)}}{|K|^{1/n}},
                   \qquad Y\sim\mathrm{Unif}(K).
\]
Suppose \(K=-K\) and its norm has the representation
\[
 N(x)=\|x\|_K=\int_{S^{n-1}}|x\cdot v|\,d\nu(v)                      \tag{1}
\]
with \(\nu\) a finite positive measure. Equivalently \(K^\circ\) is a zonoid centered at zero; (1) is its support function. This is exactly the class of unit balls of real finite-dimensional subspaces of \(L^1\).

**Theorem.** Every such \(K\) satisfies
\[
                         L_K\le 1/\sqrt{12},
\]
strictly if \(n\ge3\). Equality holds just for intervals and planar parallelograms. In particular the same statements hold for subspaces of \(L^p,\ 1\le p\le2\).

This verifies the bound conjectured for all centrally symmetric convex bodies ([Kipp, (1.2)](https://arxiv.org/pdf/2407.01353#page=2)) in the class (1). It does **not** identify the optimal bound within that class in each dimension, solve the unrestricted problem, or treat arbitrary zonoids in place of their polars. For absolute-constant estimates and the spherical mean-norm method see [Milman, Theorem 1 and the discussion of earlier results of Ball and Junge](https://arxiv.org/pdf/math/0512207#page=4). The large-dimension argument below uses elementary sharp constants in the mean-norm estimate. In the remaining dimensions we need more than that estimate: the negative moments forced by isotropy are incompatible with the distribution constraints for a spherical support function.

The interval case is immediate. In the plane the centrally symmetric bound follows from [Meckes, Corollary 2.10](https://arxiv.org/pdf/math/0305411#page=5), with the equality case as in [Saroglou, §3](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/characterizations-of-extremals-for-some-functionals-on-convex-bodies/E4A1908B28E5B5FA2616CC5B533C8FE7). Indeed for independent uniform \(Y,Y'\) in a planar origin-symmetric body, \(\mathbb E\det(Y,Y')^2=2\det\operatorname{Cov}Y\), so the area-squared moment of the triangle with those points and zero, normalized by squared body area, is \(L_K^4/2\).

For the subspace assertion, (1) gives an isometric embedding, and conversely a basis of a subspace of \(L^1\) gives a measurable vector \(v(t)\) of its basis functions, integrated against the underlying measure; normalize this vector and absorb its length in the measure. We also recall the standard stable embedding argument. For \(1<p<2,\ s=p/2\), take \(S\) the sum of points of a Poisson process on the positive half-line of intensity \(su^{-1-s}du/\Gamma(1-s)\). It is finite almost surely by integrating \(1\wedge u\), and the Poisson formula and integration by parts give \(\mathbb E e^{-tS}=e^{-t^s}\). Moreover \(\mathbb E\sqrt S<\infty\) by integrating \((1-e^{-t^s})t^{-3/2}\). Thus for independent standard normal \(G\), the integrable \(\sqrt{2S}G\) has characteristic function \(e^{-|t|^p}\); for \(p=2\) take \(S=1\). Linear combinations of independent copies therefore have first absolute moment proportional to the \(\ell_p\) norm of the coefficients. This proves (1) for norms from finite sums of \(p\)-th powers of absolute linear forms. In general normalize the vector of basis functions as above with its length to the power \(p\) in the measure, then approximate this finite sphere measure by atomic measures. The approximating norms converge uniformly on the sphere. Their representing measures for (1) have bounded masses by integration of (1) over the sphere, so passage to a weakly convergent subsequence suffices.

## 2. Four scalar constraints

Let \(n\ge3\). Normalize by a linear map so that \(X\) with density proportional to \(e^{-N}\) has covariance \(I\); both \(L_K\) and the property (1) are invariant under nonsingular linear changes. Integration in dilates of \(K\) gives
\[
             \mathbb E N(X)=n,\qquad
             \operatorname{Cov}Y=\frac{I}{(n+1)(n+2)}.
\]
Indeed \(N(X)\) is gamma of shape \(n\) and rate one, or use the layer cake \(e^{-N(x)}=\int_0^\infty e^{-t}1_{tK}(x)\,dt\), giving the second identity.

For any unit \(v\), the survival function \(H(t)=\Pr(|X\cdot v|\ge t)\) on \(t\ge0\) is log-concave by symmetry and Prékopa applied to the one-sided tail. Thus \(H(x+y)\le H(x)H(y)\) for \(x,y\ge0\). Double integration gives \(1/2\le(\mathbb E|X\cdot v|)^2\). By (1), \(\nu(S^{n-1})\le\sqrt2\,n\). Conversely, translating the positive half-space by \(tv\) and using the triangle inequality gives \(H(t)\ge e^{-tN(v)}\), so \(1\ge2/N(v)^2\). Also \(Y\cdot v\) has even density nonincreasing on the positive half-line by Brunn–Minkowski, so its variance is at most \(h_K(v)^2/3\), the uniform-interval value. This lower bound on the support function puts a ball in \(K\). Consequently
\[
                  \sqrt2\le N(v)\le\sqrt{(n+1)(n+2)/3}.
\]

Write \(\kappa_n=|B_2^n|\), \(c_n=\mathbb E|\theta_1|=2\kappa_{n-1}/(n\kappa_n)\) for uniform \(\theta\) on \(S^{n-1}\), and
\[
 \begin{split}
 A&=\kappa_n^{1/n}\sqrt{(n+1)(n+2)/12},\qquad Q=N(\theta)/A,\\
 a&=\sqrt2/A,\quad b_* =2/\kappa_n^{1/n},\quad
 m=m_n=\sqrt2\, n c_n/A,\quad k=A^2/(n+1).
 \end{split}
\]
Suppose towards contradiction that \(L_K\ge1/\sqrt{12}\). Then
\[
 a\le Q\le b_*,\quad \mathbb E Q\le m,\quad
 U:=\mathbb E Q^{-n}\le1,\quad
 \mathbb E Q^{-n-2}=k U.                                          \tag{2}
\]
Indeed the first moment uses the mass bound above; the last two follow from
\[
 |K|=\kappa_n A^{-n} U,\qquad
 \mathbb E|Y|^2=\frac n{n+2} A^{-2}\frac{\mathbb E Q^{-n-2}}U.
\]

## 3. Large dimensions

Jensen gives \(m_n\ge1\) under (2). But \(m_{13},m_{14}<1\), by direct substitution (also checked in the replay), and for \(n\ge13\)
\[
 \frac{m_{n+2}}{m_n}
 =\sqrt{\frac{(n+2)^3}{(n+1)(n+3)(n+4)}}
       \left[\kappa_n^{2/n}\frac{n+2}{2\pi}\right]^{1/(n+2)}<1.
\]
For the inequality, the Stirling lower bound
\(\Gamma(n/2+1)\ge\sqrt{\pi n}(n/(2e))^{n/2}\)
bounds the bracket by \(e(1+2/n)(\pi n)^{-1/n}\). With \(d=n+2\), the logarithm of the reciprocal of the square-root factor is
\[
 \tfrac12\sum_{j=-1,1,2}\log(1+j/d)
 \ \ge\ \frac1d-\frac{3/2+1/(4(n+1))}{d^2}.
\]
Use \(\log(1+x)\ge x-x^2/2\) for \(x\ge0\), and \(\log(1-x)\ge -x-x^2/(2(1-x))\) for \(0\le x<1\). The logarithm of the bracket divided by \(d\) is at most
\(1/d+(2-\log(\pi n))/(nd)\), strictly smaller since \(\log(\pi n)>7/2\).

## 4. A one-crossing constraint for the lower tail

Take \(n=3,\ldots,12\). In the finite check we may decrease \(a\) or increase \(b_*,m\) to rational endpoints, still using the first three inequalities of (2). Let \(G_n(t)\) denote normalized area of a spherical cap of angular radius \(t\) on \(S^{n-1}\), with value zero for \(t\le0\). Put \(d_n=2\) for \(n=3\), \(d_n=1\) otherwise. Denote by \(\mathfrak b\) the actual maximum of \(Q\), and take any \(b\ge\mathfrak b\). The angle
\[
                  f(\theta)=\arccos(Q(\theta)/b)
\]
is even and 1-Lipschitz for angular distance. Indeed \(Q\) is the support function of \(A^{-1}K^\circ\), whose points have length at most \(b\). Each function \(\arccos(z\cdot\theta/b)\) for such a point \(z\) is a distance on \(S^n\) restricted to its equator, by adding a coordinate to \(z/b\); take the infimum.

For \(0<a<r\le b\) let \(P(q)=\Pr(Q<q)\) on \([a,r]\). For any \(\gamma\in[0,\pi/2]\) set
\[
               L(q)=d_n G_n\big(\gamma-\arccos(q/b)\big).
\]
If \(n=3\), require \(L(r)\le1/2\). Then
\[
            P(q)>L(q),\quad q<y\le r
                     \quad\Longrightarrow\quad P(y)\ge L(y).     \tag{3}
\]

Here are details of the isoperimetric input. In dimensions \(n\ge4\) the classical spherical isoperimetric inequality gives the cap comparison: enlarging a set by angular distance \(h>0\) gives at least the measure of an equally enlarged cap of the original measure. Apply this to the superlevels of \(f\), since enlargement by distance strictly less than \(\arccos(q/b)-\arccos(y/b)\) is contained in the larger superlevel. If \(L(q)=0<P(q)\), start at radius zero. We record the needed improvement for even functions on \(S^2\), where \(2G_3(t)=1-\cos t\) on \(0\le t\le\pi/2\).

On the round projective plane \(\mathbb RP^2\), normalize area and perimeter by \(2\pi\). Any smooth region of normalized area \(z\le1/2\) has normalized perimeter at least
\[
                              I(z)=\sqrt{z(2-z)}.
\]
Indeed every boundary circle is two-sided, hence contractible, bounding a disk: the nontrivial loop reverses orientation, and disjoint antipodal lifts of an embedded contractible circle on \(S^2\) bound a pair of disjoint disks exchanged by the antipodal map. For disjoint boundary circles their disk sides are disjoint or nested (a curve inside a disk bounds its disk there). The outermost disks are disjoint and their exterior connected. They thus contain either the region or its complement up to boundaries. With disk areas \(z_i\), we have \(z\le\sum_i z_i\le1\). Each disk lifts isometrically in the Riemannian sense to a disk on the unit sphere, so its normalized perimeter is at least \(I(z_i)\) by spherical isoperimetry. Summing gives the claim by concavity, monotonicity on \([0,1]\) and \(I(0)=0\).

For a smooth even 1-Lipschitz \(f\), let \(z(t)=\Pr(f>-t)\). At every regular level with \(0<z(t)\le1/2\), coarea gives \(z'(t)\ge I(z(t))\). Thus \(\arccos(1-z(t))\) grows at speed at least one until half-area, by Sard's theorem and the fact that increments of a monotone function dominate the integral of its a.e. derivative. Upward jumps do not hurt. Taking \(t=-\arccos(q/b)\) proves (3) in the smooth case. For clarity about open superlevels, the same argument works for any two thresholds \(t_0<t_1\) compared against \(1-\cos((\gamma+t)_+)\) while this is at most \(1/2\) and the angle at most \(\pi/2\). Approximate a general \(f\) uniformly within \(\epsilon\) by averaging over small rotations with smooth kernel, preserving evenness and Lipschitz constant. Start the smooth comparison at \(t_0-\epsilon\) and end at \(t_1-\epsilon\). Its first area is at least \(\Pr(f>-t_0+2\epsilon)\), exceeding the comparison value for small \(\epsilon\) whenever the original inequality at \(t_0\) is strict. Its final area is at most \(\Pr(f>-t_1)\). Let \(\epsilon\downarrow0\), proving (3).

There is also an upper-tail constraint. At a maximizing direction the supporting set \(A^{-1}K^\circ\) contains a point of length \(\mathfrak b\), and its negative. Hence for \(0<q\le\beta\le\mathfrak b\),
\[
          \Pr(Q>q)\ge H(q):=2 G_n(\arccos(q/\beta)).              \tag{4}
\]

## 5. A weighted moment test

For each \(n=3,\ldots,12\) use the following \(r\), in that order:
\[
  (1050,1033,1022,1018,1014,1012,1011,1008,1004,1001)/1000 .
\]
Define
\[
\begin{aligned}
 c&=\frac{n+2}{n r^2},\qquad
 \lambda=\frac{2(n+2)}{(n+1)r^{n+3}},\\
 W(q)&=q-r+\frac{r^{n+1}}n(q^{-n}-r^{-n}),\\
 V(q)&=q^{-n-2}-r^{-n-2}-c(q^{-n}-r^{-n}),\qquad
 F(q)=V(q)-\lambda W(q).
\end{aligned}
\]
The function \(W\) decreases to zero at \(r\) then increases. The quotient \(V'/W'\), continued through \(r\), is decreasing:
\[
 \frac{V'(q)}{W'(q)}
   =(n+2)r^{-n-3}\frac{1-x^{-2}}{x^{n+1}-1},\qquad x=q/r.
\]
This is a constant times a secant slope from \(1\) for the strictly concave function \(z\mapsto1-z^{-2/(n+1)}\). Its value at \(q=r\) is \(\lambda\). Hence \(F\) is decreasing on the entire positive axis, with \(F(r)=0\). On the left of \(r\), \(F'/W'\) is positive and decreasing.

By (2),
\[
 \mathbb E W(Q)\le B:=W(1)+m-1,\qquad
 \mathbb E F(Q)\ge T:=F(1)+k-1-\lambda(m-1).                       \tag{5}
\]
Indeed the difference between the second left-hand side and \(T\) is
\[
 (k-c-\lambda r^{n+1}/n)(U-1)+\lambda(m-\mathbb E Q).
\]
The first coefficient is negative for all the parameters used (checked in the replay).

Partition \([r,b_*]\) into 64 equal cells \([\beta,b]\). Associate \(\mathfrak b\) to a cell containing it, using the first cell also if \(\mathfrak b<r\). In that first cell the following upper-tail integrals are zero; otherwise (4) is applicable. Put
\[
 W_H=\int_r^\beta W'H,\quad F_H=\int_r^\beta(-F')H,\qquad
 W_L=\int_a^r(-W')L,\quad F_L=\int_a^r(-F')L
\]
and define \(W_P,F_P\) analogously with \(P\) in place of \(L\).
By layer cake and (4)–(5),
\[
                       W_P+W_H\le B,\qquad F_P-F_H\ge T.           \tag{6}
\]

The finite check below establishes, on **each** cell, either \(W_H>B\), or the existence of \(C\in[0,b]\) for which \(\gamma=\arccos(C/b)\) satisfies the requirements in §4 and
\[
                        W_L+W_H\ge B,\qquad F_L-F_H<T.             \tag{7}
\]
Neither is possible. Indeed (7) gives \(W_P\le W_L\). By (3) the difference \(P-L\) can change sign only from nonpositive to nonnegative. Thus \(F_P\le F_L\) as well: weight \((-W')(P-L)\) by the positive decreasing function \(F'/W'\) on \([a,r)\) and compare with its constant value at the crossing. If there is no crossing, either \(P\le L\) directly or \(P\ge L\) with equality a.e. by the \(W\) comparison. In all cases (7) contradicts (6).

## 6. Exact finite check

Run `python3 check_caps.py` with Python 3.8 or newer, standard library only. This is interval verification of the inequalities in §5, not sampling possible norm values.

* Use \(\kappa_0=1,\ \kappa_1=2,\ \kappa_i=2\pi\kappa_{i-2}/i\), with a bracket of length \(10^{-26}\) for \(\pi\) verified by Machin's formula. The quantities \(a,b_*,m,k\) are bounded by integer root comparisons on
\[
 a^{2n}=\frac{(24/((n+1)(n+2)))^n}{\kappa_n^2},\qquad
 b_*^n=2^n/\kappa_n,\qquad
 m^{2n}=\frac{(96\kappa_{n-1}^2/((n+1)(n+2)))^n}{\kappa_n^{2n+2}},
 \qquad k^n=\left(\frac{n+2}{12}\right)^n\kappa_n^2 .
\]
Decrease \(a\), increase \(b_*,m\), and use a lower bound for \(k\) in \(T\), an upper bound for the coefficient sign in (5). The first two roundings are to a \(10^{-8}\) grid; for the others the grid denominator is \(S=10^8\cdot256\cdot64\). We keep the same notation for the relaxed endpoints. The extra interval below the true \(a\) causes no issue: \(P=0\) there.

* Divide \([a,r]\) and \([r,\beta]\) each into 256 equal intervals. On the low grid use the left endpoint of \(L\) for lower bounds on \(W_L\), the right for upper bounds on \(F_L\). On the high grid use the right endpoint of the decreasing \(H\) for lower bounds on **both** high integrals. The nonnegative weights are increments or drops of \(W,F\), evaluated exactly as rationals and rounded in the corresponding direction on a grid of denominator \(D=2^{64}\); all cap masses use that denominator too. Thus products and final comparisons use denominator \(D^2\). Bisection just finds a candidate \(C\) on the grid of denominator \(S\); only the checked final inequalities matter.

* For \(H(q)\) use cosine \(q/\beta\). For \(L(q)\) the mass is zero when \(q\le C\); otherwise the cosine used is
\[
                   \frac{Cq+\sqrt{(b^2-q^2)(b^2-C^2)}}{b^2}.
\]
With coordinates scaled by \(S\) the formula is unchanged. The floor of \(D\) times this cosine is exact by taking the integer square root after multiplying the radicand by \(D^2\), adding the integral term, and using integer division. Enlarge the cosine for a lower mass bound, decrease it for an upper bound.

* For a rational cosine \(z\in[0,1]\), write \(u=1-z,\ p=(n-3)/2\). Integrating the spherical first-coordinate density gives
\[
 G_n(\arccos z)=
 \frac{(n-1)\kappa_{n-1}}{n\kappa_n}\,
 2^p u^{p+1}
 \sum_{j\ge0}\binom pj\frac{(-u/2)^j}{1+p+j}.
\]
For odd \(n\) the series is finite. Otherwise stop at \(j=36\): the omitted tail in the sum has absolute value at most \(2^{-36}\), since \(|\binom p{36}|\le1\) (checked) and the subsequent coefficient magnitudes decrease. The script rounds each coefficient of \(u^j\) down at denominator \(D\) and uses Horner with downward rounding. The total downward error for the polynomial is at most two units per term since \(0\le u\le1\). Add both tails of the interval error as appropriate. The prefactor involving \(u\) is the square root of \(2^{n-3}u^{n-1}\), evaluated by integer square root in the same scale. All factors are nonnegative, justifying clipping lower bounds at zero.

The replay gives, by dimension, the numbers of cells excluded by \(W_H>B\), then by (7), and the least certified slack \(10^6(T+F_H-F_L)\) rounded down among the latter cells:

```
 3    0   64     1252
 4    0   64     1200
 5    0   64     7093
 6    0   64    13442
 7    0   64    22362
 8    0   64    36417
 9    0   64    58900
10    7   57    97427
11   16   48   154685
12   32   32   218751
```

This excludes all 640 cells and completes the proof.
