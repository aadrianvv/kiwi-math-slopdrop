# The exact Wagner–Welzl random-hull upper envelope at prescribed halfspace depth

Research draft, 19 December 2026. For every dimension and sample size a single squeezing family of smooth laws makes the unbalanced Wagner–Welzl bound sharp. Wagner and Welzl already proved the pointwise upper inequality; the new assertion here is its sharpness at each prescribed imbalance, not their balanced maximum.

## 1. Statement and prior

For an absolutely continuous probability law \(\mu\) on \(\mathbb R^d\), put
\[
a(\mu)=\min_{u\in S^{d-1}}\mu\{x:\langle u,x\rangle>0\},
\qquad
p_N(\mu)=\Pr\{0\in\operatorname{conv}(X_1,\ldots,X_N)\},
\]
where the sample is i.i.d. The minimum exists by continuity in \(u\); hyperplanes carry zero mass, so this is also the usual halfspace depth at zero. Let \(d\ge2,\ N=d+k+1,\ k\ge0\), and put \(W_{d,N}=2^{1-N}\sum_{j=0}^k\binom{N-1}{j}\).

**Theorem.** For any \(0\le a\le1/2\),
\[
\boxed{\ 
\sup_{\mu:\,a(\mu)=a}p_N(\mu)=W_{d,N}
-(d+1)\binom{N}{d+1}
 \int_a^{1/2}(y-a)^d\{y^k+(1-y)^k\}\,dy .
\ }\tag{1}
\]
For \(0<a<1/2\) a single family of everywhere positive \(C^\infty\) densities, all of depth exactly \(a\), approaches (1) simultaneously for every fixed \(N\ge d+1\). In particular the sharp simplicial-depth envelope is
\[
2^{-d}-2(1/2-a)^{d+1}.
\]
For \(N\le d\) the probability is zero. In dimension one the analogous answer is elementary, \(1-a^N-(1-a)^N\) for \(N\ge2\).

[Wagner–Welzl (2001), Theorem 3.6 Eq. (20) and Corollary 3.7, pp. 215–217](https://link.springer.com/content/pdf/10.1007/s00454-001-0028-9.pdf#page=12) give the unbalanced bound used below and identify the unconstrained balanced maximizer. Their projection argument lifts \(\mu\) to \(\widetilde \mu=\mu\otimes\nu\) on \(\mathbb R^{d+1}\) for any absolutely continuous \(\nu\), with vertical line \(\ell=\{0\}\times\mathbb R\). For the resulting \(h\)-function \(\widetilde h\), their Eq. (20) and the Dehn–Sommerville reflection imply, with \(b(y)=\min(y,1-y)\),
\[
\widetilde h(y)\ \le\ \frac{d+1}{2}\bigl[b(y)^d-(b(y)-a)_+^d\bigr].
\tag{2}
\]
Indeed the minimizing origin halfspace lifts to a halfspace bounded by a hyperplane through \(\ell\). The identity preceding their Corollary 3.7 gives
\(p_N(\mu)=2\binom{N}{d+1}\int_0^1y^k\widetilde h(y)\,dy\).
The balanced profile \((d+1)b(y)^d/2\) gives \(W_{d,N}\), by that corollary (or Wendel's formula applied to an even law). Integrating the deficit in (2) gives the upper bound in (1). Thus no new upper inequality is required. [Wagner’s 2003 thesis, §4.1.4, Theorem 4.16](https://ti.inf.ethz.ch/ew/research/phdtheses/wagner03.pdf) likewise gives the pointwise upper bound. The related [Hayakawa–Lyons–Oberhauser (2022)](https://link.springer.com/article/10.1007/s00440-022-01186-1) develop bounds in terms of Tukey depth and the complementary high-sample inclusion problem. [Mendroš–Nagy (2025)](https://doi.org/10.1016/j.jmva.2024.105375) study bivariate simplicial depth and [their \(k\)-hull paper](https://doi.org/10.1007/s00362-025-01709-7) studies the bivariate family of hull depths. The sharpness proved here is for prescribed depth in every \(d\) and for all sample sizes.

## 2. A single asymptotically extremizing family

Set \(\epsilon=1-2a\). Let \(A\) be a standard Gaussian in \(\mathbb R^d\), \(Y\) an independent standard Gaussian in \(\mathbb R^{d-1}\), and \(H\) an independent positive variable with a smooth density supported in \([1,2]\). Use
\[
 \mu_\eta=(1-\epsilon)\mathcal L(A)+\epsilon\mathcal L(Y,\eta H),
 \qquad \eta>0.
 \tag{3}
\]
Every origin halfspace receives at least \((1-\epsilon)/2\) from the Gaussian component, and the lower vertical halfspace receives exactly this amount, so the depth is \(a\) for all \(\eta\). At the endpoints an even density realizes \(a=1/2\), and depth zero means all points lie on one side of a fixed hyperplane, giving zero absorption. We treat interior \(a\) below.

For comparison, replace each squeezed draw by \((Y,\eta \sigma H)\) with an independent fair sign \(\sigma\), retaining every Gaussian draw. Conditional on any fixed allocation of \(m\) squeezed and \(r=N-m\) Gaussian draws, the reference absorption probability is \(W_{d,N}\). The Wendel sign count applies also to nonidentically distributed independent even draws: conditional on an unoriented representative from each draw, the orientations are independent uniform signs, and the number of separating sign patterns is the general-position central hyperplane arrangement count. Both types are absolutely continuous for \(\eta>0\).

Write \(W_{d,m}=0\) for \(m\le d\), and for greater \(m\) use the same Wendel formula with \(N=m\). We show that the conditional difference between reference and actual probabilities in the limit \(\eta\downarrow0\) is
\[
2^{-r}W_{d,m}.\tag{4}
\]
For \(r=0\) the actual sample lies in the upper halfspace and the identity is immediate. Suppose \(r>0\) and put \(E=\{0\in\operatorname{conv}(Y_1,\ldots,Y_m)\}\), interpreted as false for the empty sample. By general position, on \(E\) zero is an interior point of this convex hull in \(\mathbb R^{d-1}\).

On \(E^c\), zero is almost surely not on the boundary of the limiting hull at \(\eta=0\). The limiting hull is full dimensional: if \(m\ge d\), \(d\) equatorial points span their hyperplane affinely and one Gaussian point leaves it, and if \(m<d\), general position of the \(m\) equatorial points and then independent Gaussian draws suffices. A boundary containment would have a positive convex representation within a supporting hyperplane using at most \(d\) sample points. The all-equatorial option contradicts \(E^c\); every other such tuple is linearly independent almost surely, since its at most \(d-1\) equatorial members are linearly independent and the remaining vectors are full-dimensional with independent densities. Consequently the two absorption decisions agree for all sufficiently small \(\eta\) almost surely on \(E^c\), by interior/exterior stability of a point relative to a finite hull. On \(E\), if the Gaussian heights have both signs, zero is interior to the limiting hull: a supporting linear functional could not have a nonzero horizontal part, because the projected squeezed hull contains a ball about zero, and could not be vertical, because of the two signs. Again the decisions agree eventually.

It remains to examine \(E\) with all \(r\) Gaussian heights of the same sign. For the reference sample write \(h_i=\sigma_i H_i\), and let \(h_-,h_+\) be the minimum and maximum of \(\sum_i\lambda_i h_i\) over
\[
\Lambda=\{\lambda\ge0:\ \sum_i\lambda_i=1,\ \sum_i\lambda_iY_i=0\}.
\]
Neither extremum is zero almost surely. Conditional on the projections and the signs, there are finitely many vertices of the fixed coefficient polytope, and their height functionals are nonzero linear combinations of independent continuous variables.

With all Gaussian heights positive, absorption for small enough \(\eta\) is equivalent to \(h_-<0\). To see sufficiency, take a negative minimizing convex combination and blend it slightly with strictly positive feasible coefficients. Such coefficients exist: for each \(Y_i\), the ball about zero in the projected hull supplies a convex representation of zero assigning positive weight to \(Y_i\); average these finitely many representations. The affine map \(\lambda\mapsto\sum_i\lambda_iY_i\) on \(\sum\lambda_i=1\) has surjective linear part. Thus the positive coefficients can be continuously adjusted to give small prescribed projected targets, while their height remains negative near horizontal zero. Use one Gaussian point \((V,H^+)\) with weight \(t\), and adjust the squeezed projection to \(-tV/(1-t)\). The total height is negative at \(t=0\) and positive at \(t=C\eta\) for a sufficiently large, fixed sample-dependent \(C\), so it crosses zero. For necessity, any convex combination giving zero must give total Gaussian weight \(O(\eta)\), by the strictly positive minimum of its Gaussian heights and boundedness of the squeezed scaled heights. If such combinations existed along \(\eta\downarrow0\), the normalized squeezed coefficients would have a subsequential limit in \(\Lambda\) of nonpositive height. This contradicts \(h_->0\). With all Gaussian heights negative the analogous success condition is \(h_+>0\). For the actual law all squeezed heights are positive, so these two cases give respectively failure and success.

The all-positive and all-negative Gaussian events each have probability \(2^{-r}\), independent of the squeezed sample. The net probability difference is therefore \(2^{-r}\Pr(E,\ h_-<0<h_+)\). The event in that probability is, up to null events, precisely absorption by the unscaled independent even vectors \((Y_i,\sigma_i H_i)\): it says that the vertical slice at projected zero is nonempty and contains height zero. Wendel gives \(W_{d,m}\), including the vacuous zero for \(m\le d\). All the underlying indicators are bounded, so the above almost-sure decisions justify passing to the limit. This proves (4).

## 3. Summing the deficit and the \(h\)-profile consequence

Let \(M\sim\operatorname{Bin}(N,\epsilon)\) be the squeezed count. By (4) the limiting deficit from \(W_{d,N}\) is
\[
2^{1-N}\sum_{m=d+1}^N \binom Nm\epsilon^m(1-\epsilon)^{N-m}
    \sum_{\ell=d}^{m-1}\binom{m-1}{\ell}.\tag{5}
\]
To identify it with (1), put \(t=2(y-a)\) in the upper-bound deficit, which becomes
\[
 (d+1)\binom N{d+1}2^{-N}\int_0^\epsilon
        t^d\{(1-\epsilon+t)^k+(1-\epsilon+2\epsilon-t)^k\}\,dt .
\]
Expand the powers and set \(m=d+1+j\) in the term of degree \(j\) in \(t\) or \(2\epsilon-t\). After extracting \(2^{-N}\binom Nm\epsilon^m(1-\epsilon)^{N-m}\), the two coefficients are respectively
\[
 (d+1)\binom m{d+1}\int_0^1u^{m-1}du=\binom{m-1}d,\qquad
 (d+1)\binom m{d+1}\int_0^1u^d(2-u)^jdu=\sum_{\ell=d+1}^m\binom m\ell .
\]
The second equality is the incomplete beta identity at \(1/2\) after \(u=2v\) (differentiate the binomial tail to verify it). Pascal's identity makes their sum \(2\sum_{\ell=d}^{m-1}\binom{m-1}\ell\), proving (5) equals the integral deficit. Formula (3) does not depend on \(N\), so it supplies simultaneous sharpness for every fixed sample size.

In fact the \(h\)-function upper profile in (2) is sharp as an entire \(L^1(0,1)\) function, for the same lifts of (3): it dominates the actual profiles pointwise almost everywhere and their integrals converge to its integral by the \(k=0\) case. This is a sharpness-in-limit statement, not an assertion that the supremum is attained by an absolutely continuous law at intermediate depths.
