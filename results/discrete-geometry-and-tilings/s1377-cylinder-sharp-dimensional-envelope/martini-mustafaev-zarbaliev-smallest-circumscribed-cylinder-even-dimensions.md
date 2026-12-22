# Smallest circumscribed cylinders beat the ellipsoid benchmark in all sufficiently large even dimensions

**Theorem.** Let \(r\ge2\). Put \(n=2r\) and \(m=\lfloor r/2\rfloor\). For \(x\in(\mathbf R^2)^r\), write \(s_{(1)}(x)\ge\cdots\ge s_{(r)}(x)\) for its sorted Euclidean block lengths, and let \(K_{r,m}\) be the unit ball of \(g(x)=\sum_{j=1}^m s_{(j)}(x)\). The minimum circumscribed-cylinder volume relative to body volume is
\[
 {\cal C}(K_{r,m})=\frac{2r}{m}\,
     \mathbf E\left|\sum_{j=1}^{J}\cos\Theta_j\right|,                    \tag{1}
\]
where \(J\sim\operatorname{Hypergeom}(r,m,m)\) is the intersection size of two independent uniform \(m\)-subsets of \([r]\), and the \(\Theta_j\) are iid uniform angles independent of \(J\). As \(r\to\infty\),
\[
 {\cal C}(K_{r,m})=
 \frac{2r}{\sqrt{\pi r}}\left(1+\frac{1}{8r}
                             +\frac{19}{384r^2}+o(r^{-2})\right).          \tag{2}
\]
The ellipsoid ratio has the same first two terms but coefficient \(1/128=3/384\) at \(r^{-2}\). Thus every sufficiently large even dimension has counterexamples to ellipsoidal maximality, in addition to the [exact all-odd construction](martini-mustafaev-zarbaliev-smallest-circumscribed-cylinder-odd-dimensions.md). No claim is made for every small even dimension or for the unrestricted maximum.

**Scope.** This is the same maximum-of-smallest-cylinders question for centered bodies explicitly stated in the [introduction of Martini–Mustafaev–Zarbaliev, *Aequationes Mathematicae* 99 (2025)](https://link.springer.com/article/10.1007/s00010-024-01109-6), not Petty's opposite extremization. The theorem does not attribute a separate ellipsoid conjecture to those authors.

## 1. Exact reduction to the planar-block sum

For any centered \(K\), the cylinder with direction \(u\) and opposite supporting caps at \(\pm\rho_K(u)u\) has volume \(2\rho_K(u)b_K(u)\), where \(b_K\) is the brightness. The one-homogeneous extensions of \(b_K\) and \(g=1/\rho_K\) allow any nonzero vector \(u\). Cauchy's projection formula and cone measure give
\[
 \frac{2\rho_K(u)b_K(u)}{V(K)}=\frac{n\,\mathbf E_{\rm cone}|\nabla g(X)\cdot u|}{g(u)}.
\tag{3}
\]
Indeed, at almost every radial boundary point \(X\) at which \(g\) is differentiable, \(\nabla g(X)=\nu(X)/(X\cdot\nu(X))\), and cone measure is \((X\cdot\nu(X))\,dS(X)/(nV(K))\). Differentiability holds on almost every ray by Euclidean almost-everywhere differentiability of a norm and one-homogeneity.

For \(K_{r,m}\), the gradient consists of the \(m\) active blocks' unit directions and zeros on the other blocks. Distinct nonzero block lengths hold on almost every ray. Independent block rotations and permutations preserve the body's cone probability; hence the active set is uniform and conditional on that set its unit directions have product uniform law (uniqueness of the rotation-invariant measure on the product of circles). The numerator in (3) is therefore a convex symmetric function of the nonnegative block lengths of \(u\). It is nondecreasing in each: condition on the other signed terms and on the absolute cosine for this block, then average the two signs to get \(\max(|v|,|s\cos\Theta|)\). Set the \(r-m\) smaller lengths to zero; then average all permutations among the \(m\) larger lengths. Each operation preserves their sum and does not increase the numerator. Thus the exact minimum is attained with \(m\) equal positive lengths and the rest zero. Take the positive lengths to be one. Its random overlap with the gradient active set has the asserted hypergeometric law, which proves (1).

## 2. Absolute Edgeworth expansion for one deterministic block count

Let \(Z=\sqrt2\cos\Theta\), with mean zero and variance one. Its fourth and sixth moments are \(3/2,5/2\), so its fourth and sixth cumulants are \(\kappa_4=-3/2,\ \kappa_6=10\). Let \(\phi\) be its real even characteristic function. Near zero, where \(\phi>0\),
\[
 \log\phi(s)=-s^2/2+\kappa_4s^4/24-\kappa_6s^6/720+O(s^8).
\]
The law has an integrable arcsine density. In particular it is nonlattice: \(|\phi(s)|<1\) for \(s\ne0\), and \(\sup_{|s|\ge\delta}|\phi(s)|<1\) for every fixed \(\delta>0\) by the Riemann–Lebesgue lemma and continuity.

For \(j\ge1\) use the identity \(\mathbf E|Y|=(2/\pi)\int_0^\infty(1-\operatorname{Re}\mathbf E e^{itY})\,dt/t^2\), obtained by integrating the scalar cosine identity and Tonelli. Expand \(\phi(t/\sqrt j)^j\) in this integral. On \(0\le t\le j^{1/10}\) the expansion is
\[
 e^{-t^2/2}\left[
    1+\frac{\kappa_4t^4}{24j}
     +\frac{-\kappa_6t^6/720+\kappa_4^2t^8/1152}{j^2}\right],
\]
with error bounded by \(Cj^{-3}(t^8+t^{10}+t^{12})e^{-t^2/3}\). This follows by the eighth-order log remainder and Taylor's exponential bound; here \(t^4/j=o(1)\). On \(j^{1/10}\le t\le\delta\sqrt j\) the exact characteristic function is bounded by \(e^{-c t^2}\) for small fixed \(\delta\). Beyond \(\delta\sqrt j\) its contribution against \(t^{-2}\) is exponentially small by the strict bound away from one. The Gaussian approximation tails are likewise negligible. The error thus integrates to \(O(j^{-3})\) for the normalized mean. Gaussian moments in the displayed terms, after division by \(t^2\), are \(1,3,15\) times the half-Gaussian integral. Returning to unstandardized cosines gives
\[
 \mathbf E\left|\sum_{\ell=1}^{j}\cos\Theta_\ell\right|
 =\sqrt{\frac j\pi}\left(1+\frac{b}{j}+\frac{c}{j^2}+O(j^{-3})\right),
 \quad b=-\frac{\kappa_4}{24}=\frac1{16},\
 c=\frac{\kappa_6}{240}-\frac{5\kappa_4^2}{384}=\frac{19}{1536}.
\tag{4}
\]
No lattice correction occurs in (4).

## 3. Averaging over the overlap, including \(J=0\)

Put \(p=m/r=1/2+O(r^{-1})\), \(\nu=\mathbf E J=p^2 r\), and \(Y=(J-\nu)/\nu\). The hypergeometric factorial moments \(\mathbf E(J)_{\underline\ell}=(m)_{\underline\ell}^{\,2}/(r)_{\underline\ell}\) give
\[
 \mathbf E Y^2=\frac{(1-p)^2}{p^2(r-1)},\qquad
 \mathbf E(J-\nu)^3=
 \frac{m^2(r-m)^2(r-2m)^2}{r^3(r-1)(r-2)}.
\]
Thus \(\mathbf E Y^3=o(r^{-2})\). We also have \(\mathbf E Y^4=3/r^2+o(r^{-2})\). One direct derivation in the balanced case \(r=2m\) uses the sum \(W=2J-m\) of \(m\) distinct sampled signs from a population with equally many signs of each kind. The distinct-pair and distinct-quadruple products have expectations \(-1/(r-1)\) and \(3/((r-1)(r-3))\), respectively, by coefficients of \((1-z^2)^{r/2}\). Expanding \(W^4\) by repeated-index types gives
\[
 \mathbf E W^4 = 3m^2-6m^3/r+3m^4/r^2+O(r)=3r^2/16+O(r).
\]
The centered \(J\) is \(W/2\). For odd \(r=2m+1\), add one failure to a balanced population of size \(2m\). A uniform \(m\)-sample from the augmented population can be coupled to a uniform \(m\)-sample of the original population by replacing a uniformly sampled member by the extra failure with probability \(m/(2m+1)\). Hence the counts, after centering, differ by at most two, and their centered fourth moments differ by \(O(r^{3/2})\).

For these moment comparisons and the following truncation, exposing the sample draws gives a Doob martingale for the final count with increments bounded by one (the spread of the two conditional expectations after the next draw is at most one). The bounded-difference tail \(\mathbf P(|J-\nu|>t)\le2e^{-c t^2/r}\) yields \(\mathbf E |Y|^s=O_s(r^{-s/2})\) and \(\mathbf P(|Y|>1/2)\le e^{-c'r}\) for large \(r\). Off \(|Y|\le1/2\) no expansion is needed: the cosine sum is bounded by \(J\le r\), including the exact zero when \(J=0\). On the retained event \(J\asymp r\), the uniform remainder in (4) applies.

Now expand \((1+Y)^{1/2}\) through degree four, \((1+Y)^{-1/2}\) through degree two, and \((1+Y)^{-3/2}\) to order zero. The first expectation's remainder is \(O(\mathbf E|Y|^5)=O(r^{-5/2})\); after their respective \(1/\nu,1/\nu^2\) factors the other two are also \(o(r^{-2})\). Since \(\sqrt{\nu}/m=1/\sqrt r\), (4) gives
\[
 \frac{\sqrt{\pi r}}m\,\mathbf E\left|\sum_{\ell=1}^{J}\cos\Theta_\ell\right|
 =1-\frac{\mathbf E Y^2}{8}-\frac{5\mathbf E Y^4}{128}
    +\frac{b}{p^2r}\left(1+\frac{3\mathbf E Y^2}{8}\right)
    +\frac{c}{p^4 r^2}+o(r^{-2}).
\]
The coefficient of \(1/r\) is \(A(p)=[1/16-(1-p)^2/8]/p^2\), with \(A(1/2)=1/8\) and \(A'(1/2)=0\); rounding \(m\) therefore has no second-order effect. The coefficient of \(1/r^2\) is
\[
 -\frac18-\frac{15}{128}+\frac3{32}+16c=\frac{19}{384}.
\]
This proves (2). Finally the ellipsoid ratio in dimension \(2r\) is \(2r\,\Gamma(r)/(\sqrt\pi\,\Gamma(r+1/2))\), whose normalized Stirling expansion is \(1+1/(8r)+1/(128r^2)+O(r^{-3})\). The strict coefficient difference \(1/24\) proves the stated eventual comparison.
