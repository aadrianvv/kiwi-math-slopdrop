# The full section moment in high dimension

This supporting manuscript supplies the specified estimates used by the ranked proofs; it is not a separate ranked contribution.

Proposed proof, archived source of the supporting estimates. This is a companion to the [large-dimensional Problem 5 proof](FIFTH.md), hereafter **H**; its kernel and determinant arguments are dependencies on another proposed proof. We remove the section-support equation from those estimates.

## 1. Statement

Let \(K=-K\) be a convex body in \(\mathbb R^n\). Use \(\sigma\) for spherical **probability**, \(\kappa_n\) for the unit-ball volume, \(A_K(u)=|K\cap u^\perp|_{n-1}\), and \(IK\) for the intersection body of radial function \(A_K\). The functional in [Busemann–Petty (1956), Problem 2](https://doi.org/10.7146/math.scand.a-10457), divided by spherical area, is
\[
       {\cal B}(K)=|K|^{1-n}\int A_K^n\,d\sigma
                   =\frac{|IK|}{\kappa_n |K|^{n-1}}.
\]
Both this functional and the volume product of \(IK\) are invariant under invertible linear maps, by \(I(TK)=|\det T|T^{-\mathsf T}IK\).

Put \(K\) in isotropic position, meaning that \(X\) uniform on \(K\) has covariance \(I_n\), so that its isotropic constant is \(L_K=|K|^{-1/n}\). This fixes the position up to orthogonal maps. Set \(p=A_K/|K|\), \(\bar p=\int p\,d\sigma\) and \(\epsilon=\|\Delta p\|_{L^2(\sigma)}\), with \(\Delta\) the spherical Laplacian.

**Theorem.** Uniformly over all these bodies, as \(n\to\infty\),
\[
 \boxed{\displaystyle
    {\cal B}(K)=(\sqrt{2\pi}\,L_K)^{-n}
      \exp\!\left(-\frac34+\frac{3\,{\rm Var}(|X|^2)}{8n}\right)
         \left(1+O(n^{-1/16}\log(en))\right).}
 \tag{1}
\]
In fact
\[
 \begin{split}
 \epsilon&\le C n^{-1/32}\sqrt{\log(en)},\\
 1-C\epsilon^2\le
 \frac{|IK|\,|(IK)^\circ|}{\kappa_n^2}&\le1,\qquad
 1\le\frac{\int p^n\,d\sigma}{\bar p^{\,n}}\le1+C\epsilon^2 .
 \end{split}
 \tag{2}
\]
These are estimates at the full power, not just on the exponential scale. Neither the exact optimizer nor a sharp universal lower bound independent of \(L_K\) is asserted. For the cube, \(L_K=1/\sqrt{12}\) and \({\rm Var}(|X|^2)=4n/5\), agreeing with the factor \(e^{-9/20}\) of the signed-permutation result. For that minimization, (1) alone would not suffice: one must also control \(L_K\) and the fourth-order correction simultaneously for potential competitors.

We record a refinement. Let \(\mu\) be the law of \(X\), \(\gamma\) uniform on the equal-volume centered ball, \(t=\|\mu-\gamma\|_{\rm TV}\). Along any sequence with \(e^{-n^{1/100}}\le t=o(1)\), write \(q\) for the first power of two at least \(\log(en/t)\) and \(D=q\sqrt{\log(en)}\). Then
\[
             \epsilon\le C t\,n^{-1/2}D^5,\qquad D=O(n^{1/50}).
 \tag{3}
\]
No estimate here assumes a uniform inradius or outradius in units of \(\sqrt n\).

## 2. Removing the radius assumption from the kernel bounds

We use H §§2–5 and 7, giving the changes and the rate accounting. As there, \(c\le p\le C\) by the one-dimensional log-concave density bounds and \(s=|X|/\sqrt n\). The outer radius of \(K\) is at most \(Cn\): for a support point \(x\) in direction \(u\), the image under \(y\mapsto x/n+(1-1/n)y\) of the nonnegative half in direction \(u\) occupies a fixed fraction of \(K\) and has projection at least \(h_K(u)/n\). Use unit second moment in that direction.

By [Klartag–Lehec, Theorem 1.2 and (5)–(6)](https://arxiv.org/pdf/2412.15044#page=3), an even isotropic log-concave density in dimension \(m\) is bounded by \(C^m\), since its maximum occurs at zero. This applies to \(X\) and every orthogonal projection in its own dimension. Hence \(c^n\le |K|\le C^n\), where the upper bound also follows from \(\mathbb E |X|^2=n\) and ball volume. The equal-volume ball has radius comparable to \(\sqrt n\). For either \(\tau=\mu,\gamma\), with \(s=|x|/\sqrt n\),
\[
       \mathbb P_\tau(s\le z)\le(Cz)^n.
\]
In particular below some absolute \(c_*>0\) all fixed negative moments have exponentially small contribution. Likewise \(|P_{v^\perp}X|/\sqrt n\) has uniformly bounded fixed negative moments, for every unit \(v\) and sufficiently large \(n\), by the same bound with exponent \(n-1\). Fixed positive moments of \(s\) are bounded by the one-dimensional moment estimates. We also have
\[
 \|s^2-1\|_{L^4(\mu)}\le C\sqrt{\log(en)/n}
 \tag{4}
\]
by the dyadic \(L^p\) Poincaré bound H (15) for \(\mu\) applied to \(|X|^2/n\). That bound uses [Klartag's log-dimensional Poincaré estimate](https://arxiv.org/pdf/2303.14938#page=3), not the section-support equation.

As in H §4 let \(\nu\) be the angular law under the weight \(s^{-1}/\mathbb E_\mu s^{-1}\) on \(\mu\), \(\xi=\nu-\sigma\), \(M_j=\int u^{\otimes j}\,d\xi\), and \(R\) equatorial probability averaging. Then \(p/\bar p=R(d\nu/d\sigma)\), with bounded density for each fixed \(K\). For \(z=\langle u,v\rangle\) the kernel of the quadratic form of \(\Delta R\) is the twice-Laplacian differentiated \(R^2\) kernel in H §4, with Taylor remainder bounded by \(C n^2 |z|^6(1-z^2)^{-9/2}\) after degree four. To replace the fixed-radius cap estimate there, observe that uniformly in unit \(v\)
\[
             \nu\{|z|\ge1/2\}\le C e^{-c\sqrt n},\qquad
             \int (1-z^2)^{-9}\,d\nu(u)\le C .
\]
Indeed, off \(s<c_*\) the first event forces \(|\langle X,v\rangle|\ge c_*\sqrt n/2\), so use the one-dimensional exponential tail. For the second use \(1-z^2=|P_{v^\perp}X|^2/|X|^2\) and Hölder with the fixed moments above, including the weight. The estimates hold for \(\sigma\) as well, by the spherical coordinate law. Cauchy–Schwarz now gives H (6) with a changed error:
\[
 \epsilon^2\le C n^2\left(
       \|M_2\|^2+\|M_4\|^2+
       \iint |z|^6\,d|\xi|(u)d|\xi|(v)
                         + e^{-c\sqrt n}\right).
 \tag{5}
\]

For explicit rates, H §3 gives
\[
       \left|\mathbb E\langle X/|X|,X'\rangle^4-3\right|
                  \le C n^{-1/16}\log(en)
\]
for independent \(X,X'\). Indeed its trilinear perturbation uses only covariance, log-concavity, H (3)–(4) and fixed projection moments. The seminorm in that proof satisfies \(\mathbb E N(X)\le C n^{7/16}\log(en)\); divide by \(\sqrt n/2\) off \(s<1/2\), whose probability is \(O(\log(en)/n)\) by (4). The estimates in H §5 therefore give
\[
 \|M_2\|\le C n^{-3/2}\log(en),\qquad
 \|M_4\|^2\le C n^{-2-1/16}\log(en),\qquad
 \iint |z|^6\,d|\xi|(u)d|\xi|(v)\le C n^{-3}.
\]
In the fourth-moment test the replacement of the weights \(s^{-1}(s')^{-5}\) by 1 and of the denominator by 1 costs \(O(\sqrt{\log(en)/n})\) **after** multiplication by \(n^2\), by (4), the small-radius bound and the conditional eighth moment. Equation (5) proves the first assertion of (2).

For (3) use the signed discrepancy estimates H (13)–(17). The radius comparison H (14) follows from (4) and \(t=o(1)\) as in that proof; Poincaré for \(\gamma\) costs at most an absolute scaling factor. The only tail discarded in the signed tensor tests there is \(s<c_*\), which remains exponentially negligible even after division by \(2t\). All the upper moment estimates use H (15), covariance and one-dimensional moments, not an outer ball. Thus
\[
 \|M_2\|+\|M_4\|\le C t n^{-3/2} D^5,\qquad
 \iint |z|^6\,d|\xi|(u)d|\xi|(v)\le C t^2 q^6 n^{-3}.
\]
Substitute in (5): \(e^{-c\sqrt n}\) is still negligible relative to \(t^2 n^{-3}\). This proves (3).

## 3. Squeezing the growing moment

By Busemann's convexity theorem \(J=IK/|K|\), of radial function \(p\), is convex. Thus \(1/p\) is the support function of \(J^\circ\), bounded above and below and uniformly Lipschitz because \(c\le p\le C\). Put \(a=\int(1/p)\,d\sigma\) and \(h=1/(a p)\). The chain-rule estimate H (9) gives \(\|\Delta h\|_2\le C\epsilon\). The integrated determinant inequality H (11), including its smoothing argument, therefore yields
\[
       |J^\circ|\ge (1-C\epsilon^2)\kappa_n a^n .
\]
Indeed H (11) applies to any mean-one support function with these bounds, independently of the body defining \(p\). By Jensen,
\[
              |J|=\kappa_n\int p^n\,d\sigma
                          \ge\kappa_n\bar p^{\,n}\ge\kappa_n a^{-n}.
\]
The upper bound \(|J||J^\circ|\le\kappa_n^2\) is Blaschke–Santaló. These three inequalities give the remaining bounds of (2).

Finally the spherical-coordinate density at zero gives
\[
  \bar p=\frac{\Gamma(n/2)}{\sqrt\pi\,\Gamma((n-1)/2)}\,\mathbb E |X|^{-1}.
\]
For example average the probability of \(|\langle X,u\rangle|\le b\) over \(u\), divide by \(2b\), and let \(b\downarrow0\); the bounds on the marginal densities and on \(\mathbb E |X|^{-1}\) justify passage to the limit. By Stirling's formula and Taylor expansion in \(s^2-1\), using (4) and the small-radius bound,
\[
 \bar p=(2\pi)^{-1/2}
 \left(1-\frac{3}{4n}+\frac{3\,{\rm Var}(|X|^2)}{8n^2}
                 +O((\log(en)/n)^{3/2})\right).
\]
Here the linear term in \(s^2-1\) vanishes and the cubic absolute moment bounds the Taylor error for \(s\ge c_*\). Now \({\rm Var}(|X|^2)\le C n\log(en)\) by (4). Taking the \(n\)-th power, using (2) and multiplying by \(|K|=L_K^{-n}\), proves (1).
