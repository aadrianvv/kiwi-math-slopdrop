# A logarithmic variance enhancement for random harmonic polynomials

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r037.md)

Let $P,Q$ be independent copies of $\sum_{k=0}^n \sqrt{\binom nk} a_k z^k$ with independent standard circular complex Gaussian coefficients. Let $N$ be the number of zeros in $\mathbb C$ of $P+\overline Q$. In the equal-degree Li–Wei model, [Hauenstein, Lerario, Lundberg and Mehta (2014), p. 3 and §2.2](https://arxiv.org/pdf/1406.5523#page=3) conjectured $\operatorname{Var}N=\Theta(n^2)$. (Their model takes $q$ with the binomial weights of its own degree $m$; this is the case $m=n$. The common scale of the coefficients does not affect $N$.)

**Theorem.** For an absolute $c>0$ and all sufficiently large $n$,
$$
                   \operatorname{Var}N\ge c n^2\log n .
$$
The [matching upper bound](harmonic-upper.md) gives sharp order $n^2\log n$. Thus the conjectured quadratic order fails. See the [literature notes](harmonic-prior.md). The proof tests the zero count against a fourth Hermite polynomial with a growing radial weight.

## Normalizations

Normalize the real and imaginary parts by $(1+|z|^2)^{n/2}$, taking $\mathbf E|a_k|^2=1$. The two fields $f,g$ are independent copies of a standard real Gaussian field with covariance
$$
 K(z,w)=\operatorname{Re}\frac{(1+z\bar w)^n}{(1+|z|^2)^{n/2}(1+|w|^2)^{n/2}} .
$$
Indeed circularity gives vanishing pseudo-covariance while the two terms in the complex covariance are conjugate. Write $d\sigma(z)=d^2z/(\pi(1+|z|^2)^2)$ for spherical probability measure. By rotation take the point of observation $z=r\ge0$, using local coordinates
$$
 w(v)=\frac{r+v/\sqrt n}{1-rv/\sqrt n},\quad
 A(v)=(1+|v|^2/n)^{-n/2},\quad
 \phi(v)=-n\arg(1-rv/\sqrt n).
$$
Then $d\sigma(w)=A(v)^{4/n}d^2v/(\pi n)$ and
$$
 K(w(t),w(v))= A(t)A(v)\operatorname{Re}\left[e^{i(\phi(t)-\phi(v))}
                                           (1+t\bar v/n)^n\right].
$$
At $t=0$ the value and two partial derivatives of $f(w(t))$ are independent with variances $1,1,L^2$, $L=L(r)=\sqrt{1+nr^2}$. After dividing the second derivative coordinate (the first partial in the imaginary direction) by $L$, denote the standard gradient by $U$. The corresponding gradient of $g$ is $V$.

The zero intensity with respect to $d\sigma$ is $nL/2$. Indeed in the local coordinates the two-value density at zero is $1/(2\pi)$ and the mean absolute Jacobian given zero values is $L\mathbf E|\det(U,V)|=L$. We use the same one-point Kac–Rice identity weighted by a function of $f(w)$. For a direct justification, condition on all nonconstant coefficients of the unnormalized polynomials. Their two real constant terms are independent with a density. Integrate over those constants by the area formula for the negative of the nonconstant map, evaluating the weight at the required constants. This gives the conditional-density form of Kac–Rice after averaging. Normalizing the map does not change it since the density and Jacobian factors cancel on its zero set. Critical values have measure zero, and generically there are at most $n^2$ roots by Bézout (regular real roots are isolated complex intersections of the two real coordinate polynomials after complexification). Thus signed polynomial weights here cause no integrability problem.

## A fourth-order test

Put $H_4(t)=t^4-6t^2+3$. For fixed $z,w$ write
$$
 a=K(z,w)^2,\qquad b=|\mathbf E[U f(w)]|^2.
$$
Under conditioning on the zero values at $z$ and weighting by the absolute Jacobian divided by its conditional mean, we have
$$
 \mathbf E_* H_4(f(w))=3a^2-3ab-\tfrac38 b^2=:J(z,w).
$$
Indeed the regression on the value and gradient leaves an independent residual of variance $1-a-b$. Integrating out $V$ weights $U$ by its radius up to normalization, thus replacing its radius by a $\chi_3$ variable with independent uniform direction. Each coordinate has second and fourth moments $3/2$ and $45/8$, respectively. Expanding the polynomial yields the formula. Writing $v=x+iy$, $c=\cos\phi(v)$ and $s=\sin\phi(v)$, differentiation of the local covariance gives
$$
 a=A^2c^2,\qquad b=A^2\left[(xc-ys)^2+
                  \frac{((\sqrt n r+x)s+yc)^2}{1+nr^2}\right].        \tag{1}
$$

Let $R=n^{1/4}$, $h(z)=|z|\mathbf1_{1\le |z|\le R}$ and $Y=\int h(w)H_4(f(w))d\sigma(w)$. Its mean is zero and
$$
 \mathbf E Y^2=24\iint h(z)h(w) K(z,w)^4\,d\sigma(z)d\sigma(w)
                 \le\frac{24}{2n+1}\|h\|_2^2\ll\frac{\log n}{n}.
$$
Here $|K|^4\le A^4$ and $\int A^4 d\sigma(w)=1/(2n+1)$ for every center, by the coordinate formula. Weighted Kac–Rice gives
$$
  \mathbf E[NY]=\frac n2\iint L(|z|)h(w)J(z,w)\,d\sigma(z)d\sigma(w).
                                                                    \tag{2}
$$

## The nonvanishing coefficient

For any fixed $M$, on $|v|\le M$ and $2\le r\le R/2$ we have $h(w(v))=(1+o(1))r$ uniformly. Also $A^4\to e^{-2|v|^2}$ uniformly there. By (1), $J/A^4$ equals, up to a uniform $o(1)$,
$$
   j(x,y,\phi)=3c^4-3c^2\big[(xc-ys)^2+s^2\big]
                         -\tfrac38\big[(xc-ys)^2+s^2\big]^2 .
$$
When integrating over this disk in $v$, the phase may be replaced by an independent uniform angle. More precisely expand the displayed polynomial into a finite Fourier series in $\phi$. For any nonzero mode integrate by parts in $y$ on each vertical chord. There $\partial_y\phi\asymp\sqrt n r$ and $|\partial_{yy}\phi|\ll r^2$ uniformly, so the error tends to zero uniformly in $r$. The limiting integral over the full plane with the local area normalization is
$$
    \int_{\mathbb R^2} e^{-2|v|^2}\mathbf E_\phi j(x,y,\phi)\frac{d^2v}{\pi}
                 =\frac12\cdot\frac9{128}>0.
$$
Indeed after normalizing the plane measure to mass one, $x,y$ are independent centered normals of variance $1/4$. Thus $xc-ys$ is independent of the angle and the three averages multiplying $3,-3,-3/8$ are $3/8,1/4,13/16$.

Here are bounds justifying this localization in (2). For $r>2R$ and $h(w)\ne0$, one has $|z-w|/|1+\bar z w|\ge c/R$ and hence $|v|\ge c\sqrt n/R$. By (1), $|J|\le C(1+|v|)^4 A^4$, exponentially small in $\sqrt n$ in this region. Since $\int Ld\sigma=O(\sqrt n)$ this region is negligible. For $r\le2R$, the part $|v|>M$ costs at most
$$
     o_M(1)\|L\mathbf1_{r\le2R}\|_2\|h\|_2=o_M(1)O(\sqrt n\log n)
$$
uniformly for large $n$, with $o_M(1)\to0$ as $M\to\infty$. Indeed the symmetric kernel $n(1+|v|)^4A^4\mathbf1_{|v|>M}$ has row integrals tending uniformly to zero by the coordinate formula and $(1+|v|^2/n)^{-2n}\le(1+|v|^2/10)^{-20}$ for $n\ge10$. Apply Cauchy–Schwarz. By the same estimate without the cutoff, $r<2$ and $R/2<r\le2R$ cost $O(\sqrt{n\log n})$, since the restricted $L$ has norm $O(\sqrt n)$ there.

Taking first $n\to\infty$ then $M\to\infty$, (2) therefore gives
$$
   \mathbf E[NY]\sim\frac9{512}\int_{2\le |z|\le R/2} L(|z|)|z|\,d\sigma(z)
                   \asymp \sqrt n\log n.
$$
Cauchy–Schwarz proves the variance bound.

## Prior work and what is new

The model and the mean $\mathbf EN\sim\pi n^{3/2}/4$ are due to [Li and Wei (2009)](https://doi.org/10.1090/S0002-9939-08-09555-5) (as recalled in equation (4) of the 2014 paper); the one-point intensity $nL/2$ above integrates to this mean. The conjecture $\operatorname{Var}N=\Theta(n^2)$ for $m=n$ was made from certified computations (1000 trials per degree) by [Hauenstein, Lerario, Lundberg and Mehta](https://arxiv.org/abs/1406.5523) (p. 3 and §2.2; Experimental Mathematics 24 (2015), 133–141). The one- and two-point Kac–Rice formulas, the Hermite (Wiener chaos) expansion $\mathbf E H_4(X)H_4(X')=24\rho^4$, and the Bézout bound $n^2$ on the number of isolated zeros (recalled on p. 1 of the 2014 paper, with [Wilmshurst, Proc. Amer. Math. Soc. 126 (1998), 2077–2081](https://doi.org/10.1090/S0002-9939-98-04315-9)) are standard and used as such. A search on 12 December 2026 (arXiv, the works citing the 2014 paper, Zenodo, web) found no earlier computation of the order of this variance; see the [literature notes](harmonic-prior.md). What this writeup adds: the lower bound $\operatorname{Var}N\ge cn^2\log n$, by correlating $N$ with a fourth-chaos functional with radial weight $|z|$ on $1\le|z|\le n^{1/4}$, and the matching upper bound $O(n^2\log n)$ in the [companion](harmonic-upper.md). Together they show that the variance has order $n^2\log n$, so the conjectured $\Theta(n^2)$ does not hold.

## Reproducibility

The proof uses no computation and the folder has no code. The algebraic constants ($J=3a^2-3ab-\tfrac38b^2$, the $\chi_3$ moments $3/2$ and $45/8$, the average $9/128$, and $\int A^4d\sigma=1/(2n+1)$) were rechecked symbolically in the verification campaign; see the [review report](../../../review/reports/r037.md).
