# The whole upper moderate-deviation range for Stanley's tree-inversion coefficients

This extends the compact quadratic-window coefficient equivalent for [Stanley's Foatafest 2000 slide 16](https://math.mit.edu/~rstan/transparencies/foata.pdf#page=16) all the way to the upper side of the known central Airy scale, **without a logarithmic separation**. The moderate assertion is new here, not a renaming of the compact window. Keep the low-inversion and compact quadratic proofs separately intact.

Let \(c_{n,k}=[z^k]I_n(z)\) for the rooted-forest inversion polynomials, \(D_n=\binom n2,\ r=D_n-k\). Assume \(k/n^{3/2}\to\infty\) and \(r/n^2\ge\delta>0\). For \(j=0,\ldots,n-1\) set
\[
 Z_n(\beta)=\sum_{j=0}^{n-1}e^{-\beta j/n},\qquad
 p_j=e^{-\beta j/n}/Z_n(\beta).
\]
Choose the unique positive \(\beta=\beta_n\) for which the \(p\)-mean of \(j\) is \(r/n\), set \(b=\beta/(e^\beta-1)\) and let \(\sigma_n^2\) be the \(p\)-variance of \(j\). Then
\[
 \boxed{\quad c_{n,k}\ \sim\
    (1-e^{-\beta})(1-b)e^b\;
    \frac{Z_n(\beta)^n e^{\beta r/n}}{\sqrt{2\pi n\,\sigma_n^2}} .
 \quad}                                                               \tag{1}
\]
The compact-window result already gives this if \(\beta\) is bounded away from zero. The new proof covers arbitrarily slow divergence of \(\beta\sqrt n\) when \(\beta\to0\). The tilt stays bounded above by a constant depending on \(\delta\) (compare at a fixed large \(\beta\) using Riemann sums). Also \(k/n^2\asymp_\delta\beta\), since the negative derivative of \(n^{-1}\sum_j j p_j\) with respect to \(\beta\) is \(\sigma_n^2/n^2\), uniformly bounded above and below for the bounded tilts in question. Thus \(\beta\sqrt n\to\infty\). We assume hereafter \(\beta\to0\), which is the only additional case by subsequences.

## 1. Two-dimensional lattice smoothing under Poissonization

Let \(Y_j\) be independent Poisson variables of means \(\lambda_j=np_j\). Write \(T_I=(\sum_{j\in I}Y_j,\sum_{j\in I}jY_j)\), and \(T=T_{\{0,\ldots,n-1\}}\), whose mean is precisely \((n,r)\). Given its first coordinate \(n\), the \(Y_j\)'s have the histogram law of \(n\) iid preferences of distribution \(p\). Let \(\mathsf P\) denote the parking inequalities \(\sum_{j<\ell}Y_j\ge\ell\) for \(1\le\ell<n\) after imposing that first coordinate.

We will use the following uniform 2D local limit fact for every contiguous interval \(I\) of at least \(\eta n\) indices, with \(\eta>0\) fixed. For independent Poisson means in a fixed positive bounded interval, the maximum atom of \(T_I\) is \(O_\eta(n^{-2})\); if a lattice target differs from the mean by \(o(\sqrt n)\) and \(o(n^{3/2})\) in its respective coordinates, its mass is equivalent to \(1/(2\pi\sqrt{\det\Sigma_I})\), where
\[
 \Sigma_I=\sum_{j\in I}\lambda_j
           \begin{pmatrix}1&j\\j&j^2\end{pmatrix}.
\]
Indeed the characteristic modulus at \((u,v)\in[-\pi,\pi]^2\) is \(\exp[-\sum_{j\in I}\lambda_j(1-\cos(u+jv))]\). For \(L=|I|\) and \(1/L\le |v|\le\pi\), the sum in the exponent is at least \(cL\): bound it below by \(\lambda_{\min}(L-|\sum_{j\in I}e^{ijv}|)\) and use the geometric-series formula. Specifically \(1-|\sum e^{ijv}|/L\) is bounded below for \(1\le L|v|\le\pi\) by the second-moment identity for a uniform pair of indices and \(1-\cos x\gtrsim x^2\) on \([-\pi,\pi]\); for \(\pi\le L|v|\le2\pi\) use \(L\sin(\pi/(2L))\ge\sqrt2\), and for \(L|v|\ge2\pi\) use \(L|\sin(v/2)|\ge L|v|/\pi\). For \(|v|\le1/L\), center \(u'=u+\bar j v\bmod 2\pi\) with \(\bar j\) the interval midpoint. On \(|u'|\le1\) the exponent dominates \(c(Lu'^2+L^3v^2)\); otherwise it dominates \(cL\), since each phase differs from \(u'\) by at most \(1/2\) modulo \(2\pi\). Integrating gives the maximum bound. Near \((u,v)=(0,0)\), rescale by \((n^{-1/2},n^{-3/2})\) and Taylor expand the centered exponent with error \(O((|u\sqrt n|+|v n^{3/2}|)^3/\sqrt n)\) on bounded rescaled sets. The scaled covariances are uniformly positive definite and bounded (the interval has linear length and the means are comparable to 1); the preceding Gaussian domination then gives the equivalent by Fourier inversion. There are no additional torus peaks because the observed indices are consecutive.

It follows that \(\Pr(T=(n,r))\asymp n^{-2}\), and conditioning on this event multiplies the probability of **any** event measurable off an untouched contiguous block of linear length by at most a fixed constant: condition on all touched variables, use the maximum-atom bound on the untouched block, and divide by the unconditional mass. The full determinant is \(n^2\sigma_n^2\); dividing the 2D equivalent by \(\Pr(\operatorname{Pois}(n)=n)\sim(2\pi n)^{-1/2}\) gives \(\Pr_p(\sum_{i=1}^n X_i=r)\sim1/\sqrt{2\pi n\sigma_n^2}\).

## 2. Short-window survival and endpoint fluctuation bounds

Let \(s=\lceil\beta^{-2}\rceil\) and \(m=\lfloor\sqrt{ns}\rfloor\). Then \(s=o(m)\), \(m=o(n)\), and \(\beta^2m\to\infty\). At the left end impose nonnegative heights with increments \(Y_0-1,Y_1-1,\ldots\); at the right impose nonnegative heights with increments \(1-Y_{n-1},1-Y_{n-2},\ldots\). Let \(A_j^L,A_j^R\) denote survival through \(j\) steps at the indicated end. Under \(T=(n,r)\), these right inequalities exactly equal the original parking inequalities read from the right, using \(\sum Y_j=n\). Before conditioning, opposite windows of length \(m\) are independent.

Write \(a=\beta/(1-e^{-\beta})\). The exact geometric intensities give \(\lambda_j=a+O(\beta(m+1)/n)=a+o(\beta)\) in the left window of length \(m\) and \(\lambda_j=b+o(\beta)\) in the right window; \(a-1\sim1-b\sim\beta/2\). We record the uniform short-survival estimate
\[
 \Pr(A_j^L),\ \Pr(A_j^R)\le C/\sqrt{j+1}\qquad (0\le j\le s).           \tag{2}
\]
By monotone Poisson coupling it suffices to prove the left bound for homogeneous mean \(1+C_0\beta\), and the right bound for homogeneous mean \(1-C_0\beta\), with a fixed sufficiently large \(C_0\). On the left this is Galton–Watson total progeny \(U\) starting from one, because accumulated height \(\ge0\) means its queue is still nonzero. Its infinite survival is \(O(\beta)\), and the cycle-lemma/Dwass identity gives \(\Pr(U=t)=t^{-1}\Pr(\operatorname{Pois}((1+C_0\beta)t)=t-1)\le C t^{-3/2}\). Summing establishes (2). For the right let \(W_\ell=\sum_{i\le\ell}(Y_i-1)\) for this homogeneous mean, and \(u_j=\Pr(\max_{1\le \ell\le j}W_\ell\le0)\), \(u_0=1\). The weak-inequality Sparre Andersen identity says
\[
 \sum_{j\ge0}u_j z^j=
    \exp\left[\sum_{\ell\ge1}\frac{z^\ell}{\ell}
                      \Pr(W_\ell\le0)\right].
\]
Uniform Berry–Esseen gives \(\Pr(W_\ell\le0)\le1/2+C(\beta\sqrt\ell+\ell^{-1/2})\): the standardized cutoff is \(O(\beta\sqrt\ell)\). At \(z=e^{-1/j}\) the series is at most \(C\sqrt j\) when \(1\le j\le s\), since \(\sum z^\ell/\sqrt\ell=O(\sqrt j)\) and \(\sum z^\ell/\ell^{3/2}=O(1)\). Monotonicity of \(u_j\) gives \(u_j\le C/\sqrt j\). This proves (2) in the actual inhomogeneous windows as well.

For homogeneous means \(a+o(\beta)\) on the left and \(b+o(\beta)\) on the right, survival through \(m\) differs from infinite survival by \(o(\beta)\). To check this uniformly, a process surviving through \(s\) has nonnegative height there. A later first failure at time \(j>m\) requires a centered downward fluctuation from time \(s\) of size at least \(c\beta j\) (since \(m/s\to\infty\)). Independently of survival through \(s\), dyadic maximal Chernoff bounds on the remaining centered increments give probability \(O(e^{-c'\beta^2m})\) of such a fluctuation. In detail the log mgf of either sign of each centered Poisson increment is \(O(t^2)\) for \(|t|\le1\); the exponential submartingale bound on a block of length \(O(2^v m)\), with threshold \(c\beta 2^v m\), is \(O(e^{-c'\beta^2 2^v m})\). Sum the geometric-dyadic tail. Multiply by \(\Pr(A_s)\le C\beta\) from (2). The homogeneous infinite survival laws are exactly the left branching survival and the right empty-queue probability proved in the compact-window companion. The left one at \(a\) is \(1-e^{-\beta}\) by the extinction equation; perturbing the mean by \(o(\beta)\) changes this by relative \(o(1)\) since near Poisson mean 1 the survival is \(2(a-1)+O((a-1)^2)\). The right law is \((1-b)e^b\), equally stable under \(o(\beta)\) perturbations. Sandwich the inhomogeneous ends between these homogeneous laws to conclude
\[
 \Pr(A_m^L\cap A_m^R)\sim (1-e^{-\beta})(1-b)e^b\asymp\beta^2.          \tag{3}
\]

We also need moment bounds *given that an end survives*. For an end of length \(m\), write \(V=\sum_{i<m} w_i(Y_i-\lambda_i)\) in its own order, with any deterministic \(|w_i|\le1\); use the reversed means and labels for the right end. Then
\[
 E[V^2\mid A_m^L],\quad E[V^2\mid A_m^R]\ \le C m                         \tag{4}
\]
for the corresponding end variables. For the first \(s\) indices partition into dyadic blocks beginning at approximately \(2^\ell\) (including the first singleton and any partial final block). A block at that scale has variance \(O(2^\ell)\); the event \(A_m\) implies survival up to its beginning, independent of the block, whose probability is \(O(2^{-\ell/2})\) by (2). Hence the \(L^2\) norm of the block sum times \(1_{A_m}\) is \(O(2^{\ell/4})\). Summing norms gives \(O(s^{1/4})\), squared \(O(1/\beta)\). The rest of the window after \(s\) is independent of \(A_s\supset A_m\), so its restricted second moment is \(O(\beta m)\). Combining the pieces gives \(O(\beta m)\) for the full restricted second moment, since \(m\ge s\); divide by \(\Pr(A_m)\asymp\beta\) for the single end, proved in (3)'s argument. This proves (4) and does not lose any logarithm.

## 3. Relative survival under the two exact constraints

Let \(A=A_m^L\cap A_m^R\) and \(T_{\rm end}\) be the two sums on these windows. Apply (4) with weights 1 and \(i/n\) in the original index. Conditional on \(A\), the centered difference \(T_{\rm end}-E T_{\rm end}\), when scaled by \((\sqrt n,n^{3/2})\), tends to zero in probability, since \(m=o(n)\) and the ends are independent under this product event. The middle covariance after the same scaling differs from the full covariance by \(O(m/n)\). The central local equivalent of §1 on the untouched middle therefore gives
\[
 \frac{\Pr(T_{\rm mid}=(n,r)-T_{\rm end})}{\Pr(T=(n,r))}\longrightarrow1
 \quad\text{in probability given }A.
\]
The ratio is uniformly bounded by the maximum atom estimate, so integration gives \(\Pr(A\mid T=(n,r))\sim\Pr(A)\). This is a relative estimate for an event of order \(\beta^2\).

Middle failures are \(o(\beta^2)\) also after imposing the two constraints. For all \(\ell\) the exact mean surplus is
\[
 \sum_{j<\ell}\lambda_j-\ell
  =n\left[\frac{1-e^{-\beta\ell/n}}{1-e^{-\beta}}-\frac{\ell}{n}\right]
  \ \ge\ c\beta\min(\ell,n-\ell).
\]
For example, the second derivative in the bracket as a function of \(\ell/n\) is at most \(-c\beta\), so compare with a multiple of \(t(1-t)\) and use the zero endpoints. The same bound in the reversed sign is true at the right, since the total of the means is \(n\). Also \(|\lambda_j-1|\le C\beta\) uniformly. If both ends survive their first \(s\) constraints and a left-side failure occurs at an index \(m\le \ell\le\lfloor n/2\rfloor\), then from time \(s\) there is a centered downward fluctuation of size at least \(c\beta\ell-C\beta s\ge(c/2)\beta\ell\): the actual height at \(s\) was nonnegative. The deviation event depends only on increments between the initial \(s\) and the middle cut, independent of survival at both first \(s\) windows. Its probability is \(O(e^{-c'\beta^2m})\) by the dyadic bound from §2. Thus the enlarged event (which keeps only these two short survivals, not the longer ones) has probability \(O(\beta^2 e^{-c'\beta^2 m})\), using (2) at each end. It is determined by the first half and the last \(s\) variables, leaving a contiguous block of linear length; by §1 its probability after conditioning on \(T=(n,r)\) increases by at most a fixed factor. For the other half use the reversed sign and reveal the last \(\lceil n/2\rceil\) and first \(s\) variables. This proves the claimed \(o(\beta^2)\) error and so
\[
 \Pr(\mathsf P\mid T=(n,r))\sim (1-e^{-\beta})(1-b)e^b.
\]
The multinomial interpretation, the lattice equivalent for the preference sum from §1, and the fact that each word of sum \(r\) has probability \(Z_n(\beta)^{-n}e^{-\beta r/n}\) now give (1).

**Priority.** The bivariate unconditional area/endpoint local limit and nonhomogeneous tilt are classical, e.g. [Dobrushin–Hryniv 1996, §§2,4](https://link.springer.com/content/pdf/10.1007/BF01191908.pdf), which does not impose staying above the wall. The compact quadratic companion credits [Stepanov 1970](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=1549&wshow=paper) for the corresponding canonical evaluation at fixed positive \(\beta\). The central Airy local asymptotics themselves follow directly from [Denisov–Kolb–Wachtel 2015, Theorem 1.1(1.3)](https://opus.bibliothek.uni-augsburg.de/opus4/files/54861/54861.pdf#page=3): reverse the nonnegative Poisson-minus-one bridge in the parking representation, shift it up by 1, and adjoin its first \(+1\) step and independent final exit. For the reversed increment law \(1-\operatorname{Pois}(1)\), the first positive step is necessarily \(+1\). Conditioning in their notation on \(\tau=n+2,S_{n+1}=1\) produces precisely the reversed, shifted parking-height law for its \(n\) middle steps (the last exit probability from 1 is constant), and the area there is \(k+n+1\). Their uniform additive local estimate gives the central equivalent wherever \(k/n^{3/2}\) stays in a compact subset of \((0,\infty)\), not a relative estimate in the vanishing Airy tail addressed here. This note makes no claim for the lower moderate regime \(n\ll k\ll n^{3/2}\) or for the near-maximum regime \(r=o(n^2)\).
