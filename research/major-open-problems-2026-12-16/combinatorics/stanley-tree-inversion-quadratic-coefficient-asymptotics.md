# Quadratic-scale tree-inversion coefficients and the two boundary survival constants

This is a complementary range of [Stanley's Foatafest 2000 slide 16](https://math.mit.edu/~rstan/transparencies/foata.pdf#page=16) coefficient-asymptotic question. Write \(c_{n,k}=[z^k]I_n(z)\) for the rooted-forest inversion polynomials in the linear-scale companion, \(D_n=\binom n2\), and \(r=D_n-k\). Here \(r/n^2\) ranges over any compact interval in \((0,1/2)\). The coefficient has an exact equivalent, including its polynomial prefactor; this is not an all-range claim.

With \(X\) taking values \(j=0,\ldots,n-1\), let
\[
  Z_n(\beta)=\sum_{j=0}^{n-1}e^{-\beta j/n},\qquad
  \Pr_\beta(X=j)=e^{-\beta j/n}/Z_n(\beta).
\]
Choose the unique positive \(\beta_n\) such that \(E_{\beta_n}X=r/n\), and put \(b_n=\beta_n/(e^{\beta_n}-1)\) and \(\sigma_n^2=\operatorname{Var}_{\beta_n}X\). The equivalent, uniformly on the stated compact windows, is
\[
\boxed{\quad c_{n,k}\ \sim\
  (1-e^{-\beta_n})(1-b_n)e^{b_n}\,
  \frac{Z_n(\beta_n)^n\, e^{\beta_n r/n}}{\sqrt{2\pi n\,\sigma_n^2}} .
  \quad}                                                                    \tag{1}
\]
In this formula the finite tilt \(\beta_n\) and finite normalizer are literal (a limiting tilt substituted into the exponential without compensating errors need not give an equivalent).

The mechanism proves more generally that for biased iid preferences with a strictly positive occupancy surplus away from the endpoints, conditioning on the centered exact preference sum leaves a product of an initial supercritical branching survival probability and a terminal stable-queue empty probability. The endpoints have opposite inequality conventions, producing the factor \(e^{b_n}\) in (1).

## 1. Conditional parking for biased preferences

For each \(n\), let \(X_1,\ldots,X_n\) be iid in \(\{0,\ldots,n-1\}\) with \(p_{n,j}=\Pr(X_1=j)\), and let \(S=\sum X_i\). Assume \(p_{n,j}\asymp 1/n\) uniformly, and for \(1\le j\le n-1\) assume
\[
 \sum_{i<j}p_{n,i}-j/n\ \ge\ c\,\min(j/n,1-j/n)                       \tag{2}
\]
for a fixed \(c>0\). Assume \(n p_{n,j}\to a>1\) and \(np_{n,n-1-j}\to b<1\) for each fixed \(j\ge0\). Let \(r\) be an integer with \(|r-ES|=o(n^{3/2})\). The parking event \(\mathsf P\) means every first \(j\) bins contain at least \(j\) samples. Then
\[
 \Pr(\mathsf P\mid S=r)\ \longrightarrow\
        (1-\xi(a))(1-b)e^b,\qquad
 \xi(a)=\min\{x\in[0,1]:x=e^{a(x-1)}\}.                                \tag{3}
\]

First record the only local-limit fact needed. For a law whose support is a consecutive interval of \(L\asymp n\) integers and whose masses are between fixed positive multiples of \(1/L\), the maximum atom of the sum of \(m\asymp n\) iid samples is \(O(n^{-3/2})\). At an integer \(s\) with \(s-m\mu=o(n^{3/2})\), its exact mass is asymptotic to \(1/\sqrt{2\pi m\sigma^2}\), where \(\mu,\sigma^2\) are the one-sample mean and variance. This is uniform in the indicated hypotheses and in the central \(o(n^{3/2})\) error. Indeed write the law as a mixture with a fixed positive weight of uniform measure on the \(L\) integers. For the latter the characteristic modulus satisfies \(1-|\phi(t)|\ge c_0\min(L^2t^2,1)\) on \([-\pi,\pi]\): at small angles use \(1-|\phi|^2=E[1-\cos(t(U-U'))]\); on \(\pi\le L|t|\le2\pi\) use \(L\sin(\pi/(2L))\ge\sqrt 2\) in the geometric-sum formula, and above use \(L|\sin(t/2)|\ge L|t|/\pi\). Thus the mixture characteristic function to the \(m\)th power is bounded by \(\exp[-c_1m\min(L^2 t^2,1)]\). Integrate to get the maximum bound. For the equivalent use \(t=u/(\sigma\sqrt m)\), the centered Taylor expansion with third absolute moment \(O(n^3)\), and dominated Gaussian integration. Here \(\sigma^2\asymp n^2\) by the same uniform component. In particular \(\Pr(S=r)\asymp n^{-3/2}\).

For a fixed \(M\), let \(N_0,\ldots,N_{M-1}\) and \(N_{n-1},\ldots,N_{n-M}\) be the counts of the end bins. The unconditioned joint law tends to independent Poisson counters of means \(a\) and \(b\), by the multinomial mass formula. Conditioning on \(S=r\) does not change this limit. To see it, fix all \(2M\) counts, of total \(J\). The remaining sum comes from \(n-J\) iid samples in \(\{M,\ldots,n-1-M\}\) with the restricted normalized law; which labels land in each particular end bin does not affect the sum. Removing these bins changes one-sample mean by \(O(1)\) and variance by \(O(n)\) for fixed \(M\); the known end contribution is \(O(n)\). Therefore the remaining target is still \(o(n^{3/2})\) from its conditional mean, its variance is equivalent to \(n\operatorname{Var}X_1\), and the ratio of this exact mass to \(\Pr(S=r)\) tends to 1 by the local-limit fact. Pointwise conditional convergence of the mass functions gives convergence of the whole finite count vector, because the limiting product Poisson law has total mass 1.

Only the first and last \(M\) constraints matter, with \(M\) then tending to infinity. Indeed for \(j\le n/2\), failure at \(j\) is \(B_j=\#\{i:X_i<j\}<j\). By (2) its binomial mean is at least \((1+c)j\), so the probability is at most \(e^{-c'j}\). On this event at least \(n/2\) samples are outside those bins. Reveal which samples are in the first \(j\) bins and their values; the unrevealed samples are iid in the last \(n-j\) bins. By the uniform maximum-atom bound, adjoining the event \(S=r\) multiplies the probability by at most \(O(n^{-3/2})\), so the same exponential estimate up to a constant holds conditional on \(S=r\). For \(j>n/2\), failure is a count exceeding \(\ell=n-j\) in the last \(\ell\) bins. That count's mean is at most \((1-c)\ell\); its exceeding \(\ell\) has probability at most \(e^{-c'\ell}\), and its exceeding \(3n/4\) has probability at most \(e^{-c''n}\). In the range up to \(3n/4\), reveal these last-bin samples and use the same local maximum bound on the at least \(n/4\) other samples in the first \(j\) bins. The exceptional larger count stays exponentially unlikely even after dividing by \(\Pr(S=r)\). Summing establishes a uniform conditional bound \(O(e^{-c'''M})+o(1)\) on a failure among the constraints with \(\min(j,n-j)\ge M\).

The limiting low-end condition for all \(j\) is \(\sum_{i=1}^j(Y_i-1)\ge0\) for independent Poisson-\(a\) variables. Starting a Galton–Watson breadth-first queue at 1 gives exactly this survival event, with probability \(1-\xi(a)\). At the high end the condition is the reverse inequality \(\sum_{i=1}^j(Z_i-1)\le0\) with independent Poisson-\(b\) variables. Let \(W\) be the supremum of this walk including time zero. By negative drift and the exponential-moment bound for its positive excursions, \(EW<\infty\), and splitting off the first step gives \(W\stackrel d=(W'+Z_1-1)_+\), \(W'\) independent and of the same law. On taking expectations, the only correction to the unreflected expression is at \(W'=Z_1=0\). Thus \(0=b-1+\Pr(W=0)e^{-b}\), and the high-end probability is \((1-b)e^b\). The two end processes are independent by the count limit. This proves (3).

## 2. Application and prior scope

For the exponential tilt used in (1), the mean of \(X/n\) decreases continuously and strictly with \(\beta\), from \((n-1)/(2n)\) to zero. Riemann sums show that the matched \(\beta_n\) stays in a compact subinterval of \((0,\infty)\) on the assumed \(r/n^2\) windows. The cumulative law at \(j\) is exactly \((1-e^{-\beta_n j/n})/(1-e^{-\beta_n})\), which has positive linear surplus over \(j/n\) in the sense of (2) uniformly on these compact tilt ranges: for a fixed positive \(\beta\) the function is strictly concave, and the difference quotient against the distance to the nearer endpoint extends continuously to strictly positive endpoint values. Along \(\beta_n\to\beta\), the two endpoint intensities are \(a=\beta/(1-e^{-\beta})\) and \(b=\beta/(e^\beta-1)\); the extinction root in (3) is exactly \(e^{-\beta}\), since \(a(1-e^{-\beta})=\beta\). The exact choice of \(\beta_n\) puts \(r=ES\), so the lattice equivalent for \(\Pr(S=r)\) and (3), with uniformity by compact subsequences, give (1). Indeed every preference word of total \(r\) has probability \(e^{-\beta_n r/n}/Z_n(\beta_n)^n\), and by Kreweras subtracting its preferences from \(\binom n2\) gives the tree inversion count. The statistic here is total preference sum/total displacement, not the maximum individual displacement.

The **unconditioned** parking probability under this geometric tilt, and thus the canonical evaluation asymptotic for \(I_n(e^{\beta/n})\), already follow from [Stepanov's 1970 sparse random-graph connectedness equivalent](https://www.mathnet.ru/php/archive.phtml?jrnid=tvp&option_lang=eng&paperid=1549&wshow=paper) and the [Mallows–Riordan connected-graph identity](https://arxiv.org/pdf/2112.03016#page=43). For \(q=e^{\beta/n}\), those identities give exactly
\[
 \Pr(G(n+1,1-q^{-1})\text{ connected})
      =(1-e^{-\beta})^n\Pr_\beta(\mathsf P).
\]
Using Stepanov at \(m=n+1,\ t=\beta/n\) recovers the same unconditioned limit \((1-e^{-\beta})(1-b)e^b\). The local coefficient requires the survival under conditioning on \(S=r\); no such inference from the unconditioned formula alone is made. [Pinsky arXiv:2509.24452](https://arxiv.org/abs/2509.24452) uses a different, nonuniform pushforward from Mallows permutations rather than an iid geometric tilt conditioned to be a parking function.
