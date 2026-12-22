# Random hulls in the cross-polytope have a one-sided Rayleigh volume window

**Scope and prior.** We sample uniformly from the entire solid cross-polytope, not its vertices or a random projection of it. [Frieze–Pegden–Tkocz (2020), Theorem 1.3](https://arxiv.org/pdf/2002.11693v2#page=3) give a sufficient number of samples \(C^d\) times the facet count for every simplicial polytope; the \(d\)-cross-polytope has \(2^d\) facets. The sharp simplex upper bound in the accompanying theorem also gives a cross-polytope upper bound at base \(2e^\gamma\) by partitioning into orthant simplices. Here we prove the matching lower threshold and, essentially more precisely, the non-Gaussian critical window. The latter is not a consequence of the simplex window. The [general Pafis depth estimates (August 2026)](https://arxiv.org/abs/2608.29972) compare to the Cramér transform of a uniform convex-body law, not the signed-exponential saddle profile calculated here. Targeted searches for this solid cross-polytope threshold, the base \(2e^\gamma\), and the explicit crossover found no exact prior.

Let \(B_1^d\) be the unit cross-polytope, \(\mu_d\) its uniform law, and \(P_N\) the hull of \(N\) independent \(\mu_d\)-samples. Put \(c_*=\log 2+\gamma\), where \(\gamma\) is Euler's constant. **Theorem.** If \(\log N=d c_*+s\sqrt{d\log d}+o(\sqrt{d\log d})\), then the captured fraction obeys
\[
  \mu_d(P_N)\ \longrightarrow\
       \begin{cases}
           e^{-s^2},&s<0,\\
           1,&s\ge0
       \end{cases}
\tag{1}
\]
in probability and every finite \(L^q\). If the normalized logarithmic size tends to \(-\infty\) or \(+\infty\), the limit is \(0\) or \(1\), respectively. Thus the leading exponential threshold is \(2e^\gamma\). The right side in (1) is the distribution function of \(-\sqrt Q\) for \(Q\sim\mathrm{Exp}(1)\); the randomness determining it comes from the independent radial slack of a uniform test point.

## 1. A homogeneous signed-exponential depth formula

Let \(E_1,\ldots,E_d,Q\) be independent mean-one exponentials and \(\varepsilon_i\) independent fair signs. Then \((\varepsilon_iE_i)_i/T\), \(T=\sum E_i+Q\), is uniform on \(B_1^d\) by the Gamma–Dirichlet change of variables, exactly as in the orthant simplex. For interior \(y\in B_1^d\), set \(a=v\cdot y\) for \(v\in\mathbb R^d\). The probability of the closed half-space through \(y\) with normal \(v\) is
\[
 P(Z_v\ge0),\qquad Z_v=\sum_i(v_i\varepsilon_i-a)E_i-aQ.
\]
The moment generating function in the direction \(v\) at argument one is finite precisely when \(1+a>|v_i|\) for all \(i\). There it is
\[
 M(v)=\mathbb E e^{Z_v}=(1+a)^{-(d+1)}
           \prod_i\left(1-\frac{v_i^2}{(1+a)^2}\right)^{-1}.
\]
Indeed each exponential signed term has mean transform \((1+a)/((1+a)^2-v_i^2)\), and \(Q\) contributes \(1/(1+a)\). Reparametrize with \(\theta=v/(1+a)\). Since \(\|y\|_1<1\), this bijects the domain with \((-1,1)^d\), with \(v=\theta/(1-\theta\cdot y)\). Define
\[
 J(y)=-\log\inf_v M(v)
 =\max_{|\theta_i|<1}\left\{-(d+1)\log(1-\theta\cdot y)
                                  +\sum_i\log(1-\theta_i^2)\right\}.
\tag{2}
\]
The maximum is attained in the interior, since the first term stays bounded at a fixed interior \(y\) and at the boundary some logarithm tends to minus infinity. For the half-space depth \(q_d(y)\), Markov's inequality at an optimizer gives \(q_d(y)\le e^{-J(y)}\) (if \(v=0\) the bound is just \(q_d(y)\le1\)).

We prove the matching uniform bound \(q_d(y)\ge c d^{-4}e^{-J(y)}\). For any direction with \(v\cdot y\le0\), the original body is symmetric, so the probability is at least \(1/2\). Otherwise tilt along this direction to make the homogeneous test variable centered. More precisely, the derivative of \(\log M(t v)\) at zero is \(-(d+1)v\cdot y<0\), and it increases strictly to positive values with limit \(+\infty\) at \(t=(\max_i|v_i|-v\cdot y)^{-1}\), since \(v\cdot y<\max |v_i|\). Thus at the unique centered tilt, rename \(t v\) by \(v\) and \(t(v\cdot y)\) by \(a>0\). Under that tilt the joint law of \(Y_i=\varepsilon_iE_i\) and \(Q\) is log-concave:
\[
  \text{density}\ \propto\
  \exp\big(v\cdot Y-(1+a)\|Y\|_1-(1+a)Q\big)\,1_{\{Q>0\}} .
\]
The variable \(Z=Z_v=v\cdot Y-a\|Y\|_1-aQ\) is concave as a function of \((Y,Q)\); its survival \(S(z)=P_{\rm tilt}(Z\ge z)\) is therefore log-concave by Prékopa applied to its convex hypograph. It is continuous by the independent \(Q\)-term.

Its variance is \(O(d^2)\). To check this uniform claim, let \(r_{i,\pm}=(1+a\mp v_i)^{-1}\), \(r_Q=(1+a)^{-1}\). Conditional on sign \(\pm\), the \(i\)-th summand is \((r_{i,\pm}-1)\) times a fresh mean-one exponential. Its tilted sign probabilities are proportional to \(r_{i,\pm}\). Write \(\bar r_i\) for the corresponding weighted average. Then \(\max_\pm r_{i,\pm}\le2\bar r_i\), and the centered condition gives \(\sum_i\bar r_i+r_Q=d+1\). The sum of the second moments of the independent summands is \(O(\sum_i\bar r_i^2+r_Q^2+d)=O(d^2)\).

Here is a general slab bound for the needed survival hypothesis. If a centered continuous variable has log-concave survival \(S\) and standard deviation \(b>0\), Jensen gives \(\log S(0)\ge\mathbb E\log S(Z)=-1\) by the probability integral transform. Put \(p=1-S(0)\). If \(p\le[16(1+b)^2]^{-1}\), then \(\mathbb E Z_+=\mathbb E Z_-\le b\sqrt p\le1/4\), so the probability of \([0,1]\) is bounded below by an absolute positive constant. Otherwise take \(L=1+b\sqrt{2/p}\), so \(S(-L)\ge1-p/2\) by Chebyshev and \(L=O((1+b)^2)\). Concavity of \(\log S\) gives \(S(1)\le S(0)e^{-p/(2L)}\) (automatic when \(S(1)=0\)); here \(\log S(-L)-\log S(0)\ge p/2\). Thus the mass of \([0,1]\) is at least \(c p/L\ge c'(1+b)^{-4}\). Applying this with \(b=O(d)\) and changing back from the tilt proves
\[
           c d^{-4} e^{-J(y)}\le q_d(y)\le e^{-J(y)}
\tag{3}
\]
uniformly on the interior: the tilted formula is \(M(v)\mathbb E_{\rm tilt}[e^{-Z}1_{\{Z\ge0\}}]\), with \(M(v)\ge e^{-J(y)}\).

## 2. Optimizing the test point and extracting the radial slack

At an optimizer of (2) put \(\lambda=(d+1)/(1-\theta\cdot y)>0\). Its first derivatives vanish, so
\[
  \frac{2\theta_i}{1-\theta_i^2}=\lambda y_i,\qquad
  \theta_i=\operatorname{sgn}(y_i)\,f(\lambda|y_i|),\qquad
  f(z)=\frac{z}{1+\sqrt{1+z^2}} .
\]
For a uniform test point \(y_i=\varepsilon_i E_i/T\) the coordinates are all nonzero almost surely. Set \(\tau=\lambda/T\) and \(g(t)=\sqrt{1+t^2}-t\). The identity \(\lambda(1-\theta\cdot y)=d+1\), and \(t(1-f(t))=1-g(t)\), give exactly
\[
                        \tau Q=1+\sum_{i=1}^{d}g(\tau E_i).
\tag{4}
\]
The left side increases and the right decreases, giving a unique positive solution, without ambiguity about which stationary point was used. By \(1-f(t)^2=2 f(t)/t\), and \(-\log f(t)=h(t):=\operatorname{arsinh}(1/t)\), at this solution (2) becomes
\[
 J(y)=d\log2-\sum_i\log E_i
       +\log\tau+(d+1)\log\frac{T}{d+1}-\sum_i h(\tau E_i).
\tag{5}
\]

Let \(L_d=\sqrt{d\log d}\). For a mean-one exponential \(E\) and \(t\to\infty\),
\[
 \mathbb E g(tE)=\frac{\log t}{2t}+O(t^{-1}),\qquad
 \mathbb E h(tE)=\frac{\log t}{t}+O(t^{-1}),\qquad
 \mathbb E[g(tE)^2+h(tE)^2]=O(t^{-1}).
\]
Indeed \(g(u)=1/(2u)+O(u^{-3})\) and \(h(u)=1/u+O(u^{-3})\) at infinity, while both and their squares are integrable near zero (only \(h\) has a log singularity). Substitute \(u=tE\); \(\int_1^\infty e^{-u/t}\,du/u=\log t+O(1)\). Consequently, for each fixed \(k>0\),
\[
 L_d^{-1}\sum_i g(k L_d E_i)\ \longrightarrow\ \frac{1}{4k},\qquad
 L_d^{-1}\sum_i h(k L_d E_i)\ \longrightarrow\ \frac{1}{2k}
\]
in probability, by the second moment bounds. Both convergences are uniform on each compact interval of \(k>0\): the random functions are decreasing and the limiting functions continuous, so squeeze between an arbitrarily fine fixed grid. Couple the test-point representations with the same \(Q\) for all \(d\). With arbitrarily high probability \(Q\) is in a fixed compact subinterval of \((0,\infty)\), so (4) and the uniform approximation on a suitable compact interval of \(k\) yield \(\tau/L_d-1/(2\sqrt Q)\to0\) in probability. It follows that \(L_d^{-1}\sum h(\tau E_i)\to\sqrt Q\) in probability. The centered sum of \(\log E_i\) is \(O_{\mathbb P}(\sqrt d)\); the same is true of \((d+1)\log(T/(d+1))\), since \(T\) is a sum of \(d+1\) exponentials, and \(\log\tau=O_{\mathbb P}(\log d)\). Thus
\[
                  \frac{J(Y)-d(\log 2+\gamma)}{L_d}\ \Longrightarrow\ -\sqrt Q .
\tag{6}
\]

## 3. From deterministic depth to the sample hull

For \(\log N=d c_*+O(L_d)\), use the deterministic inner and outer sets \(J\le\log N\mp10\log d\). Outside the outer set, the probability of membership of a fixed point is at most \(N e^{-J}\le d^{-10}\), by the upper bound in (3). Inside the inner set, (3) gives depth at least \(c d^6/N\). The facet estimate
\[
     P(y\notin P_N)\le 2\binom{N}{d}(1-q_d(y))^{N-d}
\]
then tends uniformly to zero, since its log is at most \(O(d\log N)-c'd^6\). The estimate is the elementary [Frieze–Pegden–Tkocz half-space transfer, Lemma 3.1](https://arxiv.org/pdf/2002.11693v2#page=13), or follows by conditioning on each candidate \(d\)-point separating facet of the hull and requiring all other samples to avoid its side containing \(y\). Fubini gives vanishing expected symmetric-difference mass from the deterministic set \(J\le\log N\), because the shell between the bounds has width \(O(\log d)=o(L_d)\) and (6) has a continuous limit. Markov's inequality and (6) prove (1) for the actual sample hull. Its volume fraction is bounded by one, giving all finite \(L^q\); monotonicity in sample size gives the two infinite-\(s\) limits.
