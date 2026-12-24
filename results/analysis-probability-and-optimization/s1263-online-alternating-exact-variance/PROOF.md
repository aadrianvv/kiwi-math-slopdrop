# The exact variance in Arlotto–Steele’s optimal online alternating-subsequence CLT

Research draft, 18 December 2026. Proposed proof, not externally refereed.

In [Arlotto–Steele, *Optimal Online Selection of an Alternating Subsequence: A Central Limit Theorem*, Adv. Appl. Probab. 46 (2014), p. 537](https://people.duke.edu/~aa249/Arlotto-Steele-AlternatingCLT-AAP-2014.pdf#page=2), the authors prove a CLT with variance \(\sigma^2\) for the selection count of the finite-horizon mean-optimal policy. They explicitly leave its closed form open, giving an infinite covariance series and a Monte Carlo estimate near \(0.3096\). Its value is
\[
\boxed{\displaystyle
\sigma^2=11-8\sqrt2+\frac{\log(1+\sqrt2)}{\sqrt2}
      =0.309516741155\ldots .}
\tag{1}
\]
A search for a prior evaluation of this particular variance did not locate one. The CLT, the finite-horizon optimal policies and their limiting threshold are the original authors' results; the contribution here is the exact variance evaluation.

## 1. Reduction to a reflected one-dimensional Markov reward

Use the source's uniform variables, reflected state and threshold rule (Proposition 2 and equations (34)–(35)). At each observation, with current state \(y\in[0,b]\), accept \(X\sim\operatorname{Unif}[0,1]\) if \(X\ge\max(y,a)\); on acceptance the next state is \(1-X\), otherwise the state is unchanged. Here \(0<a\le1/2\) and \(b=1-a\). Initially the source takes \(y=0\). The transition has kernel
\[
(Pg)(y)=(1-r(y))g(y)+\int_0^{r(y)}g(z)\,dz,\qquad r(y)=1-\max(y,a).
\tag{2}
\]
On \([0,b]^2\) the accepted-transition kernel is the symmetric indicator \(y+z\le1\). Hence the stationary distribution is uniform on \([0,b]\), denoted \(\pi\); (2) also minorizes Lebesgue measure on \([0,a]\). This gives geometric mixing, or one can couple two copies using the same observations: any \(X\ge b\) forces both copies to accept and to move to the same state. The count difference between a stationary start and \(y=0\) is bounded by a geometric variable with finite second moment, so it does not change the limiting variance divided by the horizon.

If \(I_i\) is the acceptance indicator and \(Y_i\) the state after observation \(i\), then in stationarity \(\mathbb E[I_i\mid Y_{i-1}=y]=r(y)\), and symmetry of the accepted-transition kernel also gives \(\mathbb E[I_i\mid Y_i=z]=r(z)\). Let
\[
\mu=\pi r=\frac{ab+(b-a)/2}{b},\qquad f=r-\mu .
\tag{3}
\]
For each lag \(k\ge1\), condition first on \(Y_i\) and use the Markov property to get
\[
\operatorname{Cov}(I_i,I_{i+k})=\langle f,P^{k-1}f\rangle_\pi .
\tag{4}
\]
Here the exponent is \(k-1\), since \(I_i\) depends on the transition *into* \(Y_i\). By geometric mixing the centered Poisson solution \(g=\sum_{j\ge0}P^j f\) is uniformly convergent, has \(\pi g=0\), and satisfies \((I-P)g=f\). Summing the absolutely convergent covariances gives the variance rate at this threshold:
\[
\sigma_a^2=\mu(1-\mu)+2\langle f,g\rangle_\pi
          =\mu(1-\mu)+2\pi(rg).
\tag{5}
\]
The original paper's Proposition 3 and equation (38), followed by the \(o(\sqrt n)\) centered \(L^2\) transfer of Lemma 8, identify this rate at the limiting threshold with the variance for the finite-horizon optimal policy in Theorem 1. The limiting threshold in Proposition 2 lies in \((0,1/3]\); its stationary rate is \(2-\sqrt2\) by the paper. Formula (3) is \(a+1/2-a/(2(1-a))\), whose unique maximum on \([0,1/2]\), of value \(2-\sqrt2\), is at \(a=1-1/\sqrt2\). Thus this is the threshold at which to evaluate (5).

## 2. Only the antisymmetric Poisson solution is needed

Put \(G(t)=\int_0^t g(z)\,dz\). The continuity of \(g\) follows also from its uniformly convergent series of continuous functions. The Poisson equation is
\[
r(y)g(y)-G(r(y))=r(y)-\mu.
\tag{6}
\]
For \(0\le y\le a\) this gives the constant \(g_0=1-\mu/b\) because \(G(b)=0\). For \(a<y<b\), \(r(y)=1-y\), so (6) expresses \(g\) as a differentiable function there. Differentiate to obtain
\[
(1-y)g'(y)=g(y)-g(1-y)-1 .
\]
Writing \(D(y)=g(y)-g(1-y)\) and applying the same identity at \(1-y\), we get
\[
D'(y)=\frac{D(y)-1}{1-y}-\frac{D(y)+1}{y},\qquad
\bigl(y(1-y)D(y)\bigr)'=-1 .
\]
Because \(D(1/2)=0\), this pins down the relevant part without solving for \(g\) itself:
\[
D(y)=\frac{1/2-y}{y(1-y)} .
\tag{7}
\]
For \(a<1/2\), using \(\int_a^b g=-ag_0\) and reflection about \(1/2\),
\[
\begin{aligned}
\int_0^b r(y)g(y)\,dy
 &= a(b-1/2)g_0+\int_a^b(1/2-y)g(y)\,dy\\
 &= a(b-1/2)g_0+\tfrac12\int_a^b\frac{(1/2-y)^2}{y(1-y)}\,dy\\
 &= a(b-1/2)g_0+\tfrac14\log(b/a)-\tfrac12(b-a).
\end{aligned}
\tag{8}
\]
The second equality symmetrizes the integral and uses (7). Thus (5) and (8) also give the variance rate for every positive fixed threshold \(a\le1/2\) (at \(a=1/2\) it is simply \(1/4\)). At \(a=1-1/\sqrt2\) we have \(b=1/\sqrt2\), \(g_0=3-2\sqrt2\), and \(b/a=1+\sqrt2\). Substitution gives (1). The zero-threshold greedy policy is not covered by this argument; in particular the family in (8) diverges as \(\tfrac12\log(1/a)\) as \(a\downarrow0\), which is not by itself a fluctuation result for the greedy policy.
