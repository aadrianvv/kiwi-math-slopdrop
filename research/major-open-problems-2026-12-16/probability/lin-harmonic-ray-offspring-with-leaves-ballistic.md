# The harmonic-ray offspring comparison also holds with leaves throughout the ballistic phase

Let \(p=(p_k)_{k\ge0}\) be any supercritical Galton–Watson offspring law with \(p_0>0\) and finite mean \(m>1\), and condition the tree to survive. Write \(q\) for its extinction probability, \(f(z)=\sum p_k z^k\), and \(\lambda_c=f'(q)\). For every \(\lambda_c<\lambda<m\), compare the empirical offspring distributions of the \(\lambda\)-biased walk and its harmonic ray, using offspring counts in the original rooting. Both converge almost surely to deterministic laws \(\pi_{\rm walk}\) and \(\pi_{\rm harm}\), with finite means to which the corresponding empirical means converge. The ratio \(\pi_{\rm harm}(k)/\pi_{\rm walk}(k)\) is strictly increasing on the support of \(p\); in particular it is zero at \(k=0\). Thus every nontrivial increasing degree test with finite limiting expectation, including degree itself, strictly favors the harmonic ray.

[Shen Lin's final conjecture after Theorem 2](https://projecteuclid.org/journals/bernoulli/volume-25/issue-4B/Harmonic-measure-for-biased-random-walk-in-a-supercritical-GaltonWatson/10.3150/19-BEJ1106.pdf#page=3) was posed in the leafless model. This is a separate extension of its likelihood-ratio solution, and no assertion is made for the zero-speed range \(0<\lambda\le\lambda_c\). [Aïdékon, *Probab. Theory Relat. Fields* 159 (2014), Theorem 4.1 and Lemma 4.2](https://arxiv.org/pdf/1111.4313#page=11) already gives the ballistic walk-environment marginal and the needed integrability. Lin, after (7) of his [accepted preprint](https://arxiv.org/pdf/1707.01811v4#page=11), already notes that the harmonic stationary formula continues to hold with leaves. The contribution is the comparison of the two empirical laws, including unbounded first moments. 

## 1. Independent escape marks and their normalization

Under the **unconditioned** Galton–Watson law, let \(B=\beta(T)\) be the escape probability from an artificial parent, and \(B_1,B_2,\ldots\) independent copies. Precisely, the walk starts at the real root and escape means never hitting the artificial parent. Put \(S_k=\sum_{i=1}^k B_i\), with \(S_0=0\), and \(a=\lambda-1\). On extinction \(B=0\); on survival \(B>0\) by transience. For \(\lambda<1\), on survival \(B\ge1-\lambda\): along any infinite ray the walk with dead branches removed is no less likely to escape from the parent than the one-dimensional walk on that ray. This follows by Rayleigh monotonicity of escape or coupling on the infinite backbone; finite branches give excursions returning to their base and do not alter the reduced walk. Aïdékon's Lemma 4.2 gives
\[
                        {\mathbb E}[{\bf1}_{\{B>0\}}/(a+B)]<\infty .
\tag{1}
\]
Thus \(a+B>0\) almost surely on \(\{B>0\}\); no statement of that sign is needed on \(\{B=0\}\).

Define
\[
  h_k={\mathbb E}\left[\frac{B S_k}{a+B+S_k};\,B>0\right],
  \qquad
  w_k=(\lambda+k){\mathbb E}\left[\frac{B}{a+B+S_k};\, B>0\right].
\tag{2}
\]
All fractions are set to zero on \(B=0\); this agrees with the survival-weighted stationary formulas even when a denominator there is zero. Then \(h_0=0\), \(h_k>0\) for \(k\ge1\), and \(w_k>0\) for all \(k\ge0\). The sequence \(h_k\) is bounded by 1. To see the boundedness of \(w_k\), for \(\lambda\ge1\) use the symmetry of \(k+1\) iid escape variables to get \(w_k\le(\lambda+k)/(k+1)\), since the ratio with the sum of all variables as numerator is at most 1 (zero if all variables are zero). For \(\lambda<1\), let \(J=\#\{i\le k:B_i>0\}\sim\operatorname{Bin}(k,1-q)\). On \(J>0\) the denominator in (2) is at least \((1-\lambda)J\). We have \(\mathbb E[{\bf1}_{J\ge1}/J]\le2\mathbb E[1/(J+1)]\le2/((1-q)(k+1))\), by the binomial identity obtained by integrating \((q+(1-q)x)^k\) on \([0,1]\). The \(J=0\) term is bounded by \((\lambda+k)q^k\mathbb E[{\bf1}_{\{B>0\}}/(a+B)]\). This proves \(w_k\) bounded at fixed \(\lambda,p\). Thus the normalized weights \(p_k h_k/\bar h,\ p_k w_k/\bar w\) have finite means, using only \(m<\infty\).

## 2. Identification with almost-sure empirical limits

For harmonic choices, write \(C(T)=\sum_i\beta(T_i)\), with \(T_i\) the child trees. The transition on surviving trees selects child \(i\) with probability \(\beta(T_i)/C(T)\). The density \(\kappa(C(T))\) against unconditioned GW, where
\[
        \kappa(x)={\mathbb E}\left[\frac{B x}{a+B+x};B>0\right],
\]
is Lin's harmonic stationary density, up to normalization; take \(\kappa(0)=0\). Here is a direct check when leaves are present. The escape recurrence is \(\beta(T)=C(T)/(\lambda+C(T))\). It implies that \(\beta(T)C(U)/(a+\beta(T)+C(U))\) is symmetric in \(T,U\) (use a zero convention if either tree dies; otherwise multiply the denominator by \(\lambda+C(T)\)). In the stationarity calculation conditional on \(k\) children, the outgoing weighted test \(F\) has expectation
\[
  k\,\mathbb E\left[\frac{B B_1 F(T_1)}{a+B+S_k}\right]
  =\mathbb E\left[\frac{B_1(B+B_2+\cdots+B_k)F(T_1)}{a+B+S_k}\right],
\]
where all null terms are zero, by exchangeability of the \(k\) copies other than \(B_1\) in the denominator. Average in \(k\) and apply the symmetry just noted. This gives \(\mathbb E[\kappa(C(T_1))F(T_1)]\), and proves stationarity. Its normalized measure is equivalent to GW conditioned on survival, since its density is positive on survival.

The descendant chain with this stationary law is ergodic. Indeed, for an invariant event of the stationary path let \(u(T)\) be its conditional probability given the initial state. The Markov property gives \(u=Pu\); stationary Jensen equality for \(u^2\) gives \(u(T)=u(T_i)\) for every child with positive transition weight, almost surely. Under GW, on a positive-probability event there are at least two surviving children, whose subtrees, conditional on their survival and the offspring number, are independent with the GW survival law. By equivalence, the same \(u\)-equality holds there, so \(u\) is constant on the surviving law. Martingale convergence of the conditional probabilities of the invariant event given longer path prefixes now gives probability 0 or 1. This proves ergodicity and, by Birkhoff and equivalence, the actual harmonic ray has limiting empirical law \(p_k h_k/\bar h\) and convergent first moment.

For the trajectory, Aïdékon's Theorem 4.1, (4.14) gives the one-time limiting offspring law \(p_k w_k/\bar w\) in the ballistic regime, under survival, for the walk reflected at the artificial parent. To get the time-empirical law, use the standard annealed regeneration blocks cited there before Lemma 3.3: apart from the first block, the segments are iid under the no-return law at a fresh regenerative root, and have finite mean time length \(L\) in the ballistic interval. A block reward for a function of the offspring counts only uses degrees of vertices visited before the next block endpoint, so it is a regenerative reward; do not include the next fresh endpoint's degree in the old block. For a bounded test, the renewal-reward strong law gives convergence to expected block reward divided by \(L\). Bounded convergence and Cesàro averaging of the one-time laws identify this constant as the expectation under \(p_k w_k/\bar w\). Taking truncated degrees \(k\wedge j\) and increasing \(j\) shows by monotone convergence that the unbounded degree block reward has expectation \(L\sum k p_k w_k/\bar w<\infty\). The renewal-reward strong law therefore gives the first moment as well (the last incomplete block is bounded by its total reward, which is \(o(n)\) by integrability). The reflections at the single artificial parent insert only finitely many two-step excursions at the true root: the true walk is transient, and there are geometrically many repetitions per visit before going to a child. Deleting these delays gives exactly the ordinary-root convention and does not change any limiting occupation. This proves the claimed empirical identification along the actual walk on survival.

## 3. The tilt comparison with a zero escape atom

Let \(\phi(t)=\mathbb E e^{-t B_1}\), \(\psi(t)=\mathbb E[B_1e^{-tB_1}]\), and \(g(t)=\mathbb E[B e^{-t(a+B)};B>0]\). By (1), \(g\) is integrable; it is positive on \([0,\infty)\). For \(k\ge1\), Tonelli applied on \(B>0\) gives
\[
   \frac{h_k}{w_k}
   =\frac{k}{\lambda+k}\,
      \frac{\int_0^\infty g(t)\phi(t)^k
                     [\psi(t)/\phi(t)]\,dt}{\int_0^\infty g(t)\phi(t)^k\,dt}.
\tag{3}
\]
The atom at zero in \(B_1\) does not disrupt any step: \(\phi>0\) is decreasing, \(\psi/\phi>0\) is decreasing because its derivative is minus the tilted variance, and raising \(k\) tilts the \(t\)-law in (3) by the decreasing function \(\phi(t)\). For two decreasing functions their covariance is nonnegative, so the integral ratio in (3) is nondecreasing. The prefactor is strictly increasing in \(k\) and the ratio positive. At \(k=0\) the ratio is zero; after normalizing both degree laws the likelihood ratio is therefore strictly increasing on the support of \(p\). As in the leafless proof, take covariance against \(\pi_{\rm walk}\) to deduce all strict nonconstant increasing tests and the mean inequality. No independence of the walk and its own loop-erased ray is needed.