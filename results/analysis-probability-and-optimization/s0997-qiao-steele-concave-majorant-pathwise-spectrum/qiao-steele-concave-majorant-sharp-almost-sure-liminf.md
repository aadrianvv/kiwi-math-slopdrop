# Qiao–Steele's concave-majorant face count has exact liminf one half even for exponential or Gaussian increments

Research draft, 19 December 2026. A distinct pathwise companion to the [joint graph-hull CLT](../s0740-steele-joint-hull-face-count-stable/steele-random-walk-hull-joint-face-count-central-limit.md) and its [stable extension](../s0740-steele-joint-hull-face-count-stable/PROOF.md).

Let \(F_n^+\) denote the number of faces of the concave majorant of an iid atomless random walk on \([0,n]\), and let \(F_n^-\) denote the corresponding number for its negative. Subtract the increment mean, which is an affine shear and preserves the counts. Assume either positive finite variance or attraction to a nondegenerate \(\alpha\)-stable law with \(1<\alpha<2\), and let \(\rho=\lim_n\Pr(S_n>0)\in(0,1)\) after centering. Thus \(\rho=1/2\) in the finite-variance case. Then
\[
 \boxed{\quad \liminf_{n\to\infty}\frac{F_n^+}{\log n}=\rho,\qquad
              \liminf_{n\to\infty}\frac{F_n^-}{\log n}=1-\rho
             \quad\text{a.s.}\quad}
 \tag{1}
\]
In each case \(\limsup F_n^\pm/\log n\ge1\) a.s., so the corresponding strong law fails for every such law. In particular it fails for ordinary exponential, Gaussian, and bounded nondegenerate atomless increments. Under a two-sided exponential moment there is the stronger lower bound for either sign
\[
 \limsup_{n\to\infty}F_n^\pm/\log n\ \ge\
 1+\frac1{z_*-3}\ >1.66,\qquad z_*>3,\quad z_*-\log z_*=3 .
 \tag{2}
\]
This need not be the exact limsup. In all cases a simple upper bound for the top limsup is \(\rho+u_{1-\rho}\), where \(u_r>r\) solves \(u_r\log(u_r/r)-u_r+r=1\), and the corresponding bottom bound swaps \(\rho\) and \(1-\rho\). The cluster set of each normalized count is an interval from its exact liminf to its actual limsup.

**Old question and priority.** [Steele (2002), §§8–10](https://repository.upenn.edu/oid_papers/40#page=10) compares the pathwise behavior to the record process and raises the strong-law issue. [Qiao–Steele (2005), *Random walks whose concave majorants often have few faces*, pp. 97–102; §4 author draft p. 5](https://citeseerx.ist.psu.edu/document?doi=dacfa4202b1155e5a87765474db08234652af7e1&repid=rep1&type=pdf#page=5) construct a very heavy continuous law with each finite count occurring infinitely often, establish the general \(\limsup\ge1\), and explicitly single out exponentially distributed increments as a plausible well-behaved case. [Abramson–Pitman (2011), Theorem 9 and §5.2](https://arxiv.org/pdf/1011.3262#page=16) later give the one-sided half-line Poisson description and, in the finite-mean setting, an increasing divergent lower bound on \(F_n\) by stabilized faces. These inputs are prior. Formula (1) gives the exact normalized liminf in light-tailed and the stated stable classes and decides the strong-law question in the explicit exponential example; there is still a distributional law, and no assertion here outside the stated attraction/moment hypotheses. The strengthened limsup (2) uses many independent suffix tests and a separate control of the middle slopes.

## 1. Uniform stabilization of the left count and exact liminf

Write \(a(t)\) for the norming function, of index \(\lambda=1/2\) or \(1/\alpha\), and \(b(t)\) for a decreasing equivalent of \(a(t)/t\), of index \(-\gamma=-(1-\lambda)\). Use the slope block estimates of the two companions; the ingredients needed here for either signed walk are:
1. the fixed-time cycle factorial bound for a slope set \(D\), with intensity \(\sum_{\ell\le n}\ell^{-1}\Pr(S_\ell/\ell\in D)\), and the exact Poisson law with the infinite intensity for fixed positive slope sets on the half-line;
2. \(\sup_x\Pr(S_\ell\in[x,x+h])\le C(1+h)/a(\ell)\);
3. the late localization bound: for slopes at least \(b(T)\) the supports of every prefix with horizon at least \(R T\) agree with the infinite support, except with probability \(O(R^{-c})\) for some \(c>0\). In fact a single event suffices, that \(S_k<b(T)k\) for every \(k\ge R T\), since time zero is available. The \(L^q\) maximal bound \(E\max_{j\le n}|S_j|^q\le C a(n)^q\), with \(q=2\) in finite variance and \(1<q<\alpha\) in stable attraction, proves the late bound by splitting into dyadic time blocks and applying Potter to the required normalized height.

Put \(N=2^j\), \(T_N=N/(\log N)^A\), \(b_N=b(T_N)\), for a fixed sufficiently large \(A\). All top slopes beyond \(b_N\) are the same fixed half-line slopes in all prefixes \(n\in[N,2N]\), except on a summable dyadic sequence of bad events by 3. Their Poisson intensity is \((\rho+o(1))\log N\). In detail,
\[
 \sum_{\ell\le T_N}\frac1\ell \Pr(S_\ell/\ell\ge b_N)
 = \sum_{\ell\le T_N}\frac{\Pr(S_\ell>0)}{\ell}+O(1)
 =(\rho+o(1))\log N.
\]
The deleted near-zero probabilities sum to \(O(1)\) by 2: the two terms are \(C b_N\sum_{\ell\le T_N}a(\ell)^{-1}=O(1)\) by Potter, and \(C\sum 1/(\ell a(\ell))<\infty\). Above \(T_N\) the intensity is bounded by the \(q\)-moment and Potter, as \(\sum_{\ell>T_N}\ell^{-1}(\ell/T_N)^{-q(\gamma-\delta)}=O(1)\) for \(0<\delta<\gamma\). Poisson concentration gives almost-sure convergence of this count divided by \(\log N\) to \(\rho\) along dyadic \(N\); for every fixed positive fractional error the failure probability is \(N^{-c'}\).

Uniformly for \(n\in[N,2N]\), the count of slopes \(|s|\le b_N\) is \(o(\log N)\) almost surely. The same concentration bound and intensity split at \(T_N\) give fixed-time factorial intensity \(O(\log\log N)\). A count \(K\) with factorial moments \(E(K)_r\le m^r\) has \(E e^{tK}\le\exp(m(e^t-1))\) for \(t\ge0\), by the binomial expansion. Hence for any fixed \(\epsilon>0\) the tail above \(\epsilon\log N\) is \(O(\exp[-c_\epsilon\log N\log\log N])\); union bound over the \(N+1\) horizons and then Borel–Cantelli apply. Deterministic slope threshold ties are null.

It follows that the number of positive top slopes satisfies \(F_n^{+,\mathrm{pos}}/\log n\to\rho\) almost surely as \(n\) ranges over **all** integers, not merely a subsequence. There are infinitely many strict upper records: for every fixed height \(H\), the approximate scalar law gives \(\Pr(\sup_n S_n>H)\ge\rho\), and the event of unbounded positive supremum is a tail event, hence has probability one. At any strict upper record, the last upper face has strictly positive slope, and all earlier upper slopes are larger by concavity. Thus the whole count equals the positive count at these horizons. This proves the top liminf; negate the original law for the bottom.

For completeness the limsup is at least 1 by the classical finite-permutation cycle law, for example along dyadic horizons by concentration. For the upper bound, the negative-slope count has factorial intensity \(\sum_{\ell\le n}\ell^{-1}\Pr(S_\ell<0)=((1-\rho)+o(1))\log n\). Its Chernoff tail above \(u\log n\) is summable in \(n\) if \(u>u_{1-\rho}\), and the positive count has the a.s. limit just proved. Finally appending one new vertex deletes a possibly empty terminal part of the upper chain and adds at most one upper face. Thus \(F_{n+1}^+\le F_n^++1\). Upswings between any two normalized subsequential values cross each intervening threshold \(c\log n\) with overshoot at most one, giving the cluster-interval claim (and similarly for the bottom).

## 2. A strict limsup gain with an exponential moment

Normalize the centered variance to one and assume a two-sided exponential moment. For either sign, for all sufficiently small \(s>0\),
\[
 \Pr(\exists k\ge L : S_k-sk\ge0)\le e^{-c s^2L}.
 \tag{3}
\]
Indeed \(e^{t(S_k-sk)}\) is a positive supermartingale for \(t=c_0s\) with sufficiently small fixed \(c_0\), and its expectation at time \(L\) is at most \(e^{-c s^2L}\); use Ville's inequality from time \(L\).

Fix \(0<\theta<1\), \(N=2^j\), \(L=\lfloor N^\theta\rfloor\), and use right endpoints \(n_k=N+kL\), \(1\le k\le\lfloor N/L\rfloor\). Their last \(L\) increments are disjoint, and the reversed increments viewed from those endpoints have the law of the negative of the centered original increments. Put \(c_N=L^{-1/2}\log N\), \(d_N=N^{-1/2}\log N\). The upper original negative slopes in magnitude \([c_N,1]\) are the positive high-band slopes of the reflected graph. For each endpoint, extend its first \(L\) reversed increments by independent fresh increments, using independent extensions for the different endpoints. Their high-band counts \(A_k^{\mathrm{test}}\) are independent Poisson variables of mean
\(m_N=(\theta/2+o(1))\log N\): apply the intensity argument of §1 at effective time \(L/(\log N)^2\); slopes above 1 have bounded intensity. Also extend each *full* reversed graph beyond \(n_k\) by fresh increments, and use its high-band \([c_N,1]\) and middle-band \([d_N,c_N)\) counts, \(A_k^{\mathrm{true}},B_k^{\mathrm{true}}\). Jointly for each individual \(k\) these two are independent Poisson variables by disjoint slope thinning, with the same high mean \(m_N\) and middle mean \(m'_N=((1-\theta)/2+o(1))\log N\). We do not assume independence of the true pairs at different endpoints. By (3), simultaneously at all candidates all the test high counts and true high counts agree with the actual high counts, and the true middle counts agree with the actual middle counts, except with probability \(O(N e^{-c\log^2 N})\). For high counts cut at \(L\), and for true middle counts cut at \(n_k\ge N\), checking the smallest relevant slope each time. This is a summable failure on dyadic blocks.

Let \(m=\theta/2\) and choose \(u>m\) with \(I_m(u)=u\log(u/m)-u+m<1-\theta\). Set \(k_N=\lfloor u\log N\rfloor\) and \(p_N=\Pr(\operatorname{Poi}(m_N)=k_N)=N^{-I_m(u)+o(1)}\) by the single-point Stirling formula. The expected number \(D_N=\lfloor N/L\rfloor p_N\) of test candidates with this high count is a positive power of \(N\) up to \(N^{o(1)}\); independence gives at least \(D_N/2\) such candidates except with summable probability, by Chebyshev. On the other hand, the expected number of true high-count candidates for which \(|B_k^{\mathrm{true}}-m'_N|>(\log N)^{3/4}\) is at most \(D_N e^{-c\sqrt{\log N}}\) times a fixed constant, by the within-endpoint slope independence and Poisson concentration. Markov's inequality at \(D_N/4\) has summable error on dyadic \(N\). On the good coupling event at least one candidate therefore has the specified high count and a typical middle count. This argument uses no conditional independence across overlapping **true** reversed walks.

The positive-count limit in §1 contributes \(\frac12\log N+o(\log N)\) at the successful horizons. The two disjoint negative bands contribute \(u\log N+(\frac{1-\theta}{2}+o(1))\log N\). Thus the limsup is at least \(1-m+u\). Optimize this lower bound: write \(u=z m\) with \(z>1\) and choose \(m\) approaching \(1/(3+z\log z-z)\) from below. The supremum of \((z-1)/(3+z\log z-z)\) occurs at the unique \(z>1\) with \(z-\log z=3\) (the denominator-minus-\((z-1)\) times its derivative is \(3-z+\log z\)). The value there is \(1/(z-3)\). A deterministic countable sequence of strict pairs approaches the bound; intersect their probability-one events. This proves (2) and the symmetric signed statement.
