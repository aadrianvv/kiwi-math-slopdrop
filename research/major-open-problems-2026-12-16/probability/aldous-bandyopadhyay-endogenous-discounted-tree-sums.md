# Endogenous nonminimal discounted tree sums: a counterexample to Aldous–Bandyopadhyay Conjecture 34

**Theorem.** Fix any \(0<c<1\). Let \(N\) have the Sibuya offspring law with probability generating function \(g(s)=1-(1-s)^c\), and let \(\eta\) be an independent \({\rm Bernoulli}(1/2)\) variable. In the discounted-tree RDE
\[
 X\ \overset d=\ \eta+c\max_{1\le i\le N}X_i
\]
the lower solution is bounded. The homogeneous RDE \(W\overset d=c\max_{1\le i\le N}W_i\) has the standard exponential law as a fixed point. For this homogeneous law, **every** member \(\mu_a=\lim_{n\to\infty}T^n({\rm Law}(aW))\), \(a>0\), of the family in Corollary 33 has an endogenous invariant recursive tree process. The \(\mu_a\) are mutually distinct, and they differ from the lower solution. All offspring counts are finite almost surely, all present edges have the same strict discount \(c\), and the additive noise is nonconstant and bounded.

**Exact target and prior.** Aldous and Bandyopadhyay, [A survey of max-type recursive distributional equations](https://projecteuclid.org/journals/annals-of-applied-probability/volume-15/issue-2/A-survey-of-max-type-recursive-distributional-equations/10.1214/105051605000000142.pdf#page=30), Ann. Appl. Probab. 15 (2005), 1047–1110, §4.4, p.1075, Conjecture 34 says the invariant RTP associated with \(\mu_a\) is **not** endogenous for \(a>0\) under Corollary 33 and (39). The former assumes finiteness of the lower discounted sum and a nonzero homogeneous fixed point; (39) asks that \(\eta\) be independent of the edge weights and that zero belong to its support. The optional sufficient hypotheses of Theorem 32 are not part of that conjecture. In particular §4.4 allows random \(N\le\infty\); here \(N<\infty\) a.s. but \(\mathbb EN=\infty\).

The double-exponential growth of infinite-mean Galton–Watson populations is classical: [Darling (1970)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/galtonwatson-process-with-infinite-mean/B7668B29E735C3A59B7A670C7205EC38), [Seneta (1973)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/simple-branching-process-with-infinite-mean-i/C8948FEDCF18F777F0F8CE83A8F57C5C), and [Davies (1978)](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/simple-branching-process-a-note-on-convergence-when-the-mean-is-infinite/0DF13D86166927F84977746BFD9E72BF). For the Sibuya case specifically, [Huillet (2016), §1.2, pp.183–184](https://www.sciencedirect.com/science/article/pii/S0377042715004835/pdf#page=4) records the exact generating-function iterates and exponential limit, including almost-sure convergence. [Hénard (2015), Proposition 3.8 and proof](https://projecteuclid.org/journals/annals-of-applied-probability/volume-25/issue-5/The-fixation-line-in-the-Lambda-coalescent/10.1214/14-AAP1077.pdf#page=22) gives the corresponding continuous-time calculation using the same zero–one martingale argument; its time-\(-\log c\) skeleton has the same offspring law. We include an elementary exact derivation to make the dependence on the offspring innovations explicit. The counterexample uses the classical growth variable as the endogenous boundary in the **inhomogeneous** discounted sum. [Aïdékon, Hu and Shi, Boundedness of discounted tree sums](https://arxiv.org/abs/2409.01048) treats the different finiteness problem OP31, not this endogeny assertion. Focused exact-title, conjecture-number, and branching-law searches located no prior directly giving this counterexample; the underlying branching limit is not a novelty claim.

## 1. Endogenous exponential boundary

The expansion \(1-(1-s)^c=\sum_{k\ge1}(-1)^{k-1}\binom ck s^k\) has strictly positive coefficients and sum one. Thus \(1\le N<\infty\) a.s.; \(g'(s)\uparrow\infty\) at \(1\). Put independent copies \(N_v,\eta_v\) on all Ulam–Harris vertices and retain children \(v1,\ldots,vN_v\). Each retained rooted subtree has nonempty finite generations. Write \(D_n(v)\) for its number of vertices at generation \(n\) from \(v\), with \(D_0(v)=1\). The weights are \(c\) on present edges and zero on unused edges, so the offspring counts are part of the driving innovations.

For \(x>0\), define
\[
 q_n=e^{-x/c^n},\qquad M_n(v,x)=(1-q_n)^{D_n(v)}.
\]
With respect to the filtration revealing offspring up to but not including generation \(n\) of the subtree, \(D_n(v)\) is known, and
\[
 \mathbb E[M_{n+1}(v,x)\mid {\cal F}_n(v)]
   =g(1-q_{n+1})^{D_n(v)}
   =(1-q_n)^{D_n(v)}.
\]
Thus \(M_n\) is a bounded martingale with mean \(1-e^{-x}\). Also, since \(g^{\circ n}(s)=1-(1-s)^{c^n}\),
\[
 \mathbb E[M_n(v,x)^2]
   =1-(2q_n-q_n^2)^{c^n}
   =1-e^{-x}(2-q_n)^{c^n}
   \longrightarrow 1-e^{-x}.
\]
Consequently the almost-sure limit takes only the values zero and one, with probability \(1-e^{-x}\) of being one.

Take the common event for all vertices and positive rational \(x\). The limit as a function of rational \(x\) is nondecreasing. Let \(W_v\) be the infimum of those rational \(x>0\) for which it is one. For rational \(r<W_v\) the limit is zero, and for rational \(r>W_v\) it is one. By squeezing between rational thresholds above and below \(x\), \(\mathbb P(W_v\le x)=1-e^{-x}\) for all \(x\ge0\); hence \(0<W_v<\infty\) a.s. Taking logarithms in \(M_n(v,r)\), using \(-\log(1-e^{-r/c^n})\sim e^{-r/c^n}\), shows that \(D_n(v)e^{-r/c^n}\) tends to infinity if \(r<W_v\) and to zero if \(r>W_v\). Therefore
\[
  W_v=\lim_{n\to\infty}c^n\log D_n(v).
\]
Since \(D_{n+1}(v)=\sum_{i=1}^{N_v} D_n(vi)\), the difference of \(\log D_{n+1}(v)\) and \(\max_{i\le N_v}\log D_n(vi)\) is between zero and \(\log N_v\). This proves, simultaneously at all vertices,
\[
  W_v=c\max_{i\le N_v} W_{vi}.
\]
The leaf variables at each deterministic generation are independent copies, independent of innovations above that generation, since they depend only on disjoint descendant subtrees. This proves both the homogeneous fixed point and the endogeny of its invariant RTP.

## 2. An endogenous family for the inhomogeneous recursion

Set \(H=(1-c)^{-1}\). For each retained path \(\pi=(v=v_0,\ldots,v_n)\), let
\[
 A_n(\pi)=\sum_{j=0}^{n-1}c^j\eta_{v_j},\qquad
 B_{a,n}(v)=\max_{\pi=(v,\ldots,v_n)}\bigl[A_n(\pi)+a c^nW_{v_n}\bigr].
\]
These are finite maxima. By the homogeneous recursion, \(\max_{\pi}c^nW_{v_n}=W_v\) for every \(n\). Each maximizing path has an extension for which the boundary term stays exactly the same while the new additive contribution is nonnegative, so \(B_{a,n}(v)\) increases in \(n\). For \(a\ge0\),
\[
   aW_v\ \le B_{a,n}(v)\ \le aW_v+H.
\]
Let \(B_a(v)\) be its limit. The decomposition at the first edge gives
\[
   B_{a,n+1}(v)=\eta_v+c\max_{i\le N_v} B_{a,n}(vi).
\]
Since \(N_v<\infty\) a.s., the limit gives the same recursion for \(B_a(v)\). Subtree measurability gives the defining independence of the invariant RTP: at deterministic depth \(n\), the states on that level depend only on independent descendant innovations and are independent of innovations at depths strictly less than \(n\). Equivalently one can work on the full Ulam–Harris tree with zero weights on missing edges, and then restrict to the retained offspring. In particular the root state is a measurable function of the original innovations \((\eta_v,N_v)\), with no extra boundary randomness.

At level \(n\) of the truncated construction, the variables \(aW_{v_n}\) are i.i.d. with law \({\rm Law}(aW)\), independent of the data at levels \(<n\). Iterating the preceding finite recursion therefore gives \(B_{a,n}(\varnothing)\sim T^n({\rm Law}(aW))\). Thus \(B_a(\varnothing)\) has precisely the specified \(\mu_a\); it is not an unrelated fixed point. For \(a=0\), every finite path extends to an infinite path and the omitted reward tail is at most \(Hc^n\), so the limit is the lower discounted sum (36) and is at most \(H\) deterministically. This checks its finiteness and the remaining hypotheses.

For \(a>0\), \(aW_v\le B_a(v)\le aW_v+H\) gives an unbounded law and the exact logarithmic tail rate
\[
  \lim_{z\to\infty}z^{-1}\log\mathbb P(B_a(v)>z)=-1/a.
\]
The \(\mu_a\) for \(a\ge0\) are therefore all distinct. This falsifies Conjecture 34 as stated. In particular, it does not rely on a deterministic zero reward, an offspring count infinite at a vertex, unit edge weights, or a divergent lower solution. It does not assert a counterexample under an extra finite-mean offspring restriction.
