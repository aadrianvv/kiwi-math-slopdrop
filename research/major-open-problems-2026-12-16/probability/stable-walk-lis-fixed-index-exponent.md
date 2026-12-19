# The LIS has a deterministic power exponent for every symmetric stable walk of index at most one

Let \(S_0=0,S_1,\ldots\) have iid real increments with characteristic function \(e^{-|u|^\alpha}\), \(0<\alpha<2\). Write \(L_N(r)\) for the largest number of the first \(N\) positions in time order with each successive increase at least \(r>0\). For \(r=0\) use the ordinary increasing subsequence, denoted \(L_N\). These continuous increment laws have no ties among distinct positions almost surely, so the strict and weak ordinary conventions agree. Put \(b_N(r)=\mathbb E L_N(r)\) and \(b_N=b_N(0)\).

**Theorem.** For every \(0<\alpha\le1\) there is a deterministic \(\beta_\alpha\in[1/2,1)\) such that
\[
  \lim_{N\to\infty}\frac{\log b_N}{\log N}
   =\lim_{N\to\infty}\frac{\log L_N}{\log N}
   =\beta_\alpha
   \qquad\text{almost surely for the random limit}.             
\]
For \(0<\alpha<1\), \(b_N\le C_\alpha N^{\beta_\alpha}\log(2+N)\); at \(\alpha=1\) this upper bound uses \(\log^2(2+N)\). At every fixed \(0<\alpha<2\), the same deterministic limit assertion holds for \(L_N(r)\) for every fixed \(r>0\), is independent of \(r\), and its mean has a constant-factor upper bound \(b_N(r)\le C_{\alpha,r}N^{\beta_\alpha^{\rm gap}}\). For \(\alpha\le1\), \(\beta_\alpha^{\rm gap}=\beta_\alpha\). No equality for the ordinary score at \(1<\alpha<2\), no value of \(\beta_\alpha\) (in particular the Cauchy exponent), and no exact leading coefficient is claimed here.

**Positioning.** [Pemantle–Peres, *Non-universality for longest increasing subsequences of random walks*, §6, Theorem 6.1](https://arxiv.org/pdf/1602.02207#page=9) prove a lower power strictly larger than \(1/2\) for sufficiently small stable index. Their §7 exponent-existence question is about their distinct non-Archimedean ultra-fat walk, not a literal question about this fixed-index model; the ultra-fat exponent is treated in the earlier [P5f–P5g project](https://github.com/aadrianvv/kiwi-math-slopdrop/tree/main/projects/monotone-subsequences-of-walks). [Mendonça, *Empirical scaling of the length of the longest increasing subsequences of random walks*, §3.1, Eq. (5) and Table 1](https://arxiv.org/pdf/1610.02709#page=5) studies the actual stable laws, including index \(1/2\) and Cauchy, and estimates power laws numerically. His stronger leading-equivalent prediction is not proved here. The finite-variance result of [Angel–Balka–Peres](https://arxiv.org/abs/1407.2860) is for different laws. Targeted searches did not locate the existence theorem for these fixed indices, or for the positive-gap scores. The renewal tail argument for ordinary LIS is related to Pemantle–Peres, Proposition 3.3; its translation-invariant gap variant is included below.

## 1. Tail and stable bridge inputs

For either kind of score \(Z=L_N(r)\) let \(a=\mathbb E Z\), \(u=\lceil 2a\rceil\). Stop at the first prefix reaching \(u\). It occurs by time \(N\) with probability at most \(1/2\), and that prefix score is exactly \(u\), since a new point adds at most one. If the full score is at least \(j u\), then the post-prefix score is at least \((j-1)u\); deletion preserves the gap condition, and the score is subadditive under splitting into consecutive parts. Given the stopping time and past, the post-prefix score is dominated by a fresh size-\(N\) score by independence and translation invariance. Inductively \(\Pr(Z\ge j u)\le2^{-j}\). Thus \(\mathbb E Z^2\le C a^2\) with an absolute constant, and \(\Pr(Z\ge a/2)\ge p_0>0\) by Paley–Zygmund, again with an absolute \(p_0\).

Write \(p_t\) for the density with Fourier transform \(e^{-t|u|^\alpha}\). The classical stable heat-kernel estimate (for instance [Bogdan–Grzywny–Ryznar, Corollary 23 and Eq. (2)](https://arxiv.org/pdf/1305.0976#page=17) with \(\psi(u)=|u|^\alpha\) and dimension one) and scaling give
\[
 p_t(x)=t^{-1/\alpha}p_1(t^{-1/\alpha}x),\qquad
 p_t(x)\asymp_\alpha \frac{t}{(t^{1/\alpha}+|x|)^{1+\alpha}}.       \tag{1}
\]
Choose \(A=A_\alpha\) so large that \(2\Pr(|S_1|>A)<p_0/2\). For a block of \(m\ge2\) steps take \(l=\lfloor m/2\rfloor\) and examine the first \(l\) positions (including the block start). By the preceding tail and Lévy's maximal inequality for symmetric increments, with probability at least \(p_0/2\) this prefix has a local score at least \(b_l(r)/2\) and all its positions through step \(l\) stay within \(A m^{1/\alpha}\) of its start. The latter inequality follows by reflection at the first passage of the absolute bound and \(S_l\stackrel{\rm law}=l^{1/\alpha}S_1\). Since the full \(m\) positions split into at most three intervals of length at most \(l\), \(b_l(r)\ge b_m(r)/3\).

Given a block's total displacement \(x\), the distribution of its first \(l\) increments has density relative to their unconditional law
\[
             \frac{p_{m-l}(x-S_l)}{p_m(x)}.
\]
On the stated range event this is bounded below by \(c_\alpha>0\), **uniformly in \(x\in\mathbb R\) and \(m\)**: (1), \(m-l\ge m/2\) and \(|x-S_l|\le |x|+A m^{1/\alpha}\) give this directly. In particular any block, even chosen on the basis of its endpoint increment, has probability at least \(c'_\alpha>0\) to supply a score at least \(b_m(r)/6\), all within \(A m^{1/\alpha}\) of its start, conditional on its endpoint increment. Blocks conditioned on their respective endpoint increments have the product of their bridge laws, since their increment vectors are independent. In fact only the individual conditional probabilities will be needed. Constants work equally for \(r=0\) and \(r>0\).

## 2. Inserting independent blocks into a coarse chain

For \(nm\) positions take consecutive blocks of \(m\) positions, indexed \(j=0,\dots,n-1\). Their start heights divided by \(m^{1/\alpha}\) are \(Y_j=m^{-1/\alpha}S_{jm}\). By stability \((Y_0,\dots,Y_n)\) is exactly a size-\((n+1)\) copy of the original walk. We may use the last increment at time \(nm\) to condition on the final block's endpoint; it is not itself a scored observation.

First fix \(r>0\) and all \(\alpha\in(0,2)\). On the normalized coarse walk take an optimal \(r\)-gap chain, choosing it by a deterministic finite tie rule. Retain every \(K\)-th term starting with the first, where \(K r>2A+r\) is fixed. Conditional on the entire coarse path these chosen blocks are fixed. In each successful bridge of §1 choose its rich prefix chain; all its values lie in the stated width band about its start. Any two consecutive chosen starts differ by more than \((2A+r)m^{1/\alpha}\), so all the successful local chains concatenate in time order and with gaps at least \(r\). Taking conditional expectations and then averaging proves, for a constant \(c_{\alpha,r}>0\),
\[
                     b_{nm}(r)\ge c_{\alpha,r} b_n(r)b_m(r).      \tag{2}
\]
For \(m=1\) this just uses \(b_1(r)=1\) and a smaller constant.

For the ordinary score at \(\alpha\le1\) one can thin the coarse optimum at polylogarithmic cost even without a prescribed gap. Define
\[
 B_\alpha(n)=
 \begin{cases}\log(2+n),&0<\alpha<1,\\
 \log^2(2+n),&\alpha=1.
 \end{cases}
\]
For any interval of fixed length \(2A+2\), (1) shows its expected number of visits through \(n\), from any start, is at most \(C_\alpha\) if \(\alpha<1\), at most \(C_\alpha\log(2+n)\) when \(\alpha=1\): sum \(O_\alpha(j^{-1/\alpha})\) and include the start. The same holds for any other fixed length with adjusted constants. Stopping successively at the ends of batches of twice this mean gives a geometric tail in the number of batches by the Markov property. To bound all spatial intervals simultaneously, if an interval of length \(2A+2\) has any visit, take its earliest visit \(Y_j\). All its later visits lie in \([Y_j-(2A+2),Y_j+(2A+2)]\); conditional on the path through \(j\) the same batch bound holds. Union over the \(n\) possible first indices. Consequently outside probability \(O_\alpha(n^{-3})\) every such interval contains at most \(C_\alpha B_\alpha(n)\) coarse positions, with multiplicities.

Take a maximizing ordinary coarse chain, doing so using only the normalized coarse endpoints. Retain its first value and then the first subsequent value at least \(2A+1\) above the last retained value, and so on. Every retained value accounts for at most \(C_\alpha B_\alpha(n)\) terms on the visit event. The expected retained count is at least \(c_\alpha b_n/B_\alpha(n)\), since the exceptional event contributes at most \(O_\alpha(n^{-2})\) to the original mean, which is at least one; adjust constants for finitely many small \(n\). Now bridge concatenation exactly as in (2) yields
\[
                     b_{nm}\ge c_\alpha b_n b_m/B_\alpha(n).     \tag{3}
\]
This construction conditions before examining bridge contents; it never assumes that a subsequence chosen using finer positions leaves the block paths independent.

## 3. Expected exponent, and then the almost-sure exponent

Consider any nondecreasing score mean \(a_N\in[1,N]\) satisfying \(a_{nm}\ge \zeta(n)a_n a_m\) with \(0<\zeta(n)\le1\) and \(-\log\zeta(n)=o(\log n)\). For fixed \(n\ge2\) iterate over powers of \(n\), obtaining \(a_{n^k}\ge(\zeta(n)a_n)^k\) (since \(a_1=1\)). Monotonicity between powers gives
\[
       \liminf_{N\to\infty}\frac{\log a_N}{\log N}
       \ \ge\ \frac{\log(\zeta(n)a_n)}{\log n}.
\]
Take \(n\to\infty\) along the limsup to prove existence, and the same inequality at any fixed \(n\) gives the upper envelope \(a_n\le n^\beta/\zeta(n)\) once the limit is known. Apply to (2) and (3). The gap exponent is independent of \(r>0\): if \(r_1<r_2\), retaining every \(\lceil r_2/r_1\rceil\)-th term of an \(r_1\)-gap chain gives an \(r_2\)-gap chain. For \(\alpha\le1\) the same thinning by the stable visit bound, used now at observation scale \(m=1\) and interval length \(r\), gives \(b_n(r)\ge c_{\alpha,r} b_n/B_\alpha(n)\). Therefore the ordinary and gap exponents agree.

For the almost-sure statement, Markov and Borel–Cantelli on dyadic \(N\) give the upper exponent \(\beta\) from the expectation limit. For the lower, put \(N=2^j\) and partition into \(2^{\lfloor\sqrt j\rfloor}\) consecutive blocks with \(N/2^{\lfloor\sqrt j\rfloor}\) positions each. Their scores are independent because they use disjoint sets of internal increments, regardless of starting heights. By §1 each reaches half its own mean with probability at least \(p_0\). The chance that none does is \(\le (1-p_0)^{2^{\lfloor\sqrt j\rfloor}}\), summable in \(j\). Their sizes are \(N^{1-o(1)}\), so half their means have exponent \(\beta\). The full score dominates them. Monotonicity between dyadic sizes finishes both bounds.

## 4. Nontrivial range and an explicit upper loss from one

For the ordinary score, Erdős–Szekeres in the form \(L_N^{\uparrow}L_N^{\downarrow}\ge N\) and sign symmetry give \(b_N\ge\sqrt N\). For positive gaps the same lower order follows by strict ascending ladder times. By the classical Sparre Andersen survival identity for continuous symmetric increments ([Sparre Andersen 1953](https://journals.msp.org/mscand/article/view/2938)), the first strict ascending ladder epoch has tail \(\binom{2j}{j}/4^j=O((1+j)^{-1/2})\). Thus the first \(k=\lfloor\epsilon \sqrt N\rfloor\) ladder epochs fit in the observation horizon with probability at least \(3/4\) for small absolute \(\epsilon>0\): the chance any waiting time exceeds \(N-1\) and the probability that the truncated sum exceeds \(N-1\) are each \(O(\epsilon)\). Ladder time-height pairs are iid by the strong Markov property. A ladder height has a fixed positive chance to be at least \(r\) (use a first increment at least \(r\)), so a positive fraction among those first \(k\) have such a height with probability tending to one. The latter claim is unconditional; intersect with the horizon event by the union bound. The epochs for these marked heights give a gap-\(r\) chain. Hence \(b_N(r)\gtrsim_{\alpha,r}\sqrt N\).

For a quantitative upper loss, divide \(3m\) positions into three successive blocks of \(m\). Independently in the first and third blocks, with probability at least \(p_0/2\), the score of the whole respective block is at least \(b_m(r)/2\) and the internal range relative to its start is contained in \([-A m^{1/\alpha},A m^{1/\alpha}]\). The connector from the last observation of the first block to the start of the third has \(m+1\) increments disjoint from both outer internal paths. With independent probability at least \(q_\alpha=\Pr(S_1<-4A)>0\) it drops by more than \(4A m^{1/\alpha}\). Then every position of the third block is strictly below every position of the first, so no increasing chain can use both. On the joint event the optimum in all three blocks is bounded by the sum of their individual scores minus at least \(b_m(r)/2\) (and elsewhere by their sum). Consequently
\[
       b_{3m}(r)\le (3-\eta_\alpha)b_m(r),
       \qquad \eta_\alpha=(p_0/2)^2 q_\alpha/2>0 .
\]
This estimate also applies at \(r=0\) and any \(0<\alpha<2\), without assuming existence of the exponent. Along powers of three it gives the explicit upper \(\log(3-\eta_\alpha)/\log 3<1\), and monotonicity extends it to all lengths.
