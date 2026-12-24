# The terminal lattice window for vertical connectivity of random representable matroids

Research draft, 18 December 2026. A separate companion to the linear-\(k\) vertical-connectivity theorem, not a second ranking claim.

Let \(v_i\) be independent uniform vectors of \(\mathbb F_q^n\), with \(q\) fixed. Put
\[
P_n=(q^n-1)/(q-1),\qquad p=(2q-1)/q^2,\qquad
\gamma=2\log q/(-\log p),\qquad \lambda_{n,m}=\binom{P_n}{2}p^m .
\]
**Theorem.** If \(m-\gamma n\) is bounded, the number \(Z_m\) of unordered pairs of distinct hyperplanes covering \(v_1,\ldots,v_m\) satisfies
\[
 d_{\rm TV}\big(\mathcal L(Z_m),\operatorname{Poisson}(\lambda_{n,m})\big)\to0.
\]
In every fixed subsequent integer time window the law is asymptotic to the process that starts with a Poisson number of candidates and independently retains each candidate at each step with probability \(p\). Consequently the time \(T_\infty\), counted after the column process first attains rank \(n\), when there is no vertical separation, satisfies
\[
  \Pr(T_\infty\le m)=\exp(-\lambda_{n,m})+o(1)
  \quad\text{for }m-\gamma n=O(1);
\]
in particular \(T_\infty=\gamma n+O_{\mathbb P}(1)\). The infinity convention is Gao–Mausberg–Nelson's; it means vertical connectivity attains rank in the convention that caps it at rank. This is not the different \(k/n\to t<1\) entropy window.

[Kelly–Oxley 1984, Theorem 4.4](https://www.math.lsu.edu/~oxley/kelly_oxley_84.pdf#page=7), reproduced as [Gao–Mausberg–Nelson, 2024, Theorem 18(a)](https://arxiv.org/html/2404.17024v1#S1.SS3), gives the above \(\gamma\) as an upper threshold. The equivalence with the row code being intersecting is classical: disjoint supports of two independent row words are the two covering hyperplanes. For the coding upper see [Yang–Honold, *Good random matrices over finite fields*, Proposition 2](https://arxiv.org/abs/1008.3408) (the general \(k\)-wise-intersection bound). The sharp leading threshold also follows by evaluating [Mosheiff–Resch–Ron-Zewi–Silas–Wootters, Lemma 2.7 / Theorem 2.8](https://arxiv.org/pdf/1909.06430#page=16), the entropy characterization of local properties of random linear codes: for the uniform law on \(D=\{(x,y):xy=0\}\), every one-dimensional projected entropy exceeds \(\frac12\log|D|\) (see the marginals in §3), so the identity projection is limiting. The more recent [Kumar–Li–Mosheiff–Shavit 2026, Theorem 1.1 and §3](https://arxiv.org/abs/2611.07661) locates the median within (O(b)) dimensions of the optimal-cover expectation threshold for (b)-local properties; that result likewise gives no limiting Poisson law or time process. The claim here is the explicit limiting CDF and process, not abstract bounded-window threshold theory. Targeted intersecting-code and matroid searches found no exact finite-window result; no distinct novelty claim for the leading threshold alone.

## 1. The very-high-probability good event

For a normal vector \(u\ne0\) let \(W(u)=(u\cdot v_i)_{i\le m}\). Its weight is \(\mathrm{Bin}(m,1-1/q)\). There is fixed \(\delta>0\) such that with probability \(1-e^{-\Omega(n)}\) one has
\[
 \mathrm{wt}(W(u))>(1+\delta)n \quad\text{for every }u\ne0,
 \qquad
 \mathrm{wt}(W(u))\le 7m/9\quad\text{for every }u\ne0\text{ if }q=2.
\tag{1}
\]
Call this event \(G\). To prove the lower assertion, write \(b(z)=(1+(q-1)z)/q\). For \(0<z<1\), the probability per word is bounded by \(z^{-(1+\delta)n} b(z)^m\). After the union bound over \(q^n\) words, at \(z=1/q,\delta=0\) the limiting log-rate per \(n\) is zero because \(b(1/q)=p\). Its derivative in \(\log z\) there is \(-1+\gamma(q-1)/(2q-1)>0\). The inequality is equivalent to \((2q-1)\log(2q-1)>2q\log q\), true at \(q=2\) and then increasing in difference, with derivative \(2\log(2-1/q)>0\). Choose a slightly smaller fixed \(z\), then small \(\delta>0\), so the rate is strictly negative. For the binary upper assertion use the entropy tail and a union bound; \(n\log2/m\to\log2-\frac12\log3\) and \(H(7/9)<\frac12\log3\), equivalently \(3^{27}<2^4 7^{14}\). Also \((7/9)\log2<\frac12\log3\), equivalently \(2^{14}<3^9\). Reduce \(\delta\) if necessary so that \((1+\delta)/\gamma<(q-1)/(2q-1)\).

## 2. Rank-one and rank-zero dependencies

Consider a fixed ordered tuple of \(h\) distinct unordered pairs of projective normals, \(h\) fixed. As we expose all row words in the span of normals already encountered, the next pair can increase the span dimension by two, one, or zero. The respective numbers of choices for it, given all earlier normals, are \(O(q^{2n}),O(q^n),O(1)\), with constants allowed to depend on \(h,q\). For the rank-one count, choose one new vector outside the old span and use that the two normals then lie in an extension of bounded dimension.

A rank-two addition passes with conditional probability \(p^m\): its two row words are conditionally independent uniform strings. The product of count and probability is \(O(1)\) in the window. For a rank-one addition there are two cases, after scalar normalizations.

* One normal is old and nonzero. At every nonzero coordinate of its word, the fresh word must take a prescribed value. On (1), probability is at most \(q^{-(1+\delta)n}\).
* Both normals are new but proportional modulo the old span, so write them \(v+w_1,v+w_2\) with one fresh \(v\). The old difference \(u=w_1-w_2\) is nonzero, since the projective normals are distinct. Every coordinate allows one value for \(W(v)\) if \(W(u)=0\), and two if \(W(u)\ne0\). Probability is \(q^{-m}2^{\mathrm{wt}(W(u))}\). For \(q\ge3\) bound this by \((2/q)^m\); combined with \(q^n\), its log-rate per \(m\) is \(\log2-\frac12\log(2q-1)<0\). For \(q=2\), (1) gives the negative rate \((7/9)\log2-\frac12\log3\).

In these upper bounds one does **not** condition on \(G\). Multiplying by its indicator permits imposing the relevant old-word bound as an indicator measurable in the previously exposed rows; then take conditional expectation using the unconditioned fresh stochastic row. Backward induction through the tuple justifies multiplying the conditional bounds. The choices for rank-zero additions cost \(O(1)\). Consequently the total contribution to the truncated \(h\)-th factorial moment from tuples with any rank-one addition is \(o(1)\).

For a tuple with only rank-two and rank-zero additions but some rank-zero addition, expose all the rank-two pairs first. They form independent 2-dimensional blocks. Given success of these \(a\) pairs, each column in their evaluations is uniform independently on \(D^a\), \(D=\{(x,y):xy=0\}\). An additional distinct pair supported in their span cannot pass automatically on \(D^a\). Indeed let \(L_1,L_2\) denote its two nonzero row forms in block coordinates. If every support coordinate of \(L_1\) is opposite the support coordinate of \(L_2\) in the very same block, each support is a singleton and the pair is one of the existing block pairs. Otherwise choose a support coordinate for each that can be active together in \(D^a\), possibly the same coordinate. On their span both linear forms are nonzero as functionals. A vector space is not the union of two proper linear hyperplanes, so some vector has both values nonzero. Thus success after the \(a\) initial tests costs at most \((1-|D|^{-a})^m\) for this extra pair. Counting all tuples with \(a\) independent additions gives \(O(q^{2an})\) choices; using the \(p^{am}\) probability for the initial tests, the remaining exponential loss makes their contribution \(o(1)\).

## 3. Independent tuples survive truncation

The number of ordered tuples of \(h\) unordered pairs with joint normal rank \(2h\) is \((1+o(1))\binom{P_n}{2}^h\). At each fixed step the forbidden span has bounded dimension, hence its relative fraction of projective points tends to zero. Every such tuple passes with probability \(p^{hm}\). We verify uniformly that its conditioning does not destroy the high probability of (1).

Conditioning on the evaluated strings of this fixed \(2h\)-dimensional span, each one of the other projective row words is uniform, so the same exponential union bounds for (1) apply outside the span. Inside the span the column values are independent with the law uniform on \(D^h\). For a nonzero form on a single \(D\) block, using only one coordinate gives zero probability \(q/(2q-1)\) and using both gives zero probability \(1/(2q-1)\); in either case nonzero values have equal probabilities. If a distribution on \(\mathbb F_q\) has mass \(a\) at zero and equal other masses, every nontrivial additive character has expectation \((qa-1)/(q-1)\), by orthogonality. On convolution these coefficients multiply. Here the two possible nonzero-block coefficients are \((q-1)/(2q-1)\) and \(-1/(2q-1)\); every nonempty product lies between \(-1/(2q-1)\) and \((q-1)/(2q-1)\). Thus all nonzero forms on the span have zero probability between \(1/(2q-1)\) and \(q/(2q-1)\). Bernoulli tails give the lower bound (1) because \((1+\delta)/\gamma<(q-1)/(2q-1)\); in the binary case the upper nonzero probability \(2/3\) is below \(7/9\). There are boundedly many such forms, so their joint failure probability tends to zero.

Let \(Z'_m=Z_m\mathbf1_G\). By §§2–3 every fixed positive factorial moment of \(Z'_m\) is \(\lambda_{n,m}^h+o(1)\). The bounded window keeps the parameters in a compact subset of \((0,\infty)\), so by the Poisson factorial moment characterization on every convergent-parameter subsequence, and since \(\Pr(G^c)\to0\), the claimed total variation approximation follows. In particular the original \(Z_m\) itself need not have convergent high moments; rare short-row configurations are precisely why truncation is used.

## 4. Process and vertical-connectivity interpretation

With probability \(1-o(1)\) the normals of **all** surviving pairs at the beginning of any fixed window have joint rank twice their number. Indeed \(Z_m\) is tight, and for each fixed \(h\) §§2–3 show that the expected truncated count of dependent \(h\)-tuples tends to zero. Union over \(h\) up to a fixed cutoff and then send the cutoff to infinity. Subsequent columns are independent of the entire past. When the joint rank is full, evaluations of the normals on each future column are independent uniform scalar coordinates. Each covering pair then independently survives each next step with probability \(p\); no new pair can be created. This proves the finite-window process assertion.

At full rank, both sides of a vertical separation are nonspanning, so their spans extend to two distinct hyperplanes covering the configuration. Conversely such a cover gives a partition into two nonspanning parts (assign intersection points either way), hence a vertical separation, of order their sum of ranks minus \(n\) plus one. Full rank holds with exponentially high probability at the considered times since \(\gamma>1\). Thus absence of any such separation at time \(m\) is \(\{Z_m=0\}\), and remains so subsequently. This proves the stated terminal hitting law, including tightness around \(\gamma n\) by comparing the bounds at \(m=\lfloor\gamma n\rfloor\pm C\) then \(C\to\infty\). It uses no threshold hypothesis from another manuscript.
