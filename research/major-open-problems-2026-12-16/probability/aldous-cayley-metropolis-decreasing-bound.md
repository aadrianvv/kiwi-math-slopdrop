# A decreasing relaxation bound for Aldous's geometrically stopped proposal

Let \(G\) be a finite connected simple \(d\)-regular graph, \(o\) any vertex, and \(P\) its simple random-walk matrix. Start a walk \(X_j\) at \(o\) and let \(K\) be independent with \(\mathbb P(K=k)=p(1-p)^k\), \(k\ge0\), \(0<p<1\). Write \(\pi_p\) for the law of \(X_K\). Let \(\tau(p)\) be the reciprocal of the ordinary spectral gap \(1-\lambda_2\) of the Metropolis chain with proposal \(P\) and target \(\pi_p\); this is also the relaxation time of its generator \(P_{\mathrm{MH}}-I\).

**Theorem.** Uniformly in the graph and the root,
\[
 \boxed{\displaystyle \tau(p)\le
 \frac{d+1-p}{(1-\sqrt{1-p})^2}\le \frac{4(d+1)}{p^2}.}
 \tag{1}
\]
The displayed first envelope is decreasing in \(p\), depends only on \(p\) and the graph degree, and tends to \(d\) as \(p\uparrow1\).

This answers the third displayed item (the page repeats the label (ii)) of [Aldous's Metropolis on Cayley graphs problem, March 2009](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html), asking for a decreasing bound in \(p\) in terms of familiar graph parameters. The bound does not require interpreting the undefined \(\tau(\infty)\) in the question, and applies beyond Cayley graphs. [Ferudun (2026), §1.1 and Remark 7.1](https://eulersolve.org/papers/amr-096-0008/paper.pdf#page=15), gives negative answers to the other two displayed questions under the natural readings, and explicitly leaves this decreasing-bound item unanswered; his quoted comparison with \(\max\pi_p/\min\pi_p\) is not decreasing. The upper estimate here is distinct from those earlier negative conclusions.

## Proof

Put \(a=1-p\) and \(r=\sqrt a\). Let \(f\) be a real function on vertices and \(\delta_j=f(X_j)-f(X_{j-1})\). For each \(k\), weighted Cauchy–Schwarz gives
\[
 \Big(\sum_{j=1}^k\delta_j\Big)^2
 \le \left(\sum_{j=1}^k r^{k-j}\right)
      \sum_{j=1}^k r^{-(k-j)}\delta_j^2
 \le \frac1{1-r}\sum_{j=1}^k r^{-(k-j)}\delta_j^2.
\]
The bound includes \(k=0\) by empty sums. Since
\(\sum_{k\ge j}p a^k r^{-(k-j)}=p a^j/(1-a/r)\), averaging over the independent time yields
\[
 \operatorname{Var}_{\pi_p} f
 \le\mathbb E (f(X_K)-f(o))^2
 \le\frac{a}{(1-\sqrt a)^2}
   \sum_{x,y}\pi_p(x)P(x,y)(f(y)-f(x))^2.
 \tag{2}
\]
The last equality of weights uses \(\sum_{j\ge1}p a^{j-1}\mathbb P(X_{j-1}=x)=\pi_p(x)\).

The resolvent identity \(\pi_p=p\delta_o+a\pi_pP\) implies \(\pi_p(y)\ge a\pi_p(x)/d\) along any edge \(\{x,y\}\), and also the same inequality with the endpoints reversed. Thus on each edge \(a\max(\pi_p(x),\pi_p(y))\le d\min(\pi_p(x),\pi_p(y))\). Since \(P\) is symmetric, pairing the two orientations gives
\[
 a\sum_{x,y}\pi_p(x)P(x,y)(f(y)-f(x))^2
 \le(d+a)\sum_{\{x,y\}}P(x,y)\min(\pi_p(x),\pi_p(y))(f(y)-f(x))^2.
\]
The last sum is exactly the Metropolis Dirichlet form, with each unordered edge counted once. Combining with (2) gives the first bound of (1) by the variational characterization. The second uses \(1-\sqrt{1-p}=p/(1+\sqrt{1-p})\), and the numerator and denominator of the first show its monotonicity. This proves the theorem.

**Scope and lower comparison.** This is the usual, not the absolute, spectral gap. In fixed-degree Cayley expanders the small-\(p\) exponent is necessary: [Ferudun, Corollary 1.5 and its proof in §5.3](https://eulersolve.org/papers/amr-096-0008/paper.pdf#page=12) take \(p=1/t\), with \(t\asymp\log|G|\) under a uniform two-sided nontrivial spectral gap, and obtain \(\tau(p)\gtrsim(\log|G|)^2\). With (1) this gives the order \(p^{-2}\) along that regime. The limit \(d\) of the envelope as \(p\uparrow1\) also equals the actual limit on Cayley graphs by Ferudun's Theorem 1.2. The two statements do not assert simultaneous sharpness in both \(d\) and \(p\) in every range, nor a universal-constant comparison to \(\tau(0)\).
