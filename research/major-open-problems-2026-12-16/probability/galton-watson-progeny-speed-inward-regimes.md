# Two inward-bias regimes of the Galton–Watson progeny-speed comparison

**Prior and scope update.** This restricted-regime proof is retained for its elementary criteria. [Ma–Astra (November 2026), §6.2 and Lemma 2.3](https://hexagonmath.org/pdf/2611.00735v1) already give the more general positivity and fixed-point uniqueness. The [credited full-bias comparison](galton-watson-progeny-speed-full-comparison.md) handles the remaining intermediate regime for actual escape laws; the abstract obstruction below still applies to arbitrary laws on the unit interval.

**Theorem.** Let distinct probability laws \(P_1,P_2\) of finite mean on the positive integers satisfy \(P_1\ge_{\rm st}P_2\). For the Galton–Watson walks with parent edge weight \(\lambda\), child edge weights 1, and both walks transient (that is, \(0<\lambda<\mathbb E_{P_2}Z\)), the speed comparison is strict in each of the following ranges:

1. All \(\lambda\ge2\), with no extra hypothesis.
2. All \(1<\lambda<2\) if \(P_2([2,\infty))=1\) (and then the same holds for \(P_1\)).

Combined with the outward theorem, this answers the fixed-bias Ben Arous–Fribergh–Sidoravicius progeny comparison at every common transient bias if both laws have minimum offspring at least 2. For arbitrary leafless laws the only remaining common transient range is \(1<\lambda<2\) with \(P_2(1)>0\). There is no strict requirement if both walks have zero speed: if \(\lambda\ge \mathbb E_{P_2}Z\), the smaller walk has speed zero by the classical recurrence threshold and the larger walk has nonnegative speed (strictly positive when transient). This concerns fixed bias and changing law, not monotonicity in the bias.

## 1. Sufficient criterion for escape-law comparison

Set \(c=\lambda-1>0\). For a probability law \(\mu\) on \([0,1]\) not identically zero, take independent \(X,Y\sim\mu\) and define
\[
 L_x(y)=c+y+x(1-y),\quad A(x,y)=\frac{xy}{L_x(y)},\quad
 B(x,y)=\frac{x+y}{2L_x(y)},\quad
 q_\mu=\frac{\mathbb E A(X,Y)}{\mathbb E B(X,Y)} .
\]
When \(\mu\) is the escape law of either tree at this common transient bias, [Aïdékon's Theorem 1.1](https://arxiv.org/pdf/1111.4313), conditional exchangeability of the \(Z+1\) escapes in its denominator, and \(S=\lambda X/(1-X)\) give \(v=q_\mu/(2-q_\mu)\) as in the companion outward theorem. In the present regime \(L_x(y)\ge c>0\), so all quantities are bounded. The speed is increasing as a function of \(q_\mu\).

For \(h_a=\mathbb E[Y/L_a(Y)]\) and \(\mu\) supported on \([a,1]\), we have the useful estimate
\[
 q_\mu\le (c+1)h_a=\lambda h_a.
 \tag{1}
\]
Indeed \(A(X,Y)\le XY/L_a(Y)\), while \(\mathbb E B(X,Y)=\mathbb E[X/L_X(Y)]\ge \mathbb E[X]/(c+1)\), and \(X,Y\) are independent.

Write
\[
 G_{\mu}(x)=\mathbb E_Y[(A-q_\mu B)(x,Y)],\qquad
 2G'_\mu(x)=\mathbb E_Y\frac{N_\mu(Y)}{L_x(Y)^2},\qquad
 N_\mu(y)=2y(c+y)-q_\mu(c+y^2).
 \tag{2}
\]
The polynomial \(N_\mu\) is increasing on \([0,1]\), since \(0<q_\mu\le1\). If the derivative in (2) is strictly positive at \(a\), it stays positive for all \(x\ge a\): under the probability obtained by tilting \(\mu\) by \(L_a(y)^{-2}\), the two functions \(N_\mu(y)\) and \([L_a(y)/L_x(y)]^2\) are both increasing. (Indeed \((1-y)/L_a(y)\) decreases.) Their product therefore has expectation at least the product of their expectations, strictly positive by the premise and the positive second expectation.

If this test holds for every law in \([a,1]\) not identically zero, it implies strict order of the \(q_\mu\)'s for any strictly stochastically ordered such pair. To see it, interpolate \(\mu_t=(1-t)\mu_-+t\mu_+\). Differentiating the quotient of the two product-law integrals gives
\[
 \frac{d}{dt}q_{\mu_t}
 =\frac{2}{\mathbb E_{\mu_t\otimes\mu_t}B}
   \int G_{\mu_t}(x)\,d(\mu_+-\mu_-)(x)>0 .
\]
The strict inequality follows by evaluating the difference in an ordered coupling, \(X_+\ge X_-\) and \(\mathbb P(X_+>X_-)>0\), and using strict increase of \(G_{\mu_t}\). The two tree escape laws do have such a coupling: monotone i.i.d. offspring couples along shared Ulam–Harris labels give ordered finite-generation escape probabilities, hence ordered true escapes in the limit. On the positive-probability event of strict root offspring increase, the added child has positive escape almost surely by transience (at the larger law), ensuring strictness of the first-step recursion at the root.

## 2. Large inward bias: \(\lambda\ge2\)

Use \(a=0\). For \(y>0\),
\[
 \frac{c+y^2}{(c+y)^2}<\frac1c ,
\]
because \(2cy-(c-1)y^2>0\) on \(0<y\le1\). By (1) and (2),
\[
 2G'_\mu(0)=2h_0-q_\mu\mathbb E\frac{c+Y^2}{(c+Y)^2}
 > \bigl(2-\lambda/c\bigr)h_0\ge0
\]
when \(c\ge1\). Strictness holds even at \(c=1\), because \(h_0>0\) and \(Y>0\) with positive probability. Section 1 applies.

## 3. All intermediate inward biases without unary vertices

If every vertex has at least two children and \(1<\lambda<2\), finite-generation escape recursion starting from 1 gives \(X\ge b=1-\lambda/2\), since \(2b/(\lambda+2b)=b\). Set \(a=b\in(0,1/2)\), so \(c=1-2b\) and \(\lambda=2(1-b)\). The ratio \((c+y)/L_b(y)\) is increasing in \(y\), giving
\[
 \mathbb E\frac{2Y(c+Y)}{L_b(Y)^2}
 \ge \frac{2(c+b)}{c+2b-b^2}h_b=\frac{2}{1+b}h_b .
\]
The derivative of \(f(y)=(c+y^2)/L_b(y)^2\) has the sign of \((c+b)y-c(1-b)\); thus its maximum on \([b,1]\) is attained at one of the two endpoints. Their values are \(f(b)=1/(1+b)^2\) and \(f(1)=1/\lambda\). Consequently
\[
 q_\mu\,\mathbb Ef(Y) \le h_b\max\{2(1-b)/(1+b)^2,1\}
 < \frac{2}{1+b}h_b .
\]
This proves positivity of \(G'_\mu(b)\), and the rest follows from Section 1.

## 4. Why the entire gap cannot be closed by arbitrary escape-law ordering

For any \(1<\lambda<2\), let \(\mu=(1-\varepsilon)\delta_0+\varepsilon\delta_1\). Then \(q_\mu=\varepsilon\), and
\[
 2G'_\mu(0)= -\frac{\varepsilon(1-\varepsilon)}{c}
             +\frac{\varepsilon(2-\varepsilon)}{\lambda}<0
\]
when \(\varepsilon>0\) is sufficiently small, since \(2/\lambda<1/c\). Moving the lower atom upward increases the law stochastically but decreases \(q_\mu\): the derivative at displacement zero of this two-point family is \(2(1-\varepsilon)G_\mu'(0)/\mathbb E B<0\), by differentiating both coordinates. By continuity the adverse comparison can also be chosen with both support points strictly within \((0,1)\). These are abstract escape-like laws and are not claimed realizable as Galton–Watson escapes. The gap therefore needs actual branching information or another approach.

## Primary sources and scope

Ben Arous–Fribergh–Sidoravicius, [CPAM 67 (2014), 519–530](https://arxiv.org/pdf/1111.5865), p. 2 of the preprint, ask the two-law comparison. In their convention \(\beta=1/\lambda\). [Mehrdad–Sen–Zhu (2015)](https://www.numdam.org/articles/10.1214/13-AIHP573/) gives high outward bias and, in Remark 3, some near-recurrent/separated cases, not the stated uniform inward regimes. The reduction uses [Aïdékon (2014), Theorem 1.1 and §4.1](https://arxiv.org/pdf/1111.4313) and the standard recurrence/transience and ballistic statements for the leafless tree of [Lyons–Pemantle–Peres (1996)](https://www2.math.upenn.edu/~pemantle/papers/biased.pdf); [Aïdékon's introduction and after Theorem 1.1] confirm the finite-mean assumptions, correct shared ballistic range, and recurrence notation. [Kortchemski (2026)](https://hexagonmath.org/2611.00820v1) and the concurrent works on monotonicity in \(\lambda\) ask a different question. No overlap with these two uniform inward regimes appeared in the targeted search.