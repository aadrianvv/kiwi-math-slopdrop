# The exact unit-speed endpoint of the fast-cover exponent

Research draft, 19 December 2026. [Dubroff–Kahn, *Linear cover time is exponentially unlikely*, Question 1.8](https://arxiv.org/pdf/2109.01237#page=3) asks for quantitative information on the exponent in their uniform bound. They already note the path beats the complete graph at \(C=1\). This gives a sharp exponential answer at \(C=1\) (and for \(n+o(n)\) steps), together with an explicit positive estimate for a right-neighborhood of \(C=1\). It does not settle the extremizing graph at fixed \(C>1\) or the large-\(C\) rate.

**Finite theorem.** On an irreducible reversible chain with \(n\ge2\) states, stationary law \(\pi\), and deterministic start \(x\), let \(T_{\rm cov}\) be the number of steps needed to visit every state, including the starting state as visited. For integer \(T\ge n-1\),
\[
  \Pr_x(T_{\rm cov}\le T)
    \le \min\left\{1,\ \pi(x)^{-1/2}\binom{T}{n-1}
                       2^{-(2n-T-3)_+}\right\}.                       \tag{1}
\]
For \(T<n-1\) the probability is zero. In a finite connected simple unweighted graph, the factor \(\pi(x)^{-1/2}\) is at most \(n\), regardless of the starting vertex.

In particular, for every integer sequence \(T_n\ge n-1\) with \(T_n/n\to1\), the maximum probability \(P_n^*(T_n)\) over connected simple graphs and starts satisfies
\[
           -\frac1n\log P_n^*(T_n)\longrightarrow \log2.              \tag{2}
\]
There is no assertion that a path gives the finite-\(n\) maximum. For example, with four vertices, a triangle and one pendant vertex started at the pendant vertex has probability \(1/3\) of covering in three steps, above the path endpoint's \(1/4\).

## 1. Bidirectional entropy

Write \(P\) for the unconditioned path law through time \(T\), and \(Q=P(\ \cdot\mid T_{\rm cov}\le T)\) whenever the latter probability is positive. Let \(X_0,\ldots,X_T\) be its states. Put
\[
 L=\sum_{i=0}^{T-1}-\log P(X_i,X_{i+1}),\qquad
 L^{\leftarrow}=\sum_{i=1}^{T}-\log P(X_i,X_{i-1}),
\]
where \(P(\cdot,\cdot)\) also denotes the transition matrix. The path entropy satisfies
\[
 H_Q(X_0,\ldots,X_T)=E_Q L+\log P(T_{\rm cov}\le T),\qquad
 L^{\leftarrow}=L+\log\pi(X_T)-\log\pi(x).
 \tag{3}
\]
The latter is detailed balance telescoped along the realized path, so no conditioning hypothesis about the reversed path law is needed.

In forward order define \(U_i^+=V\setminus\{X_0,\ldots,X_i\}\), and record the bit \(A_i^+=\mathbf1_{\{X_{i+1}\in U_i^+\}}\) for \(0\le i<T\). There are exactly \(n-1\) ones, so the complete bit sequence has entropy at most \(\log\binom{T}{n-1}\). Conditional on this sequence and the revealed prefix, at a step with bit one, the conditional next-state law is supported on \(U_i^+\). For any law \(q\) supported on a set \(U\), the relative entropy inequality for \(q\) against the reference transition row normalized on \(U\) gives
\[
 H(q)\le E_q[-\log P(z,Y)]+\log P(z,U).
\]
At a bit zero it is enough to use the weaker inequality with no support penalty. With \(G_+=\sum_{i:A_i^+=1}-\log P(X_i,U_i^+)\), applying the entropy chain rule after revealing the bit sequence gives \(H_Q\le E_Q L+\log\binom{T}{n-1}-E_Q G_+\). Likewise use \(U_i^-=V\setminus\{X_i,\ldots,X_T\}\) and \(A_i^-=\mathbf1_{\{X_{i-1}\in U_i^-\}}\) for \(1\le i\le T\). Reveal \(X_T\) and the backwards sequence first to obtain
\[
 H_Q\le H_Q(X_T)+E_Q L^{\leftarrow}
              +\log\binom{T}{n-1}-E_Q G_- ,
 \qquad G_-=\sum_{i:A_i^-=1}-\log P(X_i,U_i^-).
\]
These two entropy estimates use only the supports imposed by the same realized path, not independence of the discoveries or the two orientations.

At any interior time \(1\le i\le T-1\) with both bits one, \(U_i^+\) and \(U_i^-\) are disjoint: every visited state is in the prefix, the suffix, or both, and the path covers all states. Thus the product of their two transition masses under the row at \(X_i\) is at most \(1/4\). This time contributes at least \(2\log2\) to \(G_++G_-\). Each bit sequence has \(m=T-n+1\) zeros; the two together can spoil at most \(2m\) of the \(T-1\) interior times. So \(G_++G_-\ge 2(2n-T-3)_+\log2\) on every covered trajectory. Finally
\[
 H_Q(X_T)+E_Q\log\pi(X_T)=-D(Q_{X_T}\Vert \pi)\le0 .
\]
Averaging the two entropy inequalities, substituting (3) and exponentiating proves (1).

## 2. Consequences for the exponent

For \(T_n=n+o(n)\) with \(T_n\ge n-1\), the binomial in (1) is \(\exp(o(n))\), since \(\log\binom{T_n}{T_n-n+1}\le T_n\,h((T_n-n+1)/T_n)\), where \(h(p)=-p\log p-(1-p)\log(1-p)\). Its exponential penalty is therefore \(\log2+o(1)\). A path graph started at an endpoint is covered in its first \(n-1\) steps with probability exactly \(2^{-(n-2)}\), proving (2).

More generally, for fixed \(C\ge1\) and \(T=\lfloor Cn\rfloor\), equation (1) gives the explicit bound
\[
 \liminf_{n\to\infty}-\frac1n\log P_n^*(\lfloor Cn\rfloor)
 \ \ge\ \big[(2-C)_+\log2-C h(1/C)\big]_+.                        \tag{4}
\]
The right side is positive, for example, for \(1\le C\le6/5\). A matching comparison in order as \(C\downarrow1\) comes from an endpoint-started path, whose exact exponent is
\[
 C\,I(1/C),\qquad I(u)=\log2-h((1-u)/2).
\]
In fact the walk on a path stopped at the far endpoint is the absolute value of a one-dimensional simple walk stopped at displacement \(n-1\). The lower probability from displacement at time \(T\), and the upper probability from the running maximum up to \(T\), have the same Chernoff/binomial exponent (or use reflection for the upper bound); when \(C=1\) use the monotone path directly. Thus for \(C=1+\varepsilon\) as \(\varepsilon\downarrow0\), the lower rate bound (4) is \(\log2-\varepsilon\log(1/\varepsilon)+O(\varepsilon)\), while the path gives a rate upper bound \(\log2-\tfrac12\varepsilon\log(1/\varepsilon)+O(\varepsilon)\). The coefficient between these two bounds and the all-\(C\) quantitative question remain open here.
