# Stochastic progeny comparison of Galton–Watson speeds throughout the outward-bias range

**Prior and scope update.** [Ma–Astra (November 2026), equation (1.2) and §4.2](https://hexagonmath.org/pdf/2611.00735v1) already give the symmetrized formula and the required outward monotonicity of the escape-law quotient. This note records the resulting fixed-bias progeny comparison, not priority for the kernel inequality. See the [credited full-bias comparison](galton-watson-progeny-speed-full-comparison.md) and the stronger [probability-generating-function order](galton-watson-progeny-speed-pgf-order.md).

Independently checked research draft, 17 December 2026; priority remains provisional.

**Theorem.** Let \(P_1,P_2\) be distinct probability laws on the positive integers with finite means, with \(P_1\) stochastically dominating \(P_2\). For the leafless Galton–Watson trees with these laws, give the parent edge weight \(\lambda\) and each child edge weight 1. Then
\[
  v(\lambda,P_1)>v(\lambda,P_2)\qquad(0<\lambda\le1).
\]
Thus the comparison holds for every finite outward bias \(\beta=1/\lambda\ge1\) in the alternative convention. This is the entire outward-bias regime of the fixed-bias *offspring-law comparison* question attributed to Ben Arous–Fribergh–Sidoravicius (2014), without any support or minimum branching assumption beyond leaflessness. It is not a result on \(\lambda>1\), where the bias instead favors the parent, or a new proof of monotonicity in \(\lambda\) for one fixed law.

## 1. A symmetric escape-probability expression for the speed

At a given finite-mean law \(P\), write \(Z\) for the number of children and \(X\) for the quenched escape probability denoted \(\beta(e)\) by [Aïdékon, Theorem 1.1](https://arxiv.org/pdf/1111.4313), i.e. the probability of never hitting the artificial parent when starting at the root. This is not the outward bias parameter \(\beta\). Conditional on \(Z\), let \(X_1,\ldots,X_Z\) be the independent escape variables for the child subtrees. Let \(S=\sum_{i=1}^Z X_i\), and take \(Y\) to be an independent copy of the root escape random variable, independent of \(Z\) and all the child subtrees. Then the first-step recursion gives \(X=S/(\lambda+S)\), so \(X,Y\) are iid.

For \(0<\lambda<1\) put \(a=1-\lambda\). Then \(X,Y\in[a,1]\): on every truncated leafless tree this holds by starting the terminal values at 1 and using the first-step recursion, because \(Z\ge1\) and \(a/(\lambda+a)=a\). The finite-depth values decrease to the actual escape probability. Indeed their events are reaching the terminal generation before the parent; staying forever in any fixed finite portion has probability zero by the positive probability of a forced exit path, uniformly over its finitely many starting sites. In particular every escape variable in this range is uniformly positive, with no moment condition on its reciprocal needed.

Aïdékon's formula writes the speed as the ratio of
\[
 \mathbb E\left[\frac{(Z-\lambda)Y}{\lambda-1+S+Y}\right],
 \qquad
 \mathbb E\left[\frac{(Z+\lambda)Y}{\lambda-1+S+Y}\right].
\]
Its finite-mean hypothesis applies to every supercritical leafless law here because its ballistic interval is \((0,\mathbb E Z)\); the deterministic one-child law, if present, satisfies the same formula directly on its ray. By exchangeability of \(Y,X_1,\ldots,X_Z\) conditional on \(Z\),
\[
 \mathbb E\left[\frac{ZY}{\lambda-1+S+Y}\right]
      =\mathbb E\left[\frac{S}{\lambda-1+S+Y}\right].
 \tag{1}
\]
Put
\[
 L=\lambda-(1-X)(1-Y).
\]
The important two identities are
\[
 \frac{S}{\lambda-1+S+Y}=\frac{\lambda X}{L},\qquad
 \frac{\lambda Y}{\lambda-1+S+Y}=\frac{\lambda Y(1-X)}{L};
\]
they follow from \(\lambda+S=\lambda/(1-X)\), or directly multiplying by \(1-X=\lambda/(\lambda+S)\). Also \(L\ge\lambda-\lambda^2>0\). Thus the right side of (1) is bounded at each fixed \(0<\lambda<1\), and the other terms are bounded in their transformed forms. In particular there is no hidden larger moment requirement.

Using symmetry of \(X,Y\), the numerator of the speed becomes \(\lambda\mathbb E[XY/L]\), and the denominator becomes \(\lambda\mathbb E[(X+Y-XY)/L]\). Equivalently
\[
                v=\frac{q}{2-q},\qquad
                q=\frac{\mathbb E[A(X,Y)]}{\mathbb E[B(X,Y)]},\qquad
 A(x,y)=\frac{xy}{\lambda-(1-x)(1-y)},\quad
 B(x,y)=\frac{x+y}{2(\lambda-(1-x)(1-y))}.
 \tag{2}
\]
Here \(0<q\le1\) because \(x,y>0\), \(x,y\le1\), and \(xy\le(x+y)/2\).

## 2. Stochastic order

For any fixed \(q\in(0,1]\), the rescaled derivative in the first variable is
\[
 2\bigl(\lambda-(1-x)(1-y)\bigr)^2\partial_x(A-qB)
        = 2y(y-a)-q(y^2-a).
\]
It is strictly positive on \(a\le y\le1\), \(0<a<1\). If \(y^2\le a\), the two terms are nonnegative, with at least one strictly positive: at \(y=a\) the second is positive. If \(y^2>a\), use \(q\le1\) to bound the expression below by \(y^2-2ay+a=(y-a)^2+a(1-a)>0\). The same holds in the second variable by symmetry.

To compare two laws, couple their whole leafless Galton–Watson trees using a monotone offspring coupling at each Ulam–Harris vertex. Their escape variables are ordered \(X^+\ge X^-\) by the same finite-depth recursion on common subtrees. Since the strictly larger law adds at least one child at the root with positive probability, and every extra child escape is at least \(a>0\), the recursion is strictly larger on that event. Now make an independent copy of this ordered pair for \(Y\). With \(q_-\) the ratio in (2) for the smaller law,
\[
 \mathbb E[(A-q_-B)(X^+,Y^+)]>
 \mathbb E[(A-q_-B)(X^-,Y^-)]=0 .
\]
Since \(B>0\), this means \(q_+>q_-\), and hence \(v(\lambda,P_1)>v(\lambda,P_2)\) by (2). The endpoint \(\lambda=1\) is the established exact formula
\(v(1,P)=\mathbb E_P[(Z-1)/(Z+1)]\) from Lyons–Pemantle–Peres, also recovered by [Aïdékon, immediately after Theorem 1.1](https://arxiv.org/pdf/1111.4313). The integrand is strictly increasing in \(Z\); the deterministic one-child case at this endpoint has speed zero. At \(\lambda=0\) (infinite outward bias) both speeds are 1, so that endpoint is not part of the strict statement.

## Prior and scope

[Mehrdad–Sen–Zhu, *Ann. Inst. H. Poincaré Probab. Statist.* 51 (2015), 304–318, Theorem 1](https://www.numdam.org/articles/10.1214/13-AIHP573/) gives the comparison for sufficiently high outward bias \(\beta>\beta_0(P_1,P_2)\), with support-dependent uniformity in Remark 2, a minimum-degree refinement in Corollary 6, and the known unbiased special case in Remark 3. Their paper credits the fixed-bias comparison question to Ben Arous–Fribergh–Sidoravicius (2014). The argument here replaces their large-bias range by all finite outward biases, with no additional support assumption, and covers the isolated unbiased comparison at its established endpoint. [Kortchemski's 2026 leafless speed monotonicity theorem](https://hexagonmath.org/2611.00820v1) concerns varying \(\lambda\) for one fixed law, rather than comparing two progeny laws at fixed \(\lambda\). The fixed-bias progeny implication is recorded as a consequence of the November escape-law result above.

For inward bias \(\lambda>1\), the equivalent symmetric expression still has a positive denominator, but the pointwise derivative need not be positive for arbitrary escape laws near zero. No conclusion in that regime is drawn from this proof.
