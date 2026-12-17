# Positive finite approximations and iterated Wasserstein free spaces

Companion to the \(RCD(K,\infty)\) metric approximation theorem, 17 December 2026.

**Theorem.** Under the Markov-kernel criterion of the main manuscript, \(X\) admits \(1\)-Lipschitz maps \(q_j:X\to(\mathcal P_1(X),W_1)\) with each image supported on one finite set \(S_j\subset X\), such that \(W_1(q_j(x),\delta_x)\to0\) for each \(x\), hence uniformly on each compact subset. This property passes from any complete separable \(X\) to \((\mathcal P_1(X),W_1)\). Consequently the free spaces of every finite iterated \(1\)-Wasserstein space over an \(RCD(K,\infty)\) space have the metric approximation property.

Here being supported on one finite set means the \(q_j(x)\) may vary continuously inside its probability simplex, not that the image contains only finitely many distinct probability measures.

## 1. The heat approximations are genuinely positive

Keep the notation \(\chi,p,P_t^x\) of the main manuscript. Set
\[
 m_x=p_\#(\chi\,P_t^x)+(1-P_t\chi(x))\delta_o,\qquad
 q(x)=m_o+\lambda\chi(x)(m_x-m_o),\qquad
 \lambda=\frac{1}{\max(1,\|T\|)}.
\]
Both are probability kernels supported by the finite set of values of \(p\) together with \(o\): the final expression is the convex combination \((1-\lambda\chi(x))m_o+\lambda\chi(x)m_x\). In the canonical isometric embedding of \(\mathcal P_1(X)\) in \(\mathcal F(X)\), \(\mu\mapsto\mu-\delta_o\), one has \(q(x)-q(o)=\lambda T\mathbf d_x\), where \(T\) is the finite-rank preadjoint constructed in the main manuscript. Thus it is a \(W_1\) contraction. Further, \(W_1(m_o,\delta_o)\le W_1(P_t^o,\delta_o)+\alpha\to0\), since \(p\) moves points of its compact net set by at most \(\alpha\), and is \(o\) elsewhere. The main proof gives \(\lambda T\mathbf d_x\to\mathbf d_x\); adding \(m_o-\delta_o\) shows \(q_j(x)\to\delta_x\) in \(W_1\). Pointwise convergence of contractions gives uniform convergence over compact subsets.

In the opposite direction, any \(q_j\) with the stated properties linearizes after translating by \(q_j(o)\), giving finite-rank contractions converging strongly to the identity on the free space. More explicitly, define on each evaluation \(\mathbf d_x\) the vector \(q_j(x)-q_j(o)\); it has operator norm at most one by the universal property of \(\mathcal F(X)\), finite-dimensional range, and converges to \(\mathbf d_x\). This implication needs no heat flow.

## 2. Passing to the \(1\)-Wasserstein space and iterating

If \(q_j\) is given on \(X\), first set \(L_j(\mu)=\int q_j(x)\,d\mu(x)\). This is an affine \(W_1\)-contraction from \(\mathcal P_1(X)\) to the probability simplex \(\mathcal P(S_j)\): for each real \(1\)-Lipschitz test \(f\) on \(X\), the map \(x\mapsto\int f\,dq_j(x)\) is \(1\)-Lipschitz, so use the Kantorovich–Rubinstein formula. Also \(W_1(L_j\mu,\mu)\le\int W_1(q_j(x),\delta_x)d\mu(x)\to0\), by the same duality and dominated convergence since \(W_1(q_j(x),\delta_x)\le2d(x,o)+W_1(q_j(o),\delta_o)\).

The simplex \(\mathcal P(S_j)\), endowed with its \(W_1\) metric, is compact convex in a finite-dimensional affine normed space (its mass-zero difference space with Kantorovich–Rubinstein norm). Every nonempty compact convex set \(C\) in a finite-dimensional normed space admits exactly the same \(1\)-Lipschitz probability approximants supported on finite subsets of \(C\), uniformly approximating the Dirac map. To verify this without assuming any extraneous Markov property in published MAP theorems, work in the affine hull and take a relative interior point \(c\) and radius \(r>0\) with \(c+rB\subset C\). For \(0<s<1\), convolve the center \((1-s)x+s c\) with a smooth probability bump supported in the ball of radius \(s r/2\). The resulting kernel \(R_s(x)\) is supported on \(C\) by convexity, is \((1-s)\)-Lipschitz in \(W_1\) by same-noise coupling, and is uniformly \(O(s)\) from \(\delta_x\). Its dependence in total variation is \(\operatorname{Lip}_{\rm TV}R_s\le M_s<\infty\), by the \(L^1\) translation bound for the bump (the integral of its gradient in the dual norm suffices). Push it to a finite Borel \(\alpha\)-net map \(p:C\to C\). For any \(1\)-Lipschitz test \(f\),
\[
 \left|\int f\,d[p_\#R_s(x)-p_\#R_s(y)]
                 -\int f\,d[R_s(x)-R_s(y)]\right|
 \le\alpha M_s\|x-y\|,
\]
because \(|f\circ p-f|\le\alpha\). Choose \(\alpha M_s\le s\), \(\alpha\to0\), to keep exactly Lipschitz constant \(1\) and obtain arbitrarily small error. A convex set consisting of a single point is immediate. The ordinary MAP for such convex sets was already known, for example [Pernecká–Smith](https://arxiv.org/abs/1501.07036).

For each \(j\), choose the resulting \(1\)-Lipschitz finitely supported probability map \(Q_j:\mathcal P(S_j)\to \mathcal P_1(\mathcal P(S_j))\) within \(1/j\) of the Dirac map. The composition \(Q_j L_j\) is a \(1\)-Lipschitz map from \(\mathcal P_1(X)\) to \(\mathcal P_1(\mathcal P_1(X))\), since the inclusions induced by \(\mathcal P(S_j)\subset\mathcal P_1(X)\) are isometric. Its output is supported by a fixed finite set of measures, and at \(\mu\) it has \(W_1\) distance at most \(1/j+W_1(L_j\mu,\mu)\) from \(\delta_\mu\). This establishes stability of the property. Complete separability survives taking \(\mathcal P_1\), so induction and the translated linearization in §1 prove MAP on all the iterated free spaces.

The conclusion provides affine finite-dimensional contractions of the entire Wasserstein space to itself. It does not assert preservation of an arbitrary specified compact subset, nor promote arbitrary signed BAP approximations to positive ones.
