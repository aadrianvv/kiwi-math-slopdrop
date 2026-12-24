# An exact lower bound by crossing Durfee wings

**Scope.** This is a finite identity and lower bound for two *independent uniform ordinary* partitions of the same integer. It supplies a polynomial denominator when an exceptionally unlikely event has to be divided by the probability of dominance. It does **not** give the sharp persistence exponent or a leading constant. It makes no first-polynomial-bound claim: Pak–Robichaux §9.2 ([2025 paper](https://arxiv.org/pdf/2406.13902#page=19)) already describe polynomial decay.

For a Durfee square of side \(d\), use \(X_i\) for the number of columns of height \(i\) to its right, \(Y_i\) for the number of rows of length \(i\) below it (\(1\le i\le d\)). Write
\[
 |a|=\sum_i ia_i,\quad K_k(a)=\sum_i\min(i,k)a_i,\quad
 a\ge_*b\ \Longleftrightarrow\ K_k(a)\ge K_k(b)\ (1\le k\le d).
\]
The represented diagram \([X,Y]_d\) has size \(d^2+|X|+|Y|\); its first \(k\) rows sum to \(kd+K_k(X)\), its first \(k\) columns to \(kd+K_k(Y)\), for every \(0\le k\le d\). Thus its conjugate dominates it exactly when \(Y\ge_*X\). These identities and the fact that row tests plus reversed column tests through \(d\) characterize whole dominance for equal-size, same-side diagrams are proved in [DurfeeDominance.lean](KiwiLean/R007/DurfeeDominance.lean), especially `pair_array_comparison` and `conjugate_array_comparison`.

Let \(p(n)\) now denote the **number** of ordinary partitions, \(C_n=\#\{\lambda\vdash n:\lambda'\unrhd\lambda\}\) and \(D_n=\#\{(\lambda,\mu):\lambda,\mu\vdash n,\ \lambda\unrhd\mu\}\). For \(h=n-d^2\), define
\[
 c_{d,u}=\#\{(x,y):|x|=u,\ |y|=h-u,\ y\ge_*x\}.
\]
It is zero unless \(0\le u\le h\); \(\sum_{d,u}c_{d,u}=C_n\).

**Finite theorem.** For every \(n\ge0\),
\[
 D_n\ \ge\ \sum_{d=0}^{\lfloor\sqrt n\rfloor}\sum_{u=0}^{n}c_{d,u}^2
 \ \ge\ \frac{C_n^2}{(1+\lfloor\sqrt n\rfloor)(n+1)}.
\]

**Proof.** From two successful labeled pairs \((x,y),(z,w)\) in the *same* bin, put
\[
 \lambda=[y,z]_d,\qquad \mu=[x,w]_d .
\]
Both have area \(d^2+u+(h-u)=n\). The forward row tests for \(\lambda\unrhd\mu\) are \(K_k(y)\ge K_k(x)\). The reversed column tests are \(K_k(z)\le K_k(w)\). Both hold by the two input comparisons. This is the direction required by full-row dominance, not the same-direction column test. The map is injective even as \(d,u\) vary: the common side gives \(d\), \(\mu\)'s right wing gives \(x\) and hence \(u\); the right wing of \(\lambda\), bottom wing of \(\lambda\), and bottom wing of \(\mu\) give \(y,z,w\), respectively. Cauchy–Schwarz on the at most \((\lfloor\sqrt n\rfloor+1)(n+1)\) bins gives the second inequality. ∎

Dividing by \(p(n)^2\), then using [the direct sign-orbit bound \(C_n/p(n)\ge1/(1+n)\)](R007-BALLOT-NORMALIZATION.md), gives
\[
 \Pr(\lambda\unrhd\mu)\ \ge\ \frac{1}{(1+\lfloor\sqrt n\rfloor)(n+1)^3}.
\]
The full unordered comparison probability is \(2D_n/p(n)^2-1/p(n)\); it is at least the displayed ordered bound. On even areas Erdős–Richmond's known graphical lower bound \(p_{\rm graph}(n)\gg n^{-1/2}\), together with graphicality implying conjugate dominance, improves this elementary comparison to \(\gg n^{-5/2}\). These coarse lower bounds are used only to control polynomially small error terms.

**Full factorization on equal sides.** Define \(F_d(u,v)=\#\{(a,b):|a|=u,\ |b|=v,\ a\ge_*b\}\). All pairs of size \(n\) that both have side \(d\), are ordered-comparable, and have respective first-wing sizes \(u,v\) number exactly
\[
  F_d(u,v)\,F_d(h-v,h-u).
\]
Indeed choose the two right wings in dominance order, then choose the two bottom wings in the opposite order; the fixed wing areas impose the whole size constraints separately. The \(u+v=h\) diagonal gives the squares above; the off-diagonal terms are not being estimated, nor are pairs with unequal sides.

**Checks and prior.** The accompanying [independent executable](scripts/check-r007-crossed-wings.py) enumerates ordinary integer partitions, reconstructs all diagrams, uses original row sums for the dominance oracle, checks graph orientation by transposition, and checks the full equal-side factorization. The primary papers of [Pittel](https://arxiv.org/abs/1603.00923) and [Melczer–Michelen–Mukherjee](https://arxiv.org/abs/2003.12872) give the probability context; no priority for the elementary finite refinement is asserted.
