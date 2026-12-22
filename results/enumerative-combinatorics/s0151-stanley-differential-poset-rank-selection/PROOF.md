# Exactly which rank selections have a universal rational factor in differential posets

For an \(r\)-differential poset \(P\), write \(F_P(z)=\sum_{n\ge0}|P_n|z^n\). Fix \(A=(0=a_0<a_1<\cdots<a_\ell)\), and let \(C_{P,A}(z)\) count chains on the ranks \(n+a_i\), with weight \(z^n\). Here the chain is only required to be strictly increasing at these selected ranks.

**Theorem.** For every positive integer \(r\), there is one recursively specified \(r\)-differential poset \(P_r\) such that \(C_{P_r,A}/F_{P_r}\) is nonrational over every field of characteristic zero for **every** \(A\) with a skipped rank. In contrast, if \(A=(0,1,\ldots,\ell)\), the quotient is universally rational, as already proved by Stanley. Thus the consecutive patterns are exactly those with a universal rational-factor property, at each fixed \(r\).

This answers [Stanley, *Differential posets* (1988), Problem 3, printed p. 958](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf#page=40) negatively in the full pattern sense. It is not Problem 4 of the same source, which weights by the sum of all the ranks in a multichain and uses the \(\ell\)-th power of the rank series. [Dai–Deng–Shi–Wu–Yang, July 2026](https://arxiv.org/html/2607.24541v2) answered Problem 4 with the known Wagner–Lewis crown reflection and rational-series diagonalization. We credit that precursor. The rank-selection detector below uses saturated-suffix weights and special ordinary-reflected neighborhoods, and works for all skipped-rank patterns and all \(r\).

## 1. Suffix weights depend only on ranks already present

Let \(\mathbf 1_n\) denote the sum of the elements in rank \(n\), zero for \(n<0\), and let \(U,D\) be the up/down operators. Write \(d_j(x)\) for the number of saturated downward walks of length \(j\) from \(x\) (so \(d_0(x)=1\)), and \(g_s(x)\) for the corresponding upward count. The coefficient on \(x\in P_n\) in \(U^j\mathbf1_{n-j}\) is \(d_j(x)\), and in \(D^s\mathbf1_{n+s}\) it is \(g_s(x)\). The differential axiom yields \(D\mathbf1_k=r\mathbf1_{k-1}+U\mathbf1_{k-2}\), and \(DU^j=U^jD+rjU^{j-1}\), with the last term zero at \(j=0\). Starting with \(g_0=d_0\), these identities apply the following substitution to pass from \(s\) to \(s+1\):
\[
 d_j\longmapsto r d_j+d_{j+1}+rj d_{j-1}.
\]
In particular \(g_s=\sum_{j=0}^{s}c_{sj}d_j\), with fixed nonnegative integers \(c_{sj}\), \(c_{ss}=1\), and \(c_{s0}\ge r^s>0\). This is the ordinary differential case of the standard operator expansion in [Stanley, *Variations on differential posets* (1990), Eq. (11)](https://math.mit.edu/~rstan/pubs/pubfiles/78.pdf#page=6).

For all-unit patterns this also immediately gives the known positive result. If \(G_s\) counts saturated chains of length \(s\) with the weight \(z^n\) at their lower endpoint of rank \(n\), summing the formula for \(g_s\) gives \(G_s=\sum_{j=0}^s c_{sj}z^j G_j\) with \(G_0=F_P\). Thus \(G_s/F_P\) is rational by induction, using \(c_{ss}=1\) and moving the last term to the left for \(s>0\). The consecutive case is already [Stanley (1988), Theorem 3.2](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf), not a new positive claim here.

## 2. A crown with only zero, one, or all available predecessors

A partial \(r\)-differential poset through rank \(N-1\) satisfies the differential axioms below the top rank. The ordinary reflection extension adds rank \(N\) with one new element \(w^\ast\) above the block of upper covers of each \(w\in P_{N-2}\), and \(r\) distinct singleton extensions above each \(a\in P_{N-1}\). The blocks specify the immediate lower covers of the new elements. This is valid because each point occurs in \(r\) plus its lower degree many blocks and each distinct pair occurs together as often as it has common lower covers. These are precisely the diagonal and off-diagonal conditions, or, equivalently, the row Gram conditions for the new incidence matrix. See Stanley, Proposition 6.1 and the Wagner–Lewis construction cited in [Dai et al., §2](https://arxiv.org/html/2607.24541v2#S2).

At a site \(y\in P_{N-2}\) with \(m\ge3\) upper covers, write \(S\) for that \(m\)-set. Assume \(m-2\le r\). In the reflection extension we can replace the large block \(S\) and \(m-2\) singleton blocks per point of \(S\) by all \(\binom m2\) two-element blocks on \(S\). Before and after, each point occurs \(m-1\) times and each distinct pair occurs once. The replacement therefore preserves the complete row Gram matrix, and is a valid one-rank extension. It is the usual crown trade at \(m=3\).

Force four ordinary reflection steps at ranks \(N-4,\ldots,N-1\) before considering the trade at \(N\), with \(N\ge5\). A site can always be chosen such that, for every \(x\) of rank at most \(N-2\),
\[
 t_x:=\#\{a\in S:x\le a\}\in\{0,1,m\},\qquad
 x\le y\ \Longrightarrow\ t_x=m .
\]
For \(r\ge2\) take \(y\) to be any singleton new element at rank \(N-2\). It has one lower cover; its \(m=r+1\) upper covers are the \(r\) singletons over \(y\) and the reflection at its sole lower cover. An \(x\not\le y\) can be below only the final one.

For \(r=1\) take a singleton \(z\) at rank \(N-4\). Let \(u,v\) be its two upper covers at rank \(N-3\), with \(u\) the singleton over \(z\). Let \(y\) be the reflection at \(z\) in rank \(N-2\), with lower block \(\{u,v\}\). The three upper covers of \(y\) in rank \(N-1\) are the singleton over \(y\), the reflection at \(u\), and the reflection at \(v\). The reflection at \(u\) has lower block \(\{y,u'\}\), with \(u'\) the singleton over \(u\) in rank \(N-2\), since \(u\) has exactly two upper covers. At every rank below \(N-2\) an element below \(u'\) is below \(u\) and therefore below \(y\). At rank \(N-2\) the element \(u'\) is not below the reflection at \(v\), since it covers only \(u\). It follows that \(x\not\le y\) lies below at most one element of \(S\), as required.

## 3. The first coefficient altered by the trade

Choose any nonconsecutive \(A\). Let \(a_i-a_{i-1}\ge2\) be its last nonunit gap and put \(s=\ell-i\), the length of the unit-gap suffix. At a trade rank \(N\ge a_i\), write \(n_0=N-a_i\). The coefficient of \(z^{n_0}\) in \(C_{P,A}\) counts initial chains through a vertex \(x\) of rank \(n_0+a_{i-1}\), then a comparable vertex \(z'\) at rank \(N\), then a saturated upper suffix of length \(s\). Its weight for that rank-\(N\) vertex is \(g_s(z')\), already fixed by the prefix through rank \(N\). For any changed block \(B\subseteq S\), the new vertex with that lower block has
\[
  g_s(z')=c_{s0}+\sum_{a\in B}b_a,\qquad
  b_a=\sum_{j=1}^s c_{sj}d_{j-1}(a),
\]
since every positive-length downward path starts with an element of \(B\). The vertex is comparable above \(x\) exactly when \(B\) meets the available set of size \(t_x\).

When \(t_x=0\) there is no contribution. When \(t_x=1\), with available point \(a\), the contributing blocks before are \(S\) and \(m-2\) singletons of \(a\); after they are the \(m-1\) pairs through \(a\). These have equal number, use the point \(a\) \(m-1\) times and every other point once, so their weights sum equally. When \(t_x=m\) all blocks contribute. Each point occurs \(m-1\) times in either list; the number of blocks drops from \(1+m(m-2)\) to \(\binom m2\), so the total weight drops by \(c_{s0}\binom{m-1}{2}>0\). There is no \(t_x=2,\ldots,m-1\) case. At least one initial chain reaches an \(x\le y\): choose these ranks along any saturated chain from the bottom to \(y\) (which has rank \(N-2\), at least the rank of \(x\)). Thus the chosen coefficient strictly drops.

For every lower base index \(n<n_0\), the contribution through the endpoint of the last nonunit gap and its suffix weights is already determined by the common prefix below rank \(N\). Also \(a_i\ge2\), so \(n_0<N\) and the denominator \(F_P\), which has constant term one, is unchanged through degree \(n_0\). Formal division therefore preserves the strict difference at this first affected coefficient of \(C_{P,A}/F_P\).

## 4. One poset for all patterns, and the field of rationality

Enumerate the pairs \((A,R)\) of nonconsecutive patterns and rational functions \(R\in\mathbb Q(z)\) regular at the origin. At the stage of that pair, choose a trade rank \(N\ge a_i\) beyond the current prefix plus four ordinary ranks, do the required ordinary reflection steps, and choose the ordinary or traded extension at \(N\) to make \([z^{N-a_i}] (C_{P,A}/F_P)\ne[z^{N-a_i}]R\). This choice is algorithmic and always possible by §3; that coefficient cannot change later. The union is a graded locally finite \(r\)-differential poset, with every instance of the defining axiom fixed at a finite stage. Every rational candidate is defeated for every nonconsecutive \(A\).

Finally a rational-coefficient formal power series rational over any characteristic-zero field extension of \(\mathbb Q\) would already be rational over \(\mathbb Q\). Indeed an eventual denominator recurrence with constant coefficient normalized to one is a consistent linear system of rational equations in finitely many denominator coefficients. Choose finitely many coefficient rows spanning all the rows; consistency means their rational solution also satisfies every other equation, including the right-hand sides. The rational recurrence gives a rational numerator after the initial finite segment. This elementary descent, also used in [Dai et al., Lemma 4.1](https://arxiv.org/html/2607.24541v2#S4), completes the proof.

Focused exact searches for Stanley's Problem 3, nonconsecutive rank selections and a nonrational shifted-chain quotient found no earlier negative answer. No analogous claim is made for all differential **lattices**: these ordinary/traded extensions are only asserted to be differential posets.