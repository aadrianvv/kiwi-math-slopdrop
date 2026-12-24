# Uniform hitting and recurrence for sums of invariant branching ranges

Let \(d\ge5\), and let \(T^1,\ldots,T^N\) be independent full spatial invariant trees in the sense of [Asselah–Okada–Schapira–Sousi (AOSS)](https://math.univ-lyon1.fr/~schapira/articlespdf/Spitzer.PTRF.pdf#page=2), started at zero, with simple nearest-neighbor labels, critical offspring laws of finite positive variance, and ranges denoted by the same symbols. Independently let \(R^1,\ldots,R^M\) be ordinary simple random-walk ranges started at zero. Put \(k=M+2N\), with \(M+N\ge1\). We prove:

* **Uniform replacement, all target geometries.** For every \(B\subset\mathbb Z^d\), the hitting probability of one invariant tree is within fixed positive factors of that of the sum of two independent ordinary walk ranges, with no restriction on the location, size, diameter, or number of scales of \(B\). The same holds for the strict left-bush range alone.
* **Uniform transient range-sum bound.** If \(d>2k\), for each finite \(A\ni0\), uniformly whenever \(|z|\ge2\operatorname{diam}(A)\),
\[
 \Pr\bigl((z+T^1+\cdots+T^N+R^1+\cdots+R^M)\cap A\ne\varnothing\bigr)
 \ \asymp\ \frac{\operatorname{Cap}_{d-2k}(A)}{(1+|z|)^{d-2k}} .
 \tag{1}
\]
Here \(\operatorname{diam}(A)=1+\max_{x,y\in A}|x-y|\) and \(\operatorname{Cap}_{\gamma}\) is the inverse minimum probability-measure energy with kernel \((1+|x-y|)^{-\gamma}\). Each site has almost surely only finitely many representing tuples of tree vertices and walk times.
* **Recurrent side.** If \(5\le d\le 2k\), the sum is almost surely all of \(\mathbb Z^d\). For every site and every \(m\), a representation exists using only strict left bushes attached at spine levels \(>m\) in each tree and ordinary times \(>m\) (or \(\ge m\)) in each walk. In particular there are infinitely many representations with every genealogical attachment level and ordinary time tending to infinity.

**Exact priority and scope.** The second hitting-time problem of [AOSS, §7, PDF p. 32](https://math.univ-lyon1.fr/~schapira/articlespdf/Spitzer.PTRF.pdf#page=32) asks for (1) with \(M=0\) as \(|z|\to\infty\) for fixed \(A\), in \(d\ge4N+1\). **The literal fixed-target asymptotic order already follows** from [Bai–Chen–Peres, Theorem 1.1 and Remark 1.3](https://arxiv.org/pdf/2412.16415#page=2), preprint December 2024, [published in 2025](https://doi.org/10.1017/S030500412500043X): take both of their exponents equal to \(d-4\), using AOSS's one-tree comparison. Their general theorem as stated in the accessible preprint requires \(2\operatorname{diam}(A)\) plus a term of order \(\operatorname{diam}(A)(\log(\operatorname{diam}(A)+1))^{1/4}\) for these equal exponents. The new conclusions are the **all-target comparison**, its **linear separation** consequence, and the **recurrent counterpart**, outside their transient parameter range. [Baran, arXiv:2410.13834](https://arxiv.org/abs/2410.13834) gives sharp nonintersection and branching capacity results for two invariant trees in dimension eight, including a same-origin two-tree intersection consequence, not arbitrary shifts or the general many-tree recurrence statement. [arXiv:2610.12160, Theorem 1.3](https://arxiv.org/html/2610.12160v1) concerns ordinary critical trees, not invariant trees with a spine (the predicted spatial exponent is different). No first-hit independence for tree tuples is invoked.

In (1) zero-variance tree factors can instead be counted as one ordinary walk each: a deterministic one-child tree is just its spine, so it contributes two rather than four to the effective index \(2k\). The positive variance convention is needed for the AOSS branching-capacity normalization, which divides by the variance.

## 1. Two global pair diagrams

Let \(g\) be the simple random walk Green function and \(H=g*g\). Write \(\langle x\rangle=1+|x|\); the standard bounds are \(g(x)\asymp\langle x\rangle^{2-d}\) and \(H(x)\asymp\langle x\rangle^{4-d}\) (also AOSS, §3). Thus their sums over balls of radius \(r\ge1\) are \(O(r^2)\) and \(O(r^4)\). Define
\[
 I(x,y)=\sum_a H(a)g(x-a)g(y-a),\qquad
 J(x,y)=\sum_a g(a)g(x-a)H(y-a).
\]
For the additive local count \(L(x)=\sum_{s,t\ge0}1_{\{X_s+Y_t=x\}}\), \(\mathbb E L(x)=H(x)\) and
\[
 \mathbb E[L(x)L(y)]
 \le (H(x)+H(y))H(x-y)+2I(x,y).
 \tag{2}
\]
Indeed, split into the four weak coordinatewise orders of the two time pairs; repetitions may be counted twice. Matched orders give the ordinary two-step potential term; crossed orders, conditional on the sum at the two smaller times, give \(I\) since the two increments use different walks.

For the tree bound we count only a subrange of the strict left side: at each spine level \(i\ge1\), if a left child exists, retain just its first left-child bush, including that child. The probability of retention is \(p=\mu(0)>0\): if ordinary offspring have law \(\mu\), then the size-biased draw \(l\) and uniform spine child give \(p=\sum_{l\ge1}(l-1)\mu(l)=\mu(0)\). Selection depends only on the spine offspring data, so these independent Bernoulli choices leave the retained bushes independent ordinary critical \(\mu\)-trees, with independent first-edge increments and independent of the spine trajectory. Let \(L_*(x)\) count their visits. Its first moment is \(p(g-\delta_0)*(g-\delta_0)(x)\asymp H(x)\): the two strict time sums come from \(i\ge1\) and the edge from the spine to the bush root. The comparison at zero uses \(g(0)>1\), and \(g-\delta_0=g\) away from zero.

For a single ordinary critical tree rooted at zero, its occupation pair moment is at most \(C_\mu\sum_b g(b)g(x-b)g(y-b)\). For ancestor–descendant pairs, the terms with \(b=x\) or \(b=y\) already bound the expected pairs, since each ancestral site has mean density \(g\). If the two target vertices are in distinct child bushes below their common ancestor \(b\), independence and the offspring factorial second moment bound the contribution at \(b\) by \(C_\mu g(b)(g-\delta_0)(x-b)(g-\delta_0)(y-b)\). All quantities are sums of nonnegative terms so these decompositions work before and after monotone limits. For two tree visits from the **same retained bush**, summing the spine-to-bush first moment of its location therefore gives \(C_\mu I(x,y)\). For visits from **different retained bushes**, order the spine levels \(i<j\): the first site along the spine has density at most \(g(a)\), the visit at \(x\) from its bush contributes at most \(g(x-a)\), and the walk from that spine level to the second followed by its independent visit contributes at most \((g*g)(y-a)\). Interchanging \(x,y\) for the other order proves
\[
        \mathbb E[L_*(x)L_*(y)]\le C_\mu\big(I(x,y)+J(x,y)+J(y,x)\big).
 \tag{3}
\]
This construction avoids any third offspring moment of the original law.

Here are the exact uniform diagram bounds needed. If \(r\le\langle x\rangle,\langle y\rangle\le4r\), then
\[
 I(x,y)+J(x,y)+J(y,x)
       \le C r^{4-d}\langle x-y\rangle^{4-d}.
 \tag{4}
\]
If \(\langle y\rangle=R\ge8\,\langle x\rangle=8r\), then
\[
 I(x,y)+J(x,y)+J(y,x)\le C r^{4-d}R^{4-d}.
 \tag{5}
\]
We give the truncated calculation to cover \(d=5,6\) without using a divergent \(g*g*g\). For \(b=\langle q\rangle\le C_0R\), the truncated convolution \(\sum_{|a|\le C_1R}g(a)H(q-a)\) and its swapped-factor analogue are bounded by a constant times
\[
 D_d(R,b)=
 \begin{cases}
 R,&d=5,\\
 1+\log_+(R/b),&d=6,\\
 b^{6-d},&d\ge7.
 \end{cases}
\]
Indeed the two \(b/4\)-neighborhoods of zero and \(q\), and the region outside both up to distance \(2b\), contribute \(O(b^{6-d})\) by the ball sums. At distance \(\asymp2^j b\), \(j\ge1\), the contribution is \(O((2^j b)^{6-d})\); sum up to \(C R\). Bounded \(b,R\) are absorbed in the same bound. In all cases
\[
 R^{2-d}D_d(R,b)\ \lesssim\ R^{4-d}b^{4-d}
 \qquad(1\le b\le C_0R).
 \tag{6}
\]
For \(d=6\) this uses \(x^2(1+\log_+(1/x))=O(1)\) when \(0<x\le C_0\).

For (4), split at \(|a|\le r/4\), \(|a|\ge 16r\), and the intermediate region. The first and last regions give \(O(r^{8-2d})\) for every diagram: near zero use the appropriate ball sum and the other factors' distances \(\gtrsim r\); far away sum \(|a|^{8-3d}\). In the intermediate region use \(H(a)\lesssim r^{4-d}\) for \(I\), and sum the remaining \(g g\) product to get \(H(x-y)\). For \(J,J^{\mathrm{op}}\) use \(g(a)\lesssim r^{2-d}\), and apply (6) to the remaining truncated convolution with \(b=\langle x-y\rangle\). Since \(b\lesssim r\), all contributions have the bound (4).
For (5), split at \(|a|\le R/3\), \(|a|\ge 4R\), and the intermediate annulus. On the first region the factor centered at \(y\) has size \(O(R^{2-d})\) if it is \(g\), and \(O(R^{4-d})\) if it is \(H\). In the former case the remaining truncated \(gH\) sum is bounded by (6) with \(b=r\); in the latter the full \(gg\) sum is \(H(x)\). In the intermediate annulus the factors centered at 0 and \(x\) are comparable in scale to their powers at \(R\); sum the remaining factor centered at \(y\) using its ball sum. This and the region \(|a|\ge4R\), where all three factors are comparable to their powers of \(|a|\), contribute \(O(R^{8-2d})\le C r^{4-d}R^{4-d}\). This proves (5). The term \((H(x)+H(y))H(x-y)\) in (2) also has (4) and (5).

## 2. Assemble the all-target comparison

Take the start at zero by translation. For finite \(B\) put \(B_i=B\cap\{2^i\le\langle x\rangle<2^{i+1}\}\) for \(i\ge0\), \(\eta_i=2^{i(4-d)}\operatorname{Cap}_{d-4}(B_i)\) for nonempty \(B_i\), and \(\eta_i=0\) otherwise. Then both the additive hitting probability and the strict left tree hitting probability are
\[
                   \asymp \min\{1,\sum_{i\ge0}\eta_i\}.             \tag{7}
\]
For the upper bounds split each nonempty annulus into at most \(C_d\) boxes of diameter at most \(2^i/50\) for large \(i\). Translate each nonempty piece at one of its own points, making the target contain zero. The starting displacement then has magnitude comparable to \(2^i\) and is at least twice the piece diameter in the \(1+\max\) convention. Apply AOSS Theorems 1.2 and 1.5 with two walks to each piece; the capacity of a piece is at most that of its entire shell. The finitely many small annuli use the trivial bound, since a nonempty piece has capacity at least one. Sum and truncate at one.

For the lower bound in either model use respectively \(D(x)=L(x)\) or \(L_*(x)\). For every nonempty shell let \(\nu_i\) be a probability measure minimizing the \((d-4)\)-energy on that shell, and use \(Z_i=\sum_{x\in B_i}\nu_i(x)D(x)/H(x)\). Then \(\mathbb E Z_i\asymp1\), and (4) gives \(\mathbb E Z_i^2\lesssim \eta_i^{-1}\). If \(|i-j|\ge4\), (5) gives \(\mathbb E Z_i Z_j\lesssim1\); if \(0<|i-j|\le3\), use Cauchy–Schwarz. With \(Z=\sum_i\eta_i Z_i\), \(U=\sum_i\eta_i\), this gives \(\mathbb E Z\asymp U\) and \(\mathbb E Z^2\lesssim U+U^2\): in each nearby-shell cross term use \(\sqrt{\eta_i\eta_j}\le(\eta_i+\eta_j)/2\). The second moment lower bound for \(\Pr(Z>0)\) proves (7). For the tree, every counted vertex belongs to the strict left side, which suffices.

The full invariant tree contains the strict left-bush range. Its right bushes after level zero have the reflected left-bush law, and its spine is ordinary walk, contained in law in the sum of two walks. The remaining bushes are attached at the root, and their number has mean one. Their union hitting probability is at most the probability \(q_B\) that a single ordinary critical bush begun at a uniform neighbor of zero hits \(B\). The strict left-bush range itself hits \(B\) with probability at least \(\Pr(S_2=0)p q_B\), by examining the first left bush at spine level two on the event that the spine returns to zero there and that this bush exists. Hence the full tree satisfies (7) as well. Translation makes the constants independent of the starting point. Finite truncation \(B\cap[-L,L]^d\uparrow B\) and monotone convergence give the all-target comparison for arbitrary \(B\subset\mathbb Z^d\).

## 3. Replace independent factors, and reset in the recurrent regime

Conditional on all ranges but one tree, a hit of \(A\) by their sum plus \(z\) is a hit by that one tree of the random set
\[
    B=A-z-\sum_{\text{all other factors}}U_i .
\]
This is a measurable countable lattice set: for each \(b\), membership is a countable union over lattice tuples of finite intersections of range membership events. Each range membership in turn is a countable union over the corresponding walk times or countable tree labels. Apply the all-target comparison to \(B\cap[-L,L]^d\) first, with constants independent of the realization and \(L\), and let \(L\to\infty\) on both sides, using the independence of the replacement walks from every other range. Repeat one factor at a time. This compares the sum hit probability with that of \(k\) independent ordinary walks by factors depending only on \(d,M,N\) and the offspring laws. For \(d>2k\), AOSS Theorem 1.5 gives (1). Expected vertex occupation of the full tree is at most a constant times \(H\): sum the expected \(\sigma^2=\mathbb E \xi(\xi-1)\) off-spine bushes per positive spine level and the single mean root contribution, plus the spine itself. Hence the expected number of tuples at a fixed site is at most \(C g^{*k}(x)<\infty\), proving the stated finite local count.

For the converse regime we only need that \(k\) independent ordinary walks have a probability at least \(c(d,k)>0\), uniformly over sites, of representing a prescribed \(x\) by a sum. Here is a direct check when \(d\le2k\). Let \(g_n=\sum_{s=0}^n p_s\) and \(L_n(x)\) be the count of such tuples with all times at most \(n\). Write \(v_n=n^{k-d/2}\) if \(d<2k\), and \(v_n=\log(2+n)\) when \(d=2k\). The first moment is \(g_n^{*k}(x)\), and for each fixed \(x\) it is at least \(c v_n\) for all sufficiently large \(n\) (the threshold may depend on \(x\), not the constant): sum over total times \(s\le n\), count the \(\binom{s+k-1}{k-1}\) tuples, and use \(p_s(x)\ge c s^{-d/2}\) for sufficiently large \(s\) of the compatible parity. Also \(\sup_y g_n^{*k}(y)\le C v_n\) from \(\sup_y p_s(y)\le C(1+s)^{-d/2}\) up to total time \(kn\). For a pair of representing tuples, split by which of the two times is smaller in each coordinate, then relax the smaller times and time gaps to lie independently in \([0,n]\). For each of the at most \(2^k\) order choices with \(j\) increments going into one tuple and \(k-j\) in the other, the bound is
\[
 \sum_a g_n^{*k}(a)\,g_n^{*j}(x-a)\,g_n^{*(k-j)}(x-a)
 \ \le\ \big(\sup_y g_n^{*k}(y)\big)g_n^{*k}(0),
\]
where the convolution identity uses symmetry and \(g_n^{*0}=\delta_0\). Thus \(\mathbb E L_n(x)^2\le C v_n^2\). The second moment estimate and the first moment lower bound give the uniform probability \(c(d,k)>0\) for the unlimited-time sum. If times strictly greater than the initial time are required in each ordinary walk, let all take one step first and apply the same bound to the residual translate, retaining uniformity.

Apply the all-target comparison to the left-bush ranges only. The transient parameter restriction was not used for replacement; it originally enters only through AOSS Theorem 1.5, which is not used here. On conditioning on the ordinary trajectories through time \(m\), the first \(m\) spine edges, and all bushes attached up to level \(m\), the shifted ordinary futures and strict left bushes from levels \(>m\) are independent with the respective original laws, up to their known shifts. The tree statement follows directly from independence along the spine and the absence of a retained left bush at the distinguished root. The probability of a fresh representation of a specified site is therefore bounded below by \(c'>0\), independently of the revealed shifts and the level \(m\). For fixed \(m_0\), the event of a representation using only indices \(>m_0\) has conditional probability at least \(c'\) under every such filtration at \(m\ge m_0\). These filtrations increase to the whole underlying data. Martingale convergence makes the indicator of this event almost surely at least \(c'\), hence one. Take the intersection over \(m_0\) and sites to obtain the asserted simultaneous recurrence.
