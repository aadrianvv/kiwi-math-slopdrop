# A moment boundary for endogeny of discounted tree sums

Fix a model of [Aldous–Bandyopadhyay (2005), §4.4, equations (35)–(39) and Conjecture 34](https://projecteuclid.org/journals/annals-of-applied-probability/volume-15/issue-2/A-survey-of-max-type-recursive-distributional-equations/10.1214/105051605000000142.pdf#page=30). We require \(1\le N<\infty\) a.s., finite \(\mathbb EN\), and nonnegative, nonzero auxiliary reward \(\eta\) independent of the entire offspring/edge law, with zero in its support. The lower ray supremum \(X\) is assumed finite a.s. Let \(J=\#\{i:\xi_i=1\}\).

**Theorem.** If \(\mathbb E J^{1+\delta}<\infty\) for some \(\delta>0\), then the nonendogeny conclusion of Conjecture 34 does hold: for every nonzero homogeneous fixed point \(Y\), all its Corollary 33 solutions with \(a>0\) are nonendogenous. Without the additional power moment it can fail even for a model with \(\mathbb EN=2\), with \(\mathbb E[N(\log(e+N))^m]<\infty\) for every finite \(m\ge0\), and with nonconstant bounded rewards. This is a statement about sufficient moment assumptions and counterexamples, not a complete classification of all critical unit-link laws. If no edge weight exceeds one and \(\mathbb EJ<1\), no extra power moment is needed. Nor is it needed if there is a positive probability of an expanding edge.

The companion strict-discount Sibuya counterexample instead has infinite original mean. The finite-mean construction here strengthens the critical-unit example without changing its mechanism. Existing smoothing-transform results such as [Alsmeyer–Biggins–Meiners](https://arxiv.org/abs/0906.3133) and the [min-type counterpart](https://arxiv.org/abs/0907.0300) give much more precise laws in regimes with a characteristic exponent and their hypotheses. We do not use those classifications or claim priority for the familiar tail ratio in the constant-discount model. For the present critical-unit example \(\mathbb E\sum_i\xi_i^t=1+c^t>1\) at every finite \(t>0\), and the lower boundedness theorem of [Aïdékon–Hu–Shi](https://arxiv.org/html/2409.01048v1#S1) does not apply. The construction also uses only elementary parts of the classical [infinite-mean process theory](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/on-the-asymptotic-behaviour-of-branching-processes-with-infinite-mean/8B3E0ED5721A8272F1B443BF246091F4).

## 1. A tail ratio rules out endogenous nonminimal solutions

Put \(L(v)\) for the product of weights from the root to \(v\). We first show
\[
 \max_{|v|=n}L(v)\longrightarrow0\quad\text{a.s.}
 \tag{1}
\]
For bounded \(X\), let \(M=\operatorname{ess\,sup}X\), \(H=\operatorname{ess\,sup}\eta>0\), \(B=\operatorname{ess\,sup}\max_i\xi_i\). The first-edge recursion for the lower sum gives \(M=H+BM\): the lower bound follows by choosing a maximal-weight child and independently sampling \(X\) arbitrarily near \(M\) at that child and \(\eta\) arbitrarily near \(H\). This also rules out \(B=\infty\). Hence \(B<1\) and (1) holds.

For unbounded \(X\), fix a positive rational \(\varepsilon\) and positive integer \(C\). Every finite path extends, and the increasing finite-depth lower maxima converge to \(X\). Thus some finite-depth trial for \(X>C/\varepsilon\) has probability \(p>0\). Explore the tree in breadth-first order with prefix-closed data exposure. When an as yet unexposed vertex with \(L(v)\ge\varepsilon\) is reached, perform this trial in its subtree, revealing all data needed to the fixed finite depth. All revealed sets are finite a.s. Before this trial the vertex's own innovation and all its descendant innovations are fresh, so the conditional success probability is \(p\). The breadth-first procedure reaches every vertex not already exposed in a trial (each generation is finite). Infinitely many vertices of weight at least \(\varepsilon\) then imply infinitely many trial starts, as each trial exposes only finitely many vertices. The probability that the first \(j\) such trials all exist and all fail is at most \((1-p)^j\) by conditioning at their successive starts. A success gives \(X>C\), since the incoming weight is at least \(\varepsilon\) and all rewards are nonnegative. On the event of infinitely many high-weight vertices, this holds almost surely for every integer \(C\), contradicting finiteness. Taking the rational \(\varepsilon\)'s proves (1).

Let \(Q(x)=\mathbb P(Y>x)\) for a nonzero finite homogeneous fixed point. Suppose that for some \(b>1\) and \(\rho>0\),
\[
 Q(bx)\ge\rho Q(x)\qquad(x>0).
 \tag{2}
\]
We may take \(0<\rho\le1\). In the canonical homogeneous RTP, conditional on offspring/edge data through level \(n-1\), the cdf of the root at \(x\) equals
\[
  \prod_{|v|=n}(1-Q(x/L(v))),
 \tag{3}
\]
with factor one when \(L(v)=0\). Indeed the root equals the maximum of \(L(v)Y_v\) over that level, whose states are independent copies and independent of the data above. By bounded martingale convergence, for every rational \(x>0\) this tends to the conditional cdf \(F_{\rm env}(x)\) given the entire edge environment. For rational \(y>x>0\), iterate (2) \(k\) times with \(b^k x\ge y\). Then \(Q(y/L)\ge\rho^k Q(x/L)\). By (1), eventually \(Q(x/L(v))\le1/2\) uniformly at level \(n\), and, for \(0\le q\le1/2,\ 0\le a\le1\),
\[
 1-aq\le (1-q)^{a/2}.
\]
(The two relevant logarithms are bounded by \(-aq\) above and \(-2q\) below, respectively.) Hence \(F_{\rm env}(y)\le F_{\rm env}(x)^{\rho^k/2}\). Whenever the conditional probability of \(Y>0\) is positive, some rational \(x>0\) has \(F_{\rm env}(x)<1\), so the conditional support is unbounded. This set of environments has positive probability.

Independently add the \(\eta\)'s to the homogeneous RTP. The standard monotone finite-path construction of Corollary 33 gives the inhomogeneous state \(B_a\) as the limit of the path maximum of the first \(n\) discounted rewards plus \(aL(v)Y_v\). Extending an optimizing path using the homogeneous equality preserves the boundary term, hence gives monotonicity. At every depth the maximum boundary term is \(aY_{\varnothing}\), so \(aY_{\varnothing}\le B_a\le X+aY_{\varnothing}<\infty\). The finite-path construction has law \(T^n({\rm Law}(aY))\) by level independence, and its process limit is the invariant RTP with marginal \(\mu_a\). Since \(\eta\) is independent of the homogeneous process and environment, \(Y_{\varnothing}\) still has conditionally unbounded support on a positive-probability event given **all** innovations including the rewards. The lower bound forces the same for \(B_a\) when \(a>0\); a finite innovation-measurable variable cannot have that property. This proves nonendogeny under (2).

If \(\mathbb P(\max_i\xi_i\ge b)>0\) for some \(b>1\), selecting a maximal child shows \(Q(bx)\ge\mathbb P(\max_i\xi_i\ge b)Q(x)\). Otherwise all weights are at most one. When \(\mathbb EJ<1\), choose \(c_0<1\) so \(m_0=\mathbb E\#\{i:\xi_i>c_0\}<1\), possible by dominated convergence using \(\mathbb EN<\infty\). A union bound in the homogeneous recursion gives \(Q(x)\le m_0 Q(x)+(\mathbb EN)Q(x/c_0)\). This gives (2) again, without needing a Kesten–Stigum moment condition.

## 2. The critical unit process with a power moment is impossible here

Assume \(\xi_i\le1\) a.s. If \(\mathbb EJ>1\), or if \(J=1\) a.s., there is an infinite unit-weight ray with positive probability. Pick such a ray measurably using only the edge environment (first child with an infinite unit-descendant tree at every step). Independent rewards of positive value with probability bounded below give infinite sum on this ray almost surely conditional on its existence. This contradicts \(X<\infty\) a.s.

Suppose then that \(\mathbb EJ=1\) with nonconstant \(J\) and \(\mathbb E J^{1+\delta}<\infty\), replacing \(\delta\) by a number in \((0,1]\) if needed. The unit clusters are critical Galton–Watson trees, finite almost surely. If there are no other positive-weight edges, the probability \(q=\mathbb P(Y>0)\) would satisfy \(1-q=g(1-q)\) for the pgf \(g\) of \(J\), forcing \(q=0\) by strict convexity and criticality. Thus a nonzero homogeneous fixed point forces \(\mathbb P(\#\{i:b\le\xi_i<1\}>0)>0\) for some \(0<b<1\).

Collapse each unit cluster, retaining only exits with weights at least \(b\) and strictly less than one. The resulting number \(S_b\) of children is finite a.s. and has infinite mean. Indeed a vertex's membership in a given unit generation is determined by ancestor innovations, independent of its own number \(R_b\) of such exits; therefore every unit generation contributes \(\mathbb ER_b>0\) to \(\mathbb ES_b\). Block exploration leaves the exits' subtrees fresh and independent. Truncating the number of retained exits per block at a sufficiently large deterministic integer \(M\) produces a bounded-offspring Galton–Watson process with offspring \(\min(S_b,M)\) of mean greater than any specified \(\lambda>b^{-1/\delta}\).

With positive probability this truncated process has population \(D_n\ge(\lambda')^n\) eventually, for any fixed \(b^{-1/\delta}<\lambda'<\lambda\). To see this directly, a finite sequence of generations with at least two offspring at every node can start from any prescribed large count. At count \(z\), the probability the next count is below \(\lambda z\) is at most \(\theta^z\) with \(\theta<1\) by the elementary exponential-moment bound for a sum of bounded i.i.d. variables of mean \(>\lambda\). The sum of these bounds along counts at least \(z\lambda^j\) is less than \(1/2\) for \(z\) large. Every retained block at collapsed generation \(n\) has incoming weight at least \(b^n\).

Let \(q_h\) be the survival probability to height \(h\) of a unit cluster. As in the preceding section, \(q_{h+1}=q_h-d(q_h)\), where \(d(u)=g(1-u)-(1-u)\). The summand bound \(0\le(1-u)^k-1+ku\le \min(ku,(ku)^2/2)\le(ku)^{1+\delta}\) gives \(d(u)\le C u^{1+\delta}\). For large \(h\), \(q_{h+1}^{-\delta}-q_h^{-\delta}\le C'\), by \((1-v)^{-\delta}-1\le C''v\) for \(v\le1/2\). Hence \(q_h\ge C_1 h^{-1/\delta}\) for all large \(h\).

Choose \(h_n=\lceil n b^{-n}\rceil\). Conditional on all previous block explorations, the blocks at generation \(n\) are independent fresh unit trees; on blocks reaching height \(h_n\), choose a deterministic path of that length using only offspring. The independent rewards along that path sum to at least \(\beta_0 h_n\) with probability at least \(1/2\) for some constant \(\beta_0>0\) (compare to the count of rewards above a fixed positive threshold). The probability no block provides such a path, on \(D_n\ge(\lambda')^n\), is at most \(\exp(-(\lambda')^n q_{h_n}/2)\), summable since \(\lambda' b^{1/\delta}>1\). On the positive-probability eventual-growth event, almost surely such paths exist at all sufficiently large \(n\). Their discounted contributions are at least \(\beta_0 b^n h_n\to\infty\), contradicting \(X<\infty\) a.s. This eliminates the critical-unit case under the power moment, proving the positive part of the theorem.

## 3. All logarithmic moments do not suffice

Fix any \(0<c<1\). At each vertex put one \(c\)-edge and \(K\) unit edges, independently across vertices, where
\[
 \mathbb P(K=k)=A k^{-2}\exp[-(\log k)^{1/3}]\quad(k\ge2).
\]
Choose \(A\) to make \(\mathbb EK=1\), with the remaining probability at zero. Then \(\mathbb E[K(\log(e+K))^m]<\infty\) for each finite \(m\) by comparison with \(\int s^m e^{-s^{1/3}}ds\). The original mean is two. Rewards are independent Bernoulli \((1/2)\).

Collapse the finite critical unit clusters as above; now every original vertex contributes one exit, so the block pgf \(h\) obeys \(h(s)=s g(h(s))\), where \(g\) is the pgf of \(K\). Put \(d(u)=g(1-u)-(1-u)\), \(\psi(u)=1-h(1-u)\), and \(r=\psi^{-1}=d(u)/(1-u+d(u))\). As \(t=\log(1/u)\to\infty\),
\[
 d(u)\asymp u t^{2/3}e^{-t^{1/3}},\qquad
 u d'(u)-d(u)\gtrsim u e^{-t^{1/3}}.
\]
For the lower bound on \(d\), sum \(ku/2\) on \(k\ge2/u\); the mean tail there is comparable to \(\int_t^\infty e^{-s^{1/3}}ds\asymp t^{2/3}e^{-t^{1/3}}\). For the upper bound use \(\min(ku,(ku)^2/2)\) on either side of \(1/u\); the truncated second moment is \(O(u^{-1}e^{-t^{1/3}})\) by splitting the sum at \(e^{t-2t^{1/3}}\), since above this cutoff \((\log k)^{1/3}\ge t^{1/3}-O(t^{-1/3})\). For the derivative bound use \(u d'(u)-d(u)=\mathbb E[\mathbb P({\rm Bin}(K,u)\ge2\mid K)]\) and restrict to \(2/u\le k\le4/u\).

It follows that \(p(t)=-\log r(e^{-t})\) satisfies
\[
 p(t)=t+t^{1/3}-\tfrac23\log t+O(1),\qquad p'(t)\ge1+\gamma t^{-2/3}
\]
for large \(t\). The orbits from any fixed \(t>0\) increase to infinity, and \(p^{\circ j}(t)=O((j+1)^{3/2})\) by applying the concave power \(2/3\) to the increment bound \(p(t)-t=O(t^{1/3})\). By the mean value theorem the gap between any two distinct orbits diverges, since after a finite start it is multiplied at step \(j\) by at least \(1+\gamma'/ (j+1)\).

If \(D_n\) counts blocks at collapsed generation \(n\), the pgf bound
\[
 \mathbb P(D_n>e^{n^2})\le(1-e^{-1})^{-1}\psi^{\circ n}(e^{-n^2})
 \le C e^{-n^2/2}
\]
holds eventually: the last inequality is equivalent to \(p^{\circ n}(n^2/2)<n^2\), which follows because each increment below \(n^2\) is \(O(n^{2/3})\). For a fresh unit tree's survival probability \(q_h\), \(t_h=\log(1/q_h)\) eventually satisfies \(t_{h+1}-t_h\ge C e^{-t_h^{1/3}}\), by its exact iteration and the lower bound on \(d\). For large \(h\) we must have \(t_h\ge (\tfrac12\log h)^3\): otherwise for all sufficiently large \(j\le h\) each of the increments up to \(h\) is at least \(C h^{-1/2}\), which would give \(t_h\gtrsim \sqrt h\), a contradiction. Thus the maximum height \(H_n\) among the \(D_n\) fresh blocks is at most \(e^{\varepsilon n}\) eventually almost surely for every \(\varepsilon>0\), by conditioning on the previous blocks and bounding the exceptional probability by \(C e^{-n^2/2}+\exp(n^2-\gamma''\varepsilon^3 n^3)\). Choose \(0<\varepsilon<-\log c\). Just as in the simpler critical-unit construction, \(\sum_n c^n(H_n+1)<\infty\) is an offspring-only upper bound on all ray sums.

For completeness, the precise homogeneous and inhomogeneous conclusions depend only on the two facts just checked, divergence of the iterate gaps and that uniform summable bound. Choose a strictly decreasing continuous tail \(Q\) with \(Q(x/c)=r(Q(x))\) by interpolation on \([1,1/c]\) and iteration of \(r\) and its inverse; it has endpoints \(1,0\) since \(r(u)<u\) in the interior. For \(q_n=Q(x/c^n)\), \((1-q_n)^{D_n}\) is a bounded martingale of mean \(1-Q(x)\), with second moment \(1-\psi^{\circ n}(2q_n-q_n^2)\). The latter tends to \(1-Q(x)\): in the log coordinate it applies \(p^{\circ(-n)}\) after a bounded shift of \(p^{\circ n}(-\log Q(x))\). Diverging gaps force the shifted inverse to converge to the same starting coordinate. The martingale is therefore zero–one in the limit. At a common dense countable set of thresholds closed under \(x\mapsto x/c\) this gives an offspring-measurable threshold variable \(W_v>0\) with cdf \(1-Q\) at every original vertex \(v\). The identity expressing the martingale at a block as the product of the martingales of its exits at the scaled threshold gives \(W_v=c\max_{\rm exits}W_e\). Splitting the finite block at its root yields the original-child homogeneous recursion. Thus \(W\) is an endogenous homogeneous RTP for the original, finite-mean model.

The additive lift of §1 gives endogenous \(B_a\) with precisely the Corollary 33 laws, since now both \(W\) and \(X\) are functions of the correct innovations. For \(b>a\ge0\), conditional on offspring choose finitely many initial block generations so the offspring-only bound on the remaining reward tail is below \((b-a)W_{\varnothing}\). The finitely many rewards in the initial generations can all vanish with positive conditional probability. Then \(X<(b-a)W_{\varnothing}\), and \(B_b\ge bW_{\varnothing}>aW_{\varnothing}+X\ge B_a\). Together with the pathwise order this proves distinctness of all the laws, including from the minimal law. This completes the all-logarithmic-moments counterexample and the stated moment boundary.
