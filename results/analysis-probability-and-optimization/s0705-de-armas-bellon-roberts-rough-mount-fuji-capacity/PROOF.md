# Rough Mount Fuji accessibility on all trees: an exact capacity test

*Research draft. Independently checked; no external peer review.*

Let \(T\) be any infinite locally finite rooted tree. Give vertex \(v\) the label \(Y_v+\theta |v|\), where the \(Y_v\) are independent with a common **arbitrary Borel probability law** \(\mu\) on \(\mathbb R\), and \(\theta>0\). Accessibility means strictly increasing labels along a ray from the root (equivalently \(Y_{\rm child}>Y_{\rm parent}-\theta\) at every edge). The root noise also has law \(\mu\). For \(0<p\le1\), let
\[
  \operatorname{Cap}_p(\partial T)
     =\left[\inf_\nu \iint p^{-|\xi\wedge\zeta|}\,d\nu(\xi)\,d\nu(\zeta)\right]^{-1},
\]
where \(\nu\) ranges over probability measures on infinite rays; the depth of a ray's common prefix with itself is infinite, with kernel one when \(p=1\).

**Theorem.** On \(L^2(\mu)\), set
\[
                   K_\theta f(x)=\int_{\{y>x-\theta\}} f(y)\,d\mu(y),
             \qquad \lambda_*=r(K_\theta).
\]
Then \(0<\lambda_*\le1\), and an accessible infinite ray exists with positive probability **if and only if** \(\operatorname{Cap}_{\lambda_*}(\partial T)>0\). If the support of \(\mu\) is connected by finite chains of steps of length strictly less than \(\theta\), the accessibility probability itself is comparable to this capacity, with constants depending on \(\mu,\theta\) but not on \(T\). The theorem includes atomic or unbounded noise, as well as supports with arbitrarily many gaps; no assertion here concerns \(\theta=0\) or nontree graphs.

**Primary scope.** [De Armas Bellon–Roberts, arXiv:2603.29561v2, Definition 1.1 and §§1.1, 4](https://arxiv.org/pdf/2603.29561v2#page=2) work with uniform noise. Their Theorem 1.2 gives the exact Galton–Watson threshold under \(L\log L\), whereas their Theorem 1.6 and Remark 1.7 give general-tree bounds \(1/(e\,\operatorname{br}T)\le\theta_c(T)\le1/\operatorname{br}T\); they explicitly leave extension to more general noise for future work. Their spectral calculation at uniform noise is prior and imported below. When the positive right eigenfunction has a uniform positive lower bound, as in their uniform-noise Lemma 4.6, the two-sided path estimates also yield the capacity test by the classical first-successful-ray comparison of Lyons. Indeed, conditional on the lexicographically first successful leaf, later leaves have untouched continuations from their divergence vertices, and the uniform lower path estimate controls their conditional success probabilities. Thus the bounded uniform-noise criterion is an application of known methods. The general scope here is all Borel noise, including unbounded laws where that uniform continuation lower bound is unavailable, and arbitrary support components. It uses a direct monotone-state case of the Bernoulli comparison envisioned by [Pemantle–Peres, *Critical RWRE on trees and tree-indexed random walks*, §4](https://arxiv.org/pdf/math/0404042#page=33) and [Pemantle's 1995 survey, Conjecture 1, §5](https://arxiv.org/pdf/math/0404100#page=25); it is not a solution of that conjecture for arbitrary targets.

## 1. The one-component walk always has exponential one-ray survival

Partition \(\operatorname{supp}\mu\) into the equivalence classes \(I\) obtained by joining two support points when a finite chain of support points between them has each successive distance \(<\theta\). These classes are relatively open (a support neighborhood of radius less than \(\theta\) joins its center), so each has positive mass. They are ordered: if \(x<z\) are joined, every support point at an intermediate location joins the same chain, since it is in an interval crossed by one of its steps. Two distinct components have every pair of points at distance at least \(\theta\), so downward transitions between them are impossible for the strict accessibility rule. There are at most countably many classes.

On one class \(I\), let \(K_I\) be \(K_\theta\) with both variables restricted to \(I\) and its integral taken against the **unnormalized** restricted measure \(\mu|_I\); let \(\lambda_I=r(K_I)\). The kernel is bounded and hence Hilbert–Schmidt. A support neighborhood \(J\subset I\) of positive mass and diameter \(<\theta\) gives the rank-one lower bound \(1_J(x)1_J(y)\le K_I(x,y)\) in kernel comparison. Positivity and powers show \(\lambda_I\ge\mu(J)>0\), while \(\|K_I\|_{2\to2}\le\mu(I)\) gives \(\lambda_I\le\mu(I)\).

Both \(K_I\) and \(K_I^*\) have nonzero nonnegative eigenfunctions at \(\lambda_I\). For this elementary compact-operator fact, take a nonzero eigenfunction at a complex eigenvalue of modulus \(r>0\); its modulus \(g\) satisfies \(K_I^n g\ge r^n g\). For real \(z>r\) the positive resolvent applied to \(g\) therefore has norm at least \(\|g\|_2/(z-r)\). Normalize these resolvent vectors and use compactness, as \(z\downarrow r\), to obtain a nonnegative eigenfunction of norm one at \(r\); the same reasoning applies to the adjoint. The eigenfunctions are strictly positive almost everywhere on \(I\). Indeed any two points in \(I\) have a finite directed connecting chain with all transition inequalities strict; small neighborhoods of the intermediate points preserve these inequalities and have positive mass. Consequently for every pair \(x,y\in I\) some power kernel \(K_I^j(x,y)\) is positive. For almost every \(x\), all the identities \(K_I^j h(x)=\lambda_I^j h(x)\) hold simultaneously. If \(h(x)=0\), then integrating the countable family of power kernels against \(h\) forces \(h=0\) almost everywhere, a contradiction. The same argument applies to the adjoint.

Let \(p_n\) be the one-ray probability of success for \(n\) edges restricted to \(I\), with initial noise distributed as \(\mu(\cdot\mid I)\) and future noises still distributed as \(\mu\). Write \(q_n(x)=K_I^n1(x)\), \(S_n=\int_I q_n\,d\mu=\mu(I)p_n\). Then
\[
                         p_n\asymp_I\lambda_I^n,\qquad
                  q_n(x)\le C_I\lambda_I^n \quad(x\in I,n\ge0).      \tag{1}
\]
For the lower bound take the positive right eigenfunction \(h\), necessarily bounded since \(h=\lambda_I^{-1}K_Ih\) almost everywhere and \(K_Ih\le\int_I h\,d\mu\). Comparing \(1\) with \(h/\|h\|_\infty\) gives the lower bound after integration. For the upper bound take the positive left eigenfunction \(\ell\), represented by the nondecreasing function
\[
                \ell(x)=\lambda_I^{-1}\int_{I\cap(-\infty,x+\theta)}\ell(y)\,d\mu(y).
\]
This representative is positive on the support in \(I\) (every support neighborhood sufficiently close to \(x\) on either side is included). Choose \(x_0\in I\) with \(\delta=\mu(I\cap(-\infty,x_0))<\lambda_I\), possible also when there is a lowest atom. On \(x\ge x_0\), integrate \(q_n\) against \(\ell/\ell(x_0)\), and on \(x<x_0\) use \(q_n(x)\le S_{n-1}\), which follows directly by dropping the first transition constraint inside \(I\). Hence for \(n\ge1\),
\[
                       S_n\le \frac{\int_I\ell\,d\mu}{\ell(x_0)}
                                      \lambda_I^n+\delta S_{n-1}.
\]
Iteration gives \(S_n=O_I(\lambda_I^n)\), and the bound on \(q_n\) follows. This argument requires neither a lower bound on the eigenfunction over the whole component nor a compactly supported law.

## 2. Capacity on a component: ordered-state comparison and the pair bound

Fix a terminal depth \(N\). At a vertex \(v\) at depth \(n\) let \(F_v(x)\) be the probability of a successful path to depth \(N\) below \(v\) starting from noise \(x\in I\). Conditional on this state, child subtrees are independent, with child-success functions \(K_I F_w(x)\). Each of these is nonincreasing in \(x\), since \(F_w\ge0\). Let \(\nu_n\) be the distribution of the state at depth \(n\) on an ordinary ray given its first \(n\) tests succeeded within \(I\), and \(a_v=\int F_v\,d\nu_n\). Nonnegative nondecreasing functions of a single real variable are positively associated, by the two-copy formula for covariance and induction on products. Thus
\[
 a_v=1-\mathbb E_{\nu_n}\prod_{w}(1-K_I F_w)
       \ \le\ 1-\prod_w\left(1-\frac{p_{n+1}}{p_n}a_w\right).          \tag{2}
\]
Here \(\mathbb E_{\nu_n} K_I F_w=(p_{n+1}/p_n)\int F_w\,d\nu_{n+1}\) by conditioning an ordinary ray on success one step further. At depth \(N\) the terminal success is one. Backward comparison in (2) bounds the root probability by independent Bernoulli percolation with retention probability \(p_{n+1}/p_n\) on edges into level \(n+1\). This exact finite-height comparison works for arbitrary shapes of descendant subtrees. Let \(N\to\infty\) by local finiteness. [Lyons's sharp tree-percolation bound](https://rdlyons.pages.iu.edu/pdf/rwcpt-pub.pdf#page=5) and (1) give an upper bound \(C_I\operatorname{Cap}_{\lambda_I}\).

For the lower bound, two root paths to depth \(N\) sharing \(k\) edges have joint success probability at most \(p_k\sup_I q_{N-k}^2\le C_I\lambda_I^{2N-k}\) by (1), including identical paths. If \(\nu\) is any finite-energy probability on the boundary, count successful depth-\(N\) vertices with weights given by their \(\nu\)-cylinder masses, divided by \(p_N\). This count has mean one and second moment at most
\[
                        C_I\iint \lambda_I^{-|\xi\wedge\zeta|}
                                                   d\nu(\xi)d\nu(\zeta).
\]
Cauchy–Schwarz, then the decreasing finite-height events and König's lemma, prove the matching capacity lower bound. This proves both inequalities conditional on root noise in \(I\), for rays whose noises stay in \(I\).

## 3. Crossing components, global spectrum and criticality

The maximum of the positive \(\lambda_I\)'s is attained, because \(\lambda_I\le\mu(I)\) and the component masses sum to one. This maximum equals \(r(K_\theta)\). For finitely many components the restricted operator is upper triangular in their increasing order, with these \(K_I\)'s on the diagonal, because it never transitions downward between different components. Its spectral radius is at most the maximum, by back substitution off the diagonal spectra. The finite restrictions converge to \(K_\theta\) in Hilbert–Schmidt norm as the omitted mass tends to zero. A nonzero isolated eigenvalue of a compact operator persists under such operator-norm approximation, by its Riesz spectral projection; this bounds \(r(K_\theta)\) above by the maximum. The reverse bound follows from positivity and \(K_\theta\ge 1_I K_\theta1_I\) as operators on nonnegative functions, using norm bounds on their powers.

Positive capacity at \(\lambda_*\) gives positive accessibility by starting in a maximizing component and using §2. Conversely suppose the capacity is zero. Every descendant tree still has zero capacity at \(\lambda_*\), since the common-prefix kernel changes only by a fixed multiplicative factor when adding its finite stem. The capacity at any smaller parameter is then zero too. By §2 and a countable union over vertices and components, there is no accessible ray eventually staying in one component. If an accessible ray switches components infinitely often, the ordered components it visits increase and are separated by gaps of at least \(\theta\), so its noises eventually stay above any fixed threshold. Choose a threshold with tail mass \(p<\lambda_*\). Remaining in that tail from some vertex onward would give survival of ordinary independent \(p\)-percolation in a descendant tree, which again has zero capacity. This is impossible almost surely, and proves necessity for arbitrary noise.

For uniform noise on \([0,1]\), the operator above is precisely the one-particle mean operator of De Armas Bellon–Roberts, whose Proposition 4.7 gives \(\lambda_*=1/m_c(\theta)\) from their polynomial when \(0<\theta\le1\). Thus for general deterministic trees the criterion is \(\operatorname{Cap}_{1/m_c(\theta)}>0\). In particular \(\operatorname{br}T>m_c(\theta)\) implies survival and \(\operatorname{br}T<m_c(\theta)\) excludes it by Lyons's branching-number theorem; equality genuinely depends on capacity. For instance fix an integer \(m\ge2\) and a uniform-noise parameter with \(m_c(\theta)=m\); in a spherical tree choose degrees \(m\) and \(m+1\) so that the latter have occurred \(\beta\log(n+1)/\log(1+1/m)+O(1)\) times up to level \(n\), with \(\beta\ge0\). This is possible by cumulative rounding after finitely many levels. Then \(D_n\asymp m^n(n+1)^\beta\), the branching number is \(m\), and the optimal equal-split boundary flow has energy comparable to \(\sum_n (n+1)^{-\beta}\). Hence at the same critical branching number survival occurs precisely for \(\beta>1\).
