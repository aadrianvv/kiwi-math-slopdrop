# Harmonic-ray offspring dominate the biased trajectory in likelihood-ratio order

Let a leafless Galton–Watson tree have nonconstant offspring law \(p=(p_k)_{k\ge1}\) and \(1<m=\sum k p_k<\infty\). For any fixed \(0<\lambda<m\), let \(X_n\) be the walk, started at the original root, that weights the parent by \(\lambda\) and each child by one, and let \(\Xi_j\) be the vertices of its limiting harmonic ray. Write \(\nu(v)\) for the number of children of \(v\) in the original rooting. The empirical distributions of \(\nu(X_n)\) and \(\nu(\Xi_j)\) converge almost surely, respectively, to deterministic laws \(\pi_{\rm walk}\) and \(\pi_{\rm harm}\). The ratio
\[
                        \frac{\pi_{\rm harm}(k)}{\pi_{\rm walk}(k)}
                 \quad\text{is strictly increasing on }\{k:p_k>0\}.
\tag{1}
\]
In particular every nontrivial upper tail is strictly larger for the harmonic ray: for an integer \(j\) with \(0<\sum_{k\ge j}p_k<1\), one has \(\pi_{\rm harm}([j,\infty))>\pi_{\rm walk}([j,\infty))\). Both empirical first moments converge almost surely to the respective finite means; the harmonic-ray mean is strictly larger.

This answers the conjecture immediately following Theorem 2 of [Shen Lin, *Bernoulli* 25 (2019), 3652–3672, §1](https://projecteuclid.org/journals/bernoulli/volume-25/issue-4B/Harmonic-measure-for-biased-random-walk-in-a-supercritical-GaltonWatson/10.3150/19-BEJ1106.pdf#page=3), which is the strict **mean** comparison for \(1<\lambda<m\), not the separate subsequent questions about dependence on \(\lambda\). Lin already proved the mean comparison for \(0<\lambda\le1\). His [July 2017 v2, Theorem 2(ii) and §§6–7](https://arxiv.org/pdf/1707.01811v2) asserted the all-bias mean comparison; the [November 2017 v3 revision notice](https://arxiv.org/abs/1707.01811v3) explicitly notes the previous proof was incomplete, and the final printed version retains the all-bias statement as conjectural. The argument here replaces that proof by a monotone factorization giving the stronger distributional comparison. The stationary formulas and ergodic inputs used below are those of Lin, Aïdékon, and Lyons–Pemantle–Peres; those are not new. Targeted searches for the full-bias comparison or likelihood-ratio refinement did not locate a later proof.

## 1. The two degree marginals

In a fresh tree with an added parent at its root, let \(B\) denote the quenched probability to escape without visiting that parent. Let \(B,B_1,B_2,\ldots\) be independent copies of this variable, put \(S_k=B_1+\cdots+B_k\), and set \(a=\lambda-1\). In Lin's conductance convention, the root conductance conditional on \(k\) children has law \(S_k\) (his (2)). We have \(0<B\le1\) almost surely by transience. If \(\lambda<1\), the walk on a tree with at least one child at every vertex can be coupled in distance from the added parent above the one-dimensional walk with upward probability \(1/(1+\lambda)\), until the latter hits that parent. This gives \(B\ge1-\lambda\), so \(a+B\ge0\). For \(\lambda\ge1\) the last inequality is immediate.

From Lin's harmonic stationary density (7) and the Aïdékon walk stationary density in his Proposition 4 and (11), the respective unnormalized root-offspring weights at \(k\) are
\[
 p_k h_k,\quad p_k w_k,\qquad
 h_k={\mathbb E}\left[\frac{B S_k}{a+B+S_k}\right],\qquad
 w_k=(\lambda+k){\mathbb E}\left[\frac{B}{a+B+S_k}\right].
\tag{2}
\]
For \(k\ge1\) all these multipliers are positive. Positivity of \(a+B\) in the weak sense suffices: \(S_k>0\). We have \(h_k\le1\). By exchanging each \(B_i\) with \(B\) in the denominator, \(\mathbb E[B/(a+B+S_k)]=k^{-1}\mathbb E[S_k/(a+B+S_k)]\le1/k\). Hence \(w_k\le1+\lambda\). Both normalizers \(\bar h=\sum p_k h_k,\bar w=\sum p_k w_k\) are finite and positive, and the normalized laws have finite first moments because \(m<\infty\).

Lin, §§5–6, invokes the ergodicity of both stationary processes and transfers their mean occupations to the tree rooted at the actual starting vertex. Here that transfer also gives every bounded test and the first moment directly. For the harmonic ray, the stationary tree law is equivalent to GW, and the descendant transitions are precisely harmonic choices, so Birkhoff applies to the actual law. For the trajectory, the stationary law on the two trees glued at the root edge, with the marked parent ray in the first tree, has a strictly positive finite density with respect to the unweighted product construction with that mark (Proposition 4). Birkhoff under the stationary augmented law therefore applies also under the unweighted construction. To pass to the ordinary walk in the second tree, generate that walk first, and at each exit from its root of offspring \(k\) couple the augmented walker to it by an independent trial: continue with the same child with probability \(k/(\lambda+k)\), otherwise jump into the added parent. Prior to such a jump this gives the correct augmented transition law. The ordinary walk is transient, so it has a finite number \(R\) of root exits almost surely, and conditional on its full path the chance that all trials continue is \((k/(\lambda+k))^R>0\). On that event the path and its offspring counts agree in both constructions (the marked-parent orientation in the second tree is the original descendant orientation). Thus any exceptional ordinary path event of positive probability would also be exceptional for the augmented walker, a contradiction. Birkhoff for the countably many indicators \(1_{\{k\}}\), and for the integrable identity test established above, proves the asserted empirical limits and first-moment convergence. The ray can be the loop-erasure of the very same walk: only its harmonic marginal law is used.

## 2. A one-dimensional tilt compares the weights

For \(t\ge0\) put
\[
   \phi(t)={\mathbb E}e^{-tB_1},\qquad
   \psi(t)={\mathbb E}[B_1e^{-tB_1}],\qquad
   g(t)={\mathbb E}[B e^{-t(a+B)}].
\]
The representation \(1/u=\int_0^\infty e^{-tu}\,dt\) at \(u=a+B+S_k>0\), followed by Tonelli and independence, gives
\[
     h_k=k\int_0^\infty g(t)\phi(t)^{k-1}\psi(t)\,dt,\qquad
     w_k=(\lambda+k)\int_0^\infty g(t)\phi(t)^k\,dt.
\tag{3}
\]
The integrals are finite by (2). Let \(Q_k\) be the probability measure with density proportional to \(g(t)\phi(t)^k\) on \([0,\infty)\). Then
\[
               \frac{h_k}{w_k}
                =\frac{k}{\lambda+k}\,
                      {\mathbb E}_{Q_k}\!\left[\frac{\psi(t)}{\phi(t)}\right].
\tag{4}
\]
The function \(\phi\) is decreasing, and \(r(t)=\psi(t)/\phi(t)\) is positive and nonincreasing: \(r'(t)\) is minus the variance of \(B_1\) under tilt \(e^{-tB_1}\). Differentiation is legitimate since \(B_1\) is bounded. The measure \(Q_{k+1}\) is obtained from \(Q_k\) by tilting by the decreasing function \(\phi\). Therefore
\[
 {\mathbb E}_{Q_{k+1}}r-{\mathbb E}_{Q_k}r
       =\frac{\operatorname{Cov}_{Q_k}(r,\phi)}{{\mathbb E}_{Q_k}\phi}\ge0 .
\]
This covariance is nonnegative by applying \((r(s)-r(t))(\phi(s)-\phi(t))\ge0\) to two independent samples. The factor \(k/(\lambda+k)\) in (4) is strictly increasing for every \(\lambda>0\), and the other factor is positive. Thus \(h_k/w_k\) is strictly increasing, without needing strictness of the variance. Multiplication by the fixed constant \(\bar w/\bar h\) gives (1).

Finally, if \(R(k)=\pi_{\rm harm}(k)/\pi_{\rm walk}(k)\) on the support, the difference between harmonic and trajectory expectations of any increasing integrable test is \(\operatorname{Cov}_{\pi_{\rm walk}}(R,f)\). By (4), \(R\) is bounded for this fixed \(\lambda,p\); the covariance is strictly positive whenever \(f\) is nonconstant on the common support, via the two-copy formula. This proves the claimed tails and the strict means. The assertion compares the two path observables at a fixed bias; it says nothing directly about monotonicity of either observable, the walk speed, or the harmonic Hausdorff dimension as the bias varies.