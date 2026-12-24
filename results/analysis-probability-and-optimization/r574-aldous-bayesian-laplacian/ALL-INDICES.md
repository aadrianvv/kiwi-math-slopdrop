# All ordered eigenvalues: joining the two tails and the tree bulk

[The lower-tail counting proof](LOWER-MERGE.md) and [the upper-tail counting proof](UPPER-MERGE.md) supply separate tree variational profiles. Here we join them with the standard tree bulk and preserve all deterministic true eigenvalues, including global outliers. No random-lift assumption is used.

## 1. Deterministic approximation

Use the common setting of the two notes: deterministic simple connected $d$-regular graphs $G_n$, $d\ge3$ fixed, of girth tending to infinity, unit true weights and the positive unnormalized Laplacian on counting measure. At one time $t=t_n$ with $t/\log n\to c\in(0,\infty)$, observe independent edge counts $N_e\sim\mathrm{Pois}(t)$. Use either empirical weights $N_e/t$ or independent posterior weights $\mathrm{Gamma}(N_e+1,\mathrm{rate}\ t+\beta)$ given the counts, $\beta\ge0$ fixed. The law in the latter case is joint over counts and draws. Let $\lambda_j^0$ and $\lambda_j^W$ be the true and noisy eigenvalues in increasing order including every multiplicity. Put
$$
 E_\pm=d\pm2\sqrt{d-1},\qquad H(z)=\max(E_-,\min(z,E_+)).
$$

Define $F_-$ by minimizing the bottom of the infinite $d$-regular tree Laplacian with finitely many weights changed from one to $[0,1]$, and $F_+$ by maximizing its top with finitely many weights changed from one to $[1,\infty)$. Here minimizing and maximizing mean infimum and supremum. Both use the cost constraint $\sum_eJ(w_e)\le B$, with $J(w)=1-w+w\log w$ in the empirical case ($0\log0=0$), and $J(w)=(1-\sqrt w)^2$ in the posterior case.

Form two **separate** multiset unions:
$$
 \mathcal M_\pm=\{\lambda_i^0:1\le i\le n\}\ \uplus\
 \left\{F_\pm\left(\frac{1-\log k/\log n}{c}\right):1\le k\le n\right\}.
$$
Write $\mu^-_{n,j}$ for the $j$th smallest member of $\mathcal M_-$ and $\mu^+_{n,j}$ for the $j$th largest member of $\mathcal M_+$. All repetitions are retained. Define the deterministic increasing (nondecreasing) list
$$
 \nu_{n,j}
 = H(\lambda_j^0)
   +(\mu^-_{n,j}-E_-)
   +(\mu^+_{n,n-j+1}-E_+),
 \qquad 1\le j\le n.
 \tag{1}
$$
The upper-edge list is indexed from its largest member, hence the reversed index in (1). This prescription does not concatenate three spectra or insert $n$ copies of either tree edge into the middle band.

**Theorem.** Under these assumptions,
$$
 \mathbb E\max_{1\le j\le n}|\lambda_j^W-\nu_{n,j}|\ \longrightarrow\ 0 .
 \tag{2}
$$
In particular the approximation is uniform in probability. It concerns absolute differences of ordered values, not exact atom counts or relative spacings, and does not require convergence of any chosen true eigenvalue. At a tie the multiset construction preserves all copies and the formula is independent of their order. The theorem includes both tree edges.

## 2. The middle band

We prove separately
$$
 \mathbb E\max_{1\le j\le n}|H(\lambda_j^W)-H(\lambda_j^0)|\longrightarrow0 .
 \tag{3}
$$
Let $\sigma$ be the spectral probability measure of the unit tree Laplacian $L_{1,T}$ at a root. Its support is exactly $[E_-,E_+]$. For completeness, the standard positive Schur weight $(d-1)^{-|v|/2}$ bounds the tree adjacency norm by $2\sqrt{d-1}$. Put $q=d-1$ and let $e_k$ be the normalized indicator of sphere $k$ about the root. For $k\ge2$ the adjacency sends $e_k$ to $\sqrt q(e_{k-1}+e_{k+1})$. For each $\phi\in[0,\pi]$, the unit vector
$$
 R^{-1/2}\sum_{k=2}^{R+1} e^{ik\phi} e_k
$$
has residual of norm $O_d(R^{-1/2})$ at adjacency value $2\sqrt q\cos\phi$, since only the two ends of the recurrence contribute. Thus the whole interval is in the Laplacian spectrum. Every open interval meeting the spectrum has a nonzero spectral projection. Some coordinate vector then has positive squared projected norm, and by transitivity the same is true at the root. This proves the support assertion without any need for a density formula.

For every fixed integer $k\ge0$, the normalized trace $n^{-1}\operatorname{tr}L_G^k$ equals $\int z^k\,d\sigma(z)$ for all sufficiently large $n$, because every required walk lies in a fixed tree ball and the diagonal degrees agree. Since the true spectra lie in $[0,2d]$, polynomial approximation shows that their empirical probability measures converge weakly to $\sigma$.

For the noisy Laplacian use $L_W=\sum_e W_e b_e b_e^*$ with oriented incidence vectors $b_e$. In both models the weights are independent over edges under the joint law, with common mean $1+O(1/t)$ and variance $O(1/t)$. Thus
$$
 \mathbb E\|L_W-L_G\|_{\rm HS}^2
 =\sum_e\operatorname{Var}(W_e)\|b_e\|^4+
    (\mathbb EW_e-1)^2\|L_G\|_{\rm HS}^2
 =O_d(n/t)
$$
for each fixed prior parameter. The upper-tail bound (5) of UPPER-MERGE.md yields a deterministic constant $K$ such that $\|L_W\|,\|L_G\|\le K$ with probability tending to one. Alternatively the one-edge positive tilt and union bound suffice. On that event, telescoping and the Hilbert–Schmidt Cauchy–Schwarz inequality give, for every fixed $k\ge1$,
$$
 \frac1n|\operatorname{tr}(L_W^k-L_G^k)|
 \le kK^{k-1}\frac{\|L_W-L_G\|_{\rm HS}}{\sqrt n}
 =o_{\mathbb P}(1).
$$
Polynomial approximation on the fixed interval $[0,K]$ proves weak convergence in probability of the noisy empirical measures to the same law. Since $H$ is continuous and $\sigma$ is supported on its fixed-point interval, the two clipped empirical measures likewise converge to $\sigma$.

To pass to uniform order statistics, fix $\epsilon>0$. Choose a finite mesh of continuity points of the distribution function strictly inside $[E_-,E_+]$, of spacing less than $\epsilon/4$ including the two end gaps. Between any two consecutive interior mesh points the measure has strictly positive mass by full support. With probability tending to one, the cumulative proportion of either clipped list at each interior mesh point is strictly smaller than the cumulative proportion of the other list at the next point. Indeed both proportions converge in probability at these finitely many continuity points and the limiting inequalities are strict. A difference greater than $\epsilon$ between corresponding ordered entries would place two consecutive interior mesh points strictly between them, contradicting one of those inequalities. This proves (3) in probability, and boundedness of the clipped entries gives the expectation assertion. In particular, neither localized eigenvectors nor exceptional global eigenvalues obstruct (3).

## 3. Joining the tails

For every real $z$ there is the identity
$$
 z=H(z)+(\min\{z,E_-\}-E_-)+(\max\{z,E_+\}-E_+).
$$
Apply it to $z=\lambda_j^W$. The middle term $H(\lambda_j^W)$ in the sense of the middle band is approximated by $H(\lambda_j^0)$ by (3). The lower and upper clipped values are approximated by $\mu^-_{n,j}$ and $\mu^+_{n,n-j+1}$, respectively, by (3) of the two separate tail notes. Each error tends to zero in expectation of the maximum over all indices. The triangle inequality gives (2). No exchange of energy and index limits and no negligible-multiplicity assumption at the edges is needed.

## Prior work and scope

[Alt–Ducatez–Knowles, Corollary 2.4 and Theorem 2.7](https://arxiv.org/pdf/1905.03243#page=5) already obtain rank-dependent logarithmic budgets for the ordered adjacency outliers of logarithmic-degree Erdős–Rényi graphs, including a weighted setting. [Lee–Nam, Theorem 1](https://arxiv.org/abs/2306.03479) use tree variational problems for weighted random regular adjacency extremes. [Bogoya–Böttcher–Maximenko, Theorem 1.1](https://arxiv.org/pdf/1509.01836#page=2) give the general passage from weak convergence to uniform quantiles on bounded connected support. The contribution here is the two tree cost profiles for a fixed-degree noisy Laplacian and the rank-uniform multiset merge with arbitrary deterministic outliers on high-girth regular bases. It is not a new general quantile theorem or a result on exact local level spacings.
