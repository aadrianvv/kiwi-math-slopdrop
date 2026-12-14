# Admissible bumps, but no nonconstant smooth multipliers

Research addendum to the [proper-support construction](PROOF.md). On $\mathbb T=\mathbb R/(2\pi\mathbb Z)$ write
$$
 X_\epsilon=\{S:\|S\|_{X_\epsilon}:=\sup_{n\in\mathbb Z}
     |\widehat S(n)|/\epsilon_{|n|}<\infty\}
$$
for the Banach space of distributions with the indicated coefficient bound. Here $\epsilon_n>0$ decreases to zero, including an arbitrary finite positive initial height at index zero. The examples use the following distinction.

**Admissibility.** If
$$
 \sum_{n\ge1} \log(1/\epsilon_n)/n^2<\infty,
$$
then *every* open arc contains the support of a nonzero nonnegative smooth function belonging to $X_\epsilon$. In particular the [Körner–Meyer full-support obstruction, Theorem 1.2′](https://www.numdam.org/item/10.5802/aif.705.pdf#page=3), cannot hold for these envelopes.

Indeed, for each sufficiently large $k$ put
$$
 m_k=k^2+\left\lceil\log_2(1/\epsilon_{2^{k+1}})\right\rceil.
$$
By monotonicity and summation over $[2^{k+1},2^{k+2})$ we have $\sum 2^{-k}m_k<\infty$. Convolve $m_k$ copies of the uniform probability on $[-2\cdot 2^{-k},2\cdot 2^{-k}]$ for every $k\ge k_0$. This is the law of an absolutely convergent sum, supported in an arbitrarily short arc about zero by taking $k_0$ large. For $2^k\le |n|<2^{k+1}$ each of the $m_k$ corresponding sinc factors in the Fourier transform has modulus at most $1/2$, so the product is at most $2^{-k^2}\epsilon_{|n|}$. Rapid decay gives a smooth density. Translate to the desired arc.

**Multipliers.** If in addition $\sup_{n\ge1}\epsilon_{n-1}/\epsilon_n=\infty$, then the *only* smooth functions $\chi$ for which $\chi X_\epsilon\subseteq X_\epsilon$ are constants. Indeed $X_\epsilon$ is a weighted $\ell^\infty$ space continuously embedded in distributions, so the closed graph theorem makes such multiplication bounded. For each fixed $k\ne0$ and $n>|k|$ test on the norm-one input
$$
 \epsilon_{n-|k|}\exp(i\,\mathrm{sgn}(k)(n-|k|)x).
$$
The output at frequency $\mathrm{sgn}(k)n$ gives an operator norm lower bound
$$
 |\widehat\chi(k)|\frac{\epsilon_{n-|k|}}{\epsilon_n}
 \ge |\widehat\chi(k)|\frac{\epsilon_{n-1}}{\epsilon_n}.
$$
Thus all nonconstant coefficients vanish. In the piecewise linear construction the ratios at $N_j+1$ tend to infinity, since the incoming slope magnitude is $(q_{j-1}-q_j)/(N_j-N_{j-1})$ while $q_j=\lambda_j e^{-\lambda_j}$ and $N_j=\lceil\lambda_j^{9/8}\rceil$ (take the parameters sufficiently large at every step). The positive double-root version likewise has incoming slope magnitude at least $N_j^{-3/2}$ at the exponentially low joins, with $N_j=\lceil C_j\lambda_j\rceil$ and $C_j$ fixed before increasing $\lambda_j$.

By contrast, polynomial decay $\epsilon_n=(1+n)^{-a}$, $a>0$, makes *every* smooth function a multiplier by weighted convolution. Neither the existence of admissible bumps nor the failure of a universal multiplier by itself proves the proper-support example: the latter needs an obstruction to localization of a particular witness, not merely the failure of a uniform operator bound.
