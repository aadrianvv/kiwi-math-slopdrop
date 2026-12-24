# Converse and identification for sampled heat kernels

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r260.md)

Proposed proof. The review is internal, not peer review or formal verification.

Use the notation of [*Sampled heat kernels: a Polish Feller realization and the trace defect*](PROOF.md). Under its assumptions the limiting trace is the observable heat trace plus a locally summable multiset of nonnegative rates. Here we prove that these are the only restrictions, even for finite approximants with uniform stationary measure. We also record the relevant sense of uniqueness.

## 1. Statement

Let $(E,\pi,P_t)$ be a realization as in the main theorem, with a complete real orthonormal basis $(\phi_j)$ of $L^2(\pi)$, $\phi_1=1$, and ordered rates $0=\lambda_1\le\lambda_2\le\cdots$. Thus
$$
 p_t(x,y)=\sum_j e^{-\lambda_j t}\phi_j(x)\phi_j(y),\qquad
 G(t)=\sum_j e^{-\lambda_j t}<\infty\quad(t>0).
$$
A finite basis is allowed. Take any finite or countable additional multiset $(\rho_\ell)$ in $[0,\infty)$ with
$$
 D(t)=\sum_\ell e^{-\rho_\ell t}<\infty\quad(t>0).
$$

**Converse.** There is a sequence of irreducible finite continuous-time reversible chains with uniform stationary probabilities and sizes tending to infinity such that the sampled arrays converge in distribution to those of $p_t$ locally uniformly on positive times, including samples on the diagonal, and their traces converge locally uniformly to $G(t)+D(t)$. If $G(1)+D(1)=2$, one may arrange $G_n(1)=2$ exactly for every approximant.

**Identification.** The sampled array determines the separated realization up to measure-preserving Borel isomorphism on conull subsets, preserving every positive-time kernel there. The joint data of the array law and limiting trace also determine the extra multiset. No uniqueness of a chosen ambient topology or null exceptional states is asserted.

Compare [Aldous, Conjectures 1 and 2](https://www.stat.berkeley.edu/~aldous/Talks/MCcompact.pdf) and [Towsner (2015 preprint version), Theorems 3.4, 3.5 and 7.5](https://arxiv.org/pdf/1404.3815#page=10). Approximation and uniqueness questions are already present there. We give a direct argument using actual continuous-time generators, controlling extra spectral trace and avoiding any assumption that a stochastic matrix admits a Markov logarithm.

## 2. Finite approximation without extra trace

Use the energy norm $\|f\|_{\mathcal V}^2=\sum_j(1+\lambda_j)|\langle f,\phi_j\rangle|^2$ of the main proof. Bounded functions in $\mathcal V$ are dense in this norm. Indeed clipping at levels $\pm H$ contracts the norm and gives convergence in $L^2$. The clipped sequence converges weakly in $\mathcal V$ to $f$, since it is bounded there and this is the only possible weak limit. Lower semicontinuity and the norm contraction imply convergence of norms and hence strong convergence in $\mathcal V$.

Choose stages $r\to\infty$, and let $k_r$ tend to the basis size, eventually equal to that size if finite. At each stage approximate the first $k_r$ modes in $\mathcal V$ by bounded $f_1,\ldots,f_{k_r}$ so accurately that for every $j\le k_r$ their first $j$ vectors are independent and
$$
 \max_{0\ne f\in\operatorname{span}(f_1,\ldots,f_j)}
 \frac{\sum_\ell\lambda_\ell|\langle f,\phi_\ell\rangle|^2}{\|f\|_2^2}
 \le\lambda_j+1/r.
 \tag{1}
$$
This follows by continuity of the two finite Gram matrices near those of the orthonormal basis block.

For a small $\varepsilon>0$, partition according to bins of width $\varepsilon^2$ for the values of these finitely many bounded functions, discarding null cells. Write $Q$ for orthogonal projection by cell averaging. For this fixed stage the number $N$ of cells grows at most polynomially in $1/\varepsilon$, while $\|Q f_j-f_j\|_2\le\varepsilon^2$. Identify cell functions with $L^2$ of the finite cell probabilities. Use the genuine continuous-time generator
$$
 L_\varepsilon=\frac{Q P_\varepsilon Q-I}{\varepsilon}
 \quad\text{on the cell functions}.
$$
The compression is stochastic and reversible, so the off-diagonal entries of the generator are nonnegative and its rows sum to zero. Add an independent stationary refresh of rate $\varepsilon$ for irreducibility; this shifts every mean-zero rate up by $\varepsilon$.

Put $a_\varepsilon(x)=(1-e^{-\varepsilon x})/\varepsilon$. Before the refresh the energy on the cell functions is the restriction of the form
$$
 q_\varepsilon(f)=\sum_\ell a_\varepsilon(\lambda_\ell)
                           |\langle f,\phi_\ell\rangle|^2 .
$$
For each fixed $j\le k_r$, $q_\varepsilon(f_j-Qf_j)^{1/2}\le\varepsilon^{3/2}$, since $a_\varepsilon\le1/\varepsilon$. The same estimate with the appropriate coefficient sum holds on finite combinations. By the triangle inequality for the form seminorm, $a_\varepsilon(x)\le x$ and (1), the projected vectors remain independent and, for sufficiently small $\varepsilon$ at this stage, their first $j$ Rayleigh maxima including the refresh are at most $\lambda_j+2/r$. The finite-dimensional min–max principle thus gives the ordered rates $\ell_{r,j}$ satisfying
$$
 \ell_{r,j}\ge a_{\varepsilon_r}(\lambda_j)\quad(1\le j\le N_r),
 \qquad
 \ell_{r,j}\le\lambda_j+2/r\quad(1\le j\le k_r).
 \tag{2}
$$
For the lower bound any $j$-dimensional subspace has a unit vector orthogonal to the first $j-1$ original modes. Choose $\varepsilon_r<1/r$ small enough for all the preceding estimates and $\varepsilon_r\log N_r\le1/r$. The latter choice uses polynomial growth for the **fixed** stage only; no uniform bound on the original eigenfunctions is required.

In particular $\ell_{r,j}\to\lambda_j$ for every fixed index. For $c=1-e^{-1}$ and $a>0$, the trace tail obeys
$$
 \sum_{j>k}^{N_r} e^{-a\ell_{r,j}}
 \le\sum_{j>k}e^{-ca\lambda_j}+N_r e^{-ca/\varepsilon_r}
$$
because $a_\varepsilon(x)\ge c\min(x,1/\varepsilon)$. The second term tends to zero and the first can be made arbitrarily small. This proves locally uniform trace convergence.

We verify that the sampled limit is the intended process, not merely isospectral to it. Pull the cell eigenfunctions back to $E$. On every subsequence one can take a further subsequence on which each fixed ordered eigenfunction converges in $L^2$ to a member of its corresponding eigenspace, with the limits orthonormal and spanning every rate block. To see this, induct over the distinct rates. For an eigenfunction $u_r$ associated with a rate converging to $\lambda$, its projection onto the lower-rate spaces tends to zero by orthogonality to the already converging lower blocks. Also $q_{\varepsilon_r}(u_r)\le\ell_{r,j}\to\lambda$ in the sense of a limsup. On the higher-rate spaces $a_{\varepsilon_r}(\lambda_{\rm next})$ is eventually separated above $a_{\varepsilon_r}(\lambda)$ by a positive constant, so their squared projection norm tends to zero by the form bound. Omit this step if there are no higher rates. Compactness in the finite-dimensional rate block yields the asserted subsequence, and dimension gives spanning. Use diagonal extraction for countably many blocks.

Sample the finite chains via the cells of iid $\pi$-points. Finite sums through complete rate blocks now converge on this subsequence in mean, uniformly over compact time intervals, including at a repeated sample, since $L^2$ convergence gives convergence of products in $L^1$. Within each block the full limiting sum is independent of basis choice. Expected absolute suprema of the remaining tails are bounded by the trace tails, as in the main proof. This gives the desired sampled convergence on every such further subsequence, hence on the full sequence.

## 3. Prescribing extra rates

At stage $r$ take the first $r$ additional rates, or all if fewer. Replace any zero by $1/r$; there can be only finitely many zeros. To a finite bulk chain with stationary law $\mu$ add one new state for each such positive rate $\rho$, giving it stationary probability $\delta_\rho$ (distinct indices for repetitions), and rescale the bulk masses by $1-\delta$, where $\delta=\sum\delta_\rho$. From the new state jump to bulk state $x$ at rate $\rho\mu(x)$. From each bulk state jump to that new state at rate $\rho\delta_\rho/(1-\delta)$. Leave all old rates within the bulk unchanged. This is irreducible and reversible by detailed balance.

For a fixed stage let the new masses tend to zero. Conjugate the negative generator by the square root of the stationary diagonal matrix to make it real symmetric. The old block converges to the old symmetric negative generator, the new block is diagonal with entries $\rho$, and the cross entries are $-\rho\sqrt{\delta_\rho\mu(x)/(1-\delta)}$. Thus the trace on every compact time interval tends to the old trace plus the desired finite sum of exponentials. The density for each old pair converges uniformly there to the old density, by the matrix exponential and division by the square roots of the two old stationary probabilities. Every fixed sample lies in the bulk with probability tending to one, and has the old sampling law conditionally. Choose the added masses at stage $r$ so that these trace and bulk-density errors on $[1/r,r]$ and the chance of any new point among $r$ samples are all at most $1/r$. This proves the claimed trace and sampling limits with defect $D$.

## 4. Uniform probabilities and exact normalization

A finite irreducible reversible chain with law $\mu$ can be approximated by one with rational positive stationary probabilities: keep the symmetric conductances $\mu(x)q(x,y)$ for $x\ne y$, divide by the new masses for the outgoing rates, and adjust the diagonals by zero row sums. All finite kernels, densities and traces then vary continuously on compact positive-time intervals. The sampling laws of finitely many points vary continuously in total variation. Again choose errors of at most $1/r$ on the stage-$r$ compact interval and sample.

Write the new masses as $m_x/M$, allowing a common scaling so $M\to\infty$. Replace $x$ by $m_x$ clones and jump from any clone of $x$ to each clone of $y\ne x$ at rate $q(x,y)/m_y$. Add a uniform within-block refresh of rate $b$ in each block. This has uniform stationary measure and is irreducible. On block-constant vectors the chain is the old chain, and vectors of sum zero on a block $x$ and supported there have rate $b+\sum_{y\ne x}q(x,y)$. The new trace excess at time $t$ is at most $M e^{-bt}$. The density differs from the old density on the projected pair by at most $M e^{-bt}$, by the orthogonal spectral decomposition. Taking $b$ large enough for each $M,r$ gives the same limits with uniform laws and diverging state counts.

Suppose now $G(1)+D(1)=2$. Denote the stage-$r$ trace by $H_r$. Then $H_r(1)\to2$. Choose $\eta_r=|H_r(1)-2|+1/r$ and omit finitely many stages so $0<\eta_r<1$. Add an independent uniform refresh at rate $a_r\ge0$ given by
$$
 e^{-a_r}=\frac{1-\eta_r}{H_r(1)-1}.
$$
This changes the trace at one to $2-\eta_r$, and $a_r\to0$. On densities it sends $p_t$ to $1+e^{-a_rt}(p_t-1)$, so neither limit changes. Finally take the independent product with the uniform two-state refresh chain at rate $b_r$ defined by $e^{-b_r}=\eta_r/(2-\eta_r)$. The trace is multiplied by $1+e^{-b_rt}$, and the density by a factor $1\pm e^{-b_rt}$. The time-one trace is exactly 2, and $b_r\to\infty$, preserving both limits. This also handles the case of a constant limiting trace equal to 2.

## 5. Identification

Suppose two realizations on full-support Polish probability spaces give the same array law. Couple their two infinite iid samples by first drawing the common array and then drawing the samples conditionally on it, using regular conditional distributions on standard Borel spaces. The kernels agree at every sampled pair, simultaneously at all positive rational times. Almost surely each sample's empirical probabilities converge weakly to the corresponding marginal law. The empirical measures of the paired sample are tight since the marginals are, so fix a realization with these properties and a subsequential weak limit $\Gamma$ of the paired empirical measures. It is a coupling of the two stationary laws.

For each positive rational time integrate the bounded continuous function
$$
 \min\big(1,|p^1_t(x,x')-p^2_t(y,y')|\big)
$$
against the square of the paired empirical law, then pass to $\Gamma\otimes\Gamma$. The result is zero. By continuity, the kernels agree for every two pairs in the closed support $S$ of $\Gamma$, and then for all positive real times. If $(x,y)$ and $(x',y)$ belong to $S$, the squared row-distance formula (11) in the main proof gives equality of the rows from $x,x'$ for every positive time, hence $x=x'$ by continuity at zero. The same holds for the other projection. Both coordinate projections of $S$ are therefore injective, with Borel images and Borel inverses by the injective Borel mapping theorem. They have full marginal measure. This proves the stated isomorphism.

Finally $\int p_t(x,x)\,d\pi(x)$ is recovered from the array. Subtracting it from the limiting trace recovers $D(t)$. A nonempty multiset with this sum has a smallest rate, equal to $\lim_{t\to\infty} -t^{-1}\log D(t)$; its multiplicity is the limit after multiplying by the corresponding exponential. Both limits follow by summable domination at any fixed positive time. Remove the recovered term and continue, which works because only finitely many rates lie below any fixed bound. This proves identification.
