# The critical distance strategies in noiseless wedge tug-of-war

In the fixed-length noiseless game of [DeBlassie–Smits, *The tug-of-war without noise and the infinity Laplacian in a wedge* (2013), Theorem 1.1 and §§2–3](https://www.sciencedirect.com/science/article/pii/S0304414913001816), fix their particular strategies: Player I maximizes distance to the boundary, Player II minimizes it, and on the axis Player II chooses the upper side. At the endpoint \(\eta=\pi/3\), which the remark after Theorem 1.1 leaves unresolved, the duration \(\tau\) is almost surely finite but has infinite mean, for every starting point and every step length. For an axial start at coordinate \(x>0\) measured in units of the step length, put
\[
 a_0=\lceil x/2\rceil,\qquad a_1=\lceil(x+1)/2\rceil.
\]
Then the critical clock-truncated mean has an exact leading coefficient:
\[
                  \mathbb E_x(\tau\wedge t)\sim a_0a_1\log t .
\]
This is the prescribed strategy pair, not the distinct minimax critical angle \(\pi(1-1/\sqrt2)\).

## The original branch decomposition with its exact product

Scale the step to one. In the acute wedge with half-angle \(\theta=\eta/2\), their §3 shows that from an axial start the token can visit successive axial points \(x+k\), \(k\ge0\), each with an upward ray normal to the upper side. At a positive ray index the two turns move one step in opposite directions along the ray; at index zero an I win advances the axis coordinate by one and an II win moves out along the ray. The absorbing point on ray \(k\) is at index \(m_k=\lceil(x+k)\sin\theta\rceil\): this is their displayed (3.3), with equality counted as a boundary hit. Thus, given entry into ray \(k\), its segment lasts until a simple symmetric walk started at \(0\) hits either \(-1\) (entry into the next ray) or \(m_k\) (termination). The hit probabilities and expected segment duration are \(m_k/(m_k+1)\) for advancement and \(m_k\) for the duration, respectively, by the elementary gambler's-ruin formulas (also their Lemma 3.2 and equation (3.6)). Let \(P_k\) be the probability of reaching ray \(k\). Then
\[
 P_0=1,\quad P_{k+1}=P_k\frac{m_k}{m_k+1},\quad
 \mathbb E_x \sigma_K=\sum_{k=0}^{K-1}m_kP_k,
\]
where \(\sigma_K\) is the time to termination or entry into ray \(K\), whichever occurs first. The last identity sums unconditional segment durations by the strong Markov property; it does not condition them on which ray eventually terminates the game.

At \(\eta=\pi/3\), \(m_{2j}=a_0+j\) and \(m_{2j+1}=a_1+j\). The two products telescope:
\[
 P_{2j}=\frac{a_0a_1}{(a_0+j)(a_1+j)},\qquad
 P_{2j+1}=\frac{a_0a_1}{(a_0+j+1)(a_1+j)}.
\]
In particular \(P_k\to0\), and every individual ray segment ends almost surely because it is a random walk in a finite interval. The full game therefore terminates almost surely. The successive mean contributions are \(a_0a_1/(a_1+j)\) and \(a_0a_1/(a_0+j+1)\). It follows that
\[
       \mathbb E_x\sigma_K=2a_0a_1\log K+O_x(1),
\]
and then \(\mathbb E_x\tau=\infty\) by monotone convergence.

## Clock truncation

For \(K=\lfloor\sqrt t\rfloor\), use \(\tau\wedge t\le \sigma_K+t\,\mathbf 1_{\{\text{ray }K\text{ reached}\}}\) and \(P_K=O_x(K^{-2})\); this gives the upper bound \(a_0a_1\log t+O_x(1)\).

For the lower bound choose \(K=\lfloor\sqrt t/\log t\rfloor\). From any state before \(\sigma_K\), the conditional mean of its remaining length is at most \(C_x K^2\): the current ray segment, started at any index, has mean at most \((1+\max_{k<K}m_k)^2/4\) by gambler's ruin, and each later segment started on the axis contributes at most \(m_k\) in mean even if it is reached. For any integer-valued stopping time \(\sigma\), \(\sigma^2=\sum_{j<\sigma}(2(\sigma-j)-1)\). Conditioning the summands at time \(j\) for \(\sigma=\sigma_K\) gives \(\mathbb E\sigma_K^2\le 2 C_x K^2\,\mathbb E\sigma_K\). Consequently
\[
 \mathbb E_x(\tau\wedge t)\ \ge\ \mathbb E_x(\sigma_K\wedge t)
 \ \ge\ \mathbb E_x\sigma_K-\mathbb E_x[\sigma_K^2]/t
 \ =\ a_0a_1\log t-O_x(\log\log t).
\]
The bound and its coefficient follow.

For a nonaxial start, the initial segment to the axis or the boundary is a finite-interval symmetric walk by the same §3 geometry: successive I wins alone take it safely to the axis with positive probability. Conditional on reaching the axis it enters at the one deterministic point on that initial branch (using the maximizing final move toward the axis). Thus the almost sure termination and infinite mean follow from the axial result and the finite initial segment.

**Prior and scope.** The move geometry, half-tree decomposition, branch exit probabilities and logarithmic exponent of the advancement product are already in DeBlassie–Smits §3. They explicitly leave equality at \(\pi/3\) open and prove strict inequalities. The exact even/odd telescoping gives the missing endpoint and the time-truncation coefficient. No sharp pointwise tail equivalent, off-axis coefficient, or change to the optimal-strategy theorem is asserted.
