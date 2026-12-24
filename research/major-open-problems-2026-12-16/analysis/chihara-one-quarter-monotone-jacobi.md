# Chihara quarter-class spectra with asymptotically linear, increasing Jacobi coefficients

Companion to the separate one-site construction; no change to its uniform finite-zero gap example.

**Theorem.** For every closed \(S\subseteq\mathbb R\), there exists a determinate Jacobi matrix with off-diagonal \(a_n=n\), diagonal
\[
 c_n=2n-1+O(\log(n+1)),\qquad c_{n+1}-c_n\longrightarrow 2,
\]
and essential spectrum \(S\). It can be chosen with all fixed lower finite-section eigenvalues tending to \(-\infty\) and all fixed upper ones to \(+\infty\), including for \(S=\varnothing\). Alternatively, for nonempty \(S\) bounded below, it can be chosen with \(J\ge\rho I\) and \(\sigma=\rho=\min S\), where \(\sigma\) is Chihara's limit of limits of lower zeros. The diagonal and off-diagonal are eventually strictly increasing. In particular, even in the semibounded finite-\(\sigma\) regime and with these increasing coefficients, \(S\) need not include any ray: one can take \(S=\{0\}\).

### Relation to the old questions

The extra \(c_n\) monotonicity is not the stronger *row-sum convergence* assumed by Świderski. See [Constructive Approximation 44 (2016), §5.2, Theorem 5.5](https://link.springer.com/article/10.1007/s00365-015-9308-0) and [arXiv:1501.03420v1, Theorem 6](https://arxiv.org/pdf/1501.03420#page=13). That theorem additionally takes \(a_{n-1}-c_n+a_n\) to a finite limit, as well as growth, Carleman-type and downward-variation conditions on \(a_n\). Here the first three conditions on the off-diagonal are automatic, but the row-sum convergence does not hold. The semibounded example \(S=\{0\}\) refutes the half-line conclusion without the additional condition, i.e. the implication explicitly recorded as Conjecture A / Conjecture 2 in Świderski's arXiv v1. [Chihara's 1991 primary paper, p. 133](https://projecteuclid.org/journals/rocky-mountain-journal-of-mathematics/volume-21/issue-1/The-one-quarter-class-of-orthogonal-polynomials/10.1216/rmjm/1181072999.pdf#page=13) and his [2015 OPSFA question](https://www.emis.de/journals/SIGMA/2016/071/sigma16-071.pdf#page=2) themselves allow asking for additional conditions, so do not describe that qualified question as a false statement. The journal version of Świderski labels it Problem 5.4 and explicitly asks for necessary additional assumptions. We make no non-density claim for the smooth examples.

### Smoothening the localized well

Use the weighted half-line Laplacian as in the companion, now with positive background \(W_i=10+\log(i+1)\). In a full Neumann well \(I_N=[N-\lfloor N^{3/4}\rfloor,N+\lfloor N^{3/4}\rfloor]\), write \(W=W_N\), \(L=\lfloor\sqrt{N/W}\rfloor\), \(w=\lfloor L/1000\rfloor\). Let
\[
 \omega_{N+k}=w^{-1}(1-|k|/w)_+\qquad(w\ge 1);
\]
its sum is exactly 1. The defect subtracts potential \(A\omega\), with \(0\le A\le A_{\max}=100\sqrt{NW}\). Intervals will be sufficiently large and separated as in the companion.

Write \(G(u)=\sum_{i,i+1\in I_N}i|u_{i+1}-u_i|^2\). On the codimension-one space \(u_N=0\), weighted Cauchy–Schwarz along the path from \(N\) to \(i\) gives
\[
 |u_i|^2\le (2|i-N|/N)G(u)
\]
on the packet since all relevant conductances are at least \(N/2\). Hence
\[
 A\sum_i\omega_i|u_i|^2\le 2AwG(u)/N\le G(u)/5 .
\]
By min-max the second well eigenvalue is at least \(\min_{I_N}W_i\), uniformly in \(A\). This replaces rank-one interlacing without making the defect a rank-one matrix.

At \(A=0\) the ground energy is at least \(\min W_i\). At \(A_{\max}\), the unit-height tent supported at distance \(L\) from \(N\) has
\[
 G(u)+\sum_i(W_i-E)|u_i|^2 \le 30\sqrt{NW}
 \quad (|E|\le W/4)
\]
for large \(N\): there are \(2L\) increments of absolute size \(1/L\), each weight at most \(2N\), and the potential term is bounded by \((2W+W/4)(2L+1)\). On the packet \(|u_i|\ge1-1/1000\); the subtracted mass term is \(>90\sqrt{NW}\). Thus the least eigenvalue lies below \(E\) at \(A_{\max}\), and continuity gives a choice of \(A\) for every such prescribed \(E\). Its eigenvector is positive by irreducibility and absolute-value minimization.

Outside the packet the eigen-equation has just background \(W_i-E\ge W/2\) for large \(N\). Take \(\eta=c\sqrt{W/N}\) with \(c\) small. The exponential supersolution calculation in the companion applies with \(N\eta^2=c^2 W\) in place of \(c^2\sqrt N\). On either side start the reflected exponential barrier at \(N\pm w\), dominating the unit eigenvector there (absolute coordinate at most 1), and reflect at the relevant Neumann exterior endpoint. The endpoint values are at most \(2e^{-\eta(\lfloor N^{3/4}\rfloor-w)}\). Consequently extension by zero to the global Jacobi operator has residual \(O(N e^{-c_1 N^{1/4}\sqrt{W}})\); choose the centers so these bounds are summable. The whole defect is \(O(A_{\max}/w)=O(W)\) and its adjacent differences, including at the edge of a packet, are \(O(A_{\max}/w^2)=O(W^{3/2}/\sqrt N)=o(1)\). Off packets the background increments tend to zero. This proves \(\Delta c_n\to 2\) and the claimed coefficient bound.

Use the same diagonal/complement decomposition as in the companion: extend the well ground vectors, subtract the trace-class off-diagonal correction, and bound the complementary quadratic form below by the second-well bounds and by \(W_i\) in the gaps. This is a compact-resolvent complement. The essential spectrum is exactly the set of finite accumulation values of the prescribed \(E_j\), since the diagonal errors vanish. For the first choice of extremal zeros use the same \(E_j\) with a negative runaway subsequence, choosing \(N_j\) huge so \(|E_j|\le W_{N_j}/4\). Min-max on separated well vectors and on isolated coordinate vectors gives the extremal limits as before.

For the semibounded version translate the target by \(-\rho\), prove it for a closed set in \([0,\infty)\) containing 0, then add \(\rho\) to the global diagonal. Pick all \(E_j\ge0\), with 0 repeated infinitely often and the prescribed accumulation set as before, omitting the negative runaway subsequence. Cutting the nonnegative crossing bond squares now gives \(J\ge0\) directly, because every Neumann well is nonnegative and the gaps are positive. Principal sections are likewise nonnegative. Arbitrarily many separated ground vectors at prescribed energy 0 with residuals tending to zero give convergence of each fixed lower zero to 0 by min-max; the upper zeros still go to \(+\infty\). This proves the finite-\(\sigma\) assertion independently of the spectral identification.
