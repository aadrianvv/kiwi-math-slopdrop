# Supermodular time-gap regularity for alternating renewal processes

Research proof, 18 December 2026. Not externally refereed. Same Miyoshi–Rolski package, but separate from the two discrete-time converse counterexamples.

Miyoshi and Rolski, [*Ross type conjectures on monotonicity of queues*, §3, Example 3, manuscript p. 8](https://math.uni.wroc.pl/~rolski/Publications/darylF2f.pdf#page=8), *Australian & New Zealand Journal of Statistics* **46** (2004), 121–131, prove that a threshold of a stationary birth–death process is supermodular regular and ask which on/off-duration laws have this property. Supermodular regularity means that increasing any consecutive time gap in any stationary sample vector decreases it in the supermodular order; this is not just autocovariance decay. We prove a broad sufficient condition and show it is not necessary: **every pair of strictly positive duration laws with completely monotone survival and finite mean works; some iid alternating renewal processes work even though neither survival is completely monotone.** This is not a classification of all alternating renewal or semi-Markov laws.

## 1. The sufficient condition and exact finite birth–death scope

Take first a finite hyperexponential duration with survival \(\sum_{j=1}^m w_j e^{-r_jt}\), distinct \(r_j>0\), \(w_j>0\), \(\sum w_j=1\). Put \(\kappa=\sum w_jr_j\) and let \(\nu=\sum_j w_jr_j\delta_{r_j}/\kappa\). Orthogonalize \(1,x,\ldots,x^{m-1}\) in \(L^2(\nu)\), with positive leading coefficients and then signs alternating by degree. The matrix \(J\) of multiplication by \(x\) is symmetric tridiagonal with strictly negative adjacent entries (omitted if \(m=1\)); orthogonality to lower degrees and the leading coefficient give these facts. The coordinate vector \(e_0\) has spectral measure \(\nu\), and \(J\) is positive definite since all \(r_j>0\). This is the standard finite Jacobi reconstruction, e.g. [de Boor–Golub (1978)](https://www.sciencedirect.com/science/article/pii/0024379578900861).

Let \(h=J^{-1}e_0\). It is strictly positive: for \(M>\|J\|\), the matrix \(I-J/M\) is entrywise nonnegative, its adjacent entries are positive, and it has spectral radius less than 1, so the Neumann series of its powers connects each coordinate to 0. With \(D=\operatorname{diag} h\), the matrix \(T=-D^{-1}JD\) has nonnegative off-diagonals, and its row sums are \(-e_0/h_0\). Since \(h_0=\int x^{-1}\nu(dx)=1/\kappa\), this is the transient generator of a finite nearest-neighbor chain killed at rate \(\kappa\) only at its boundary state 0. Starting at 0, the killing density is
\[
 \kappa(e^{Tt})_{00}=\kappa(e^{-Jt})_{00}=\sum_j w_jr_j e^{-r_jt},
\]
which is precisely the prescribed duration. Conversely, the killed generator of any finite irreducible birth–death segment cut off from its neighbor is symmetrizable by detailed balance. Its negative symmetric form is positive definite, by the edge Dirichlet form and the positive kill at the endpoint. Its \((0,0)\) heat kernel is a nonnegative finite spectral mixture; multiplication by the kill rate and integration show that the duration survival is hyperexponential. The mixture property of neighboring first-passage times is classical ([Keilson 1979, §3.5B, as discussed by Abate–Whitt](https://www.columbia.edu/~ww2040/TransientMM1questa.pdf#page=20)); the argument here also constructs a finite killed segment for each prescribed mixture. Thus pairs of such finite mixtures are exactly the duration pairs furnished by finite irreducible birth–death threshold processes.

For two prescribed finite mixtures, arrange the off segment in reverse order and the on segment forward; replace the independent boundary kill rates by jumps to the opposite boundary. This makes one finite irreducible birth–death path. Each switch enters one specified boundary state, so all subsequent durations are mutually independent with the two prescribed laws. The full chain in stationarity is reversible and stochastically monotone. For stochastic monotonicity of a continuous-time nearest-neighbor chain, trajectories started ordered can run independently until meeting, then use the same chain (no simultaneous jumps before meeting). Its indicator above the cut is therefore supermodular regular by Miyoshi–Rolski Corollary 1 and Example 3.

Now let the desired survival of each duration be \(\mathbb E e^{-Rt}\) for a law of \(0<R<\infty\) with \(0<\mathbb E R^{-1}<\infty\) (equivalently, a completely monotone probability survival of positive finite mean with no mass at zero). Approximate \(R\) by \(R_m=\min(m,\lceil mR\rceil/m)\). It takes finitely many values, \(R_m\to R\) pointwise, and \(R_m^{-1}\le R^{-1}+1\). With a common independent unit exponential \(E\), \(E/R_m\to E/R\) almost surely and in \(L^1\). To pass stationarity rather than just ordinary renewal, choose the type of the interval containing 0 with its stationary probability proportional to its mean duration, choose its length from that type's size-biased duration law, and place 0 uniformly inside it. This is the stationary alternating renewal construction (equivalently Palm inversion by integrating uniformly over one entire independent off–on cycle). On either side append independent ordinary durations of alternating types. The type probabilities converge. The size-biased laws converge weakly since for any bounded continuous \(g\) the numerators \(\mathbb E[(E/R_m)g(E/R_m)]\) converge by \(L^1\) convergence and uniform integrability, and the positive means converge. Common quantiles couple the central types and lengths to converge almost surely, with a common uniform location fraction. Couple all other durations by independent copies of the rate-rounding construction. Each limiting finite observation window meets finitely many intervals almost surely (both mean durations positive and finite), and any fixed observation time is a switch with probability zero, by stationarity and finite switch intensity. Thus any fixed finite sample vector converges almost surely under the coupling. Its finitely many state probabilities and all supermodular orders pass to the limit.

## 2. Completely monotone survival is not necessary

Here is an explicitly checkable distinct mechanism using a doubly stochastically monotone chain (both forward and reversed), rather than a birth–death chain. First consider the generator on states \(0,\ldots,6\)
\[
 Q=\begin{pmatrix}
 -130&69&24&16&10&10&1\\
 69&-132&16&24&10&10&3\\
 20&20&-142&58&24&16&4\\
 20&20&58&-142&16&24&4\\
 14&6&20&20&-133&67&6\\
 6&14&20&20&67&-133&6\\
 1&3&4&4&6&6&-24
 \end{pmatrix}.
\]
The row and column sums vanish, so its stationary law is uniform and its reversed generator is \(Q^{\mathsf T}\). For clarity the following two arrays give the differences of rate sums to \(\{\ell,\ldots,6\}\) from starting states \(i+1\) minus \(i\), with rows \(\ell=1,\ldots,6\), columns \(i=0,\ldots,5\), and a dash at the crossing \(i=\ell-1\):
\[
 \begin{pmatrix}
 -&49&0&6&8&5\\2&-&0&20&0&16\\10&55&-&58&0&32\\
 2&21&0&-&0&48\\2&7&8&45&-&109\\2&1&0&2&0&-
 \end{pmatrix},\qquad
 \begin{pmatrix}
 -&45&8&6&0&9\\2&-&0&20&0&16\\2&59&-&54&8&28\\
 2&21&0&-&0&48\\10&7&0&49&-&109\\2&1&0&2&0&-
 \end{pmatrix}.
\]
Nonnegativity at all noncrossing entries suffices: the discrete kernels \(I+Q/L\) and \(I+Q^{\mathsf T}/L\) with sufficiently large \(L\) have monotonically ordered adjacent rows at these thresholds, and at dashed crossings the identity contributes the strictly positive difference 1. Thus their powers and Poisson uniformizations are stochastically monotone.

Let \(T\) be the leading \(6\)-by-\(6\) block and \(v=(1,3,4,4,6,6)^{\mathsf T}\). The two sides of the cut at state 6 have independent alternating durations: the visit to 6 is exponential with rate 24, and the departure from 6 chooses the next initial state in \(\{0,\ldots,5\}\) independently with distribution \(v/24\). The latter segment's survival is \(S(t)=v^{\mathsf T}e^{Tt}\mathbf1/24\). With \(m_j=v^{\mathsf T}(-T)^j\mathbf 1\), exact matrix multiplication yields
\[
 (m_0,\ldots,m_6)=(24,114,2264,207002,26613796,4102955666,717971216400).
\]
If \(S\) were a mixture of exponentials, \(m_j\) would be 24 times the \(j\)-th rate moment (differentiate at positive time and let time decrease to zero; the finite matrix's continuity of derivatives justifies finiteness). For \(P(x)=x^3-288x^2+17916x-66570=\sum_{i=0}^3 p_i x^i\), one would have \(\sum_{i,j=0}^3 p_i p_j m_{i+j}\ge0\) by integrating \(P^2\). The exact value is instead \(-46005528\).

One can make **both** duration distributions equal to this non-completely-monotone law. Take two copies of the six-state transient segment \(T\). Order the first as \(0,\ldots,5\) and the second in reverse, and replace the killing from state \(i\) in either segment by a cross jump to state \(j\) in the other at rate \(v_i v_j/24\), with indices within each segment in the original \(T\)-labels. Row and column sums now vanish (cross rates are symmetric and sum to \(v_i\), exactly filling the deficits of \(T\)); the full chain is irreducible and uniform-stationary. The forward and reversed chains are stochastically monotone, as checked by the same criterion above:

* For two starting states in one segment and both on the same side of a rate-sum threshold within that segment, all cross rates are included or all excluded, exactly as with the old singleton. Thus the same inequalities hold, reversing both the state order and upper/lower sets in the reflected segment. For a threshold in the opposite segment, the upper or lower crossing-subset sum is a fixed multiple of \(v_i\); these rates are nondecreasing in the order on the first segment, nonincreasing in the reflected order, precisely the required directions.
* For two starting states in different segments and a noncrossing threshold, test the upper set strictly above both, or equivalently the lower set strictly below both (full rate sums are zero). Each rate in that test from the nearer starting state is an internal off-diagonal rate at least 6; from the other it is a cross rate at most \(36/24\). This gives the correct ordering, also in reverse.

At each cross jump, the entrance state law of the next segment is \(v/24\), regardless of the departing state or previous history; equivalently, mark the already-timed jump independently with that destination law. Thus the successive durations are independent and each has survival \(S\), including all complete intervals under the stationary version. This project's supermodular regularity follows again from Miyoshi–Rolski Corollary 1 and the monotone threshold projection, but its on and off laws are both non-completely-monotone.

**Prior scope.** The source directly credits the implication from a doubly stochastically monotone chain and gives the birth–death threshold example; finite Jacobi reconstruction and the spectral representation are classical. The results here are the duration-level sufficient class, exact finite birth–death representability criterion, and rigorous non-completely-monotone examples beyond that representation. Targeted searches located classical hitting-time and orthogonal-polynomial results and the distinct [Vanichpun–Makowski SIS property of on–off sources](https://citeseerx.ist.psu.edu/document?doi=ebc0ff366fcf58a0193d574e7df4351a63baaf0f&repid=rep1&type=pdf#page=1), not these exact gap-order conclusions; no claim of exhaustive priority.
