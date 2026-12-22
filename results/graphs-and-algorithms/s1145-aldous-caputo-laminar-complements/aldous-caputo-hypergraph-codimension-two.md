# Caputo's hypergraph spectral-gap conjecture in codimension two

Research draft, 18 December 2026.

**Theorem.** Let \(n\ge7\), and give \([n]\) arbitrary nonnegative subset weights \(w_B\), supported on subsets with \(|B|\ge n-2\). The continuous-time interchange process that uniformly shuffles \(B\) at rate \(w_B\) has the same spectral gap as its single-particle projection. The assertion is equivalently a comparison of the smallest eigenvalues in every nontrivial \(S_n\)-representation with the one in the standard representation; it holds with a zero lower endpoint too if the chain is disconnected.

This is the weighted **codimension-two** range of Caputo's conjecture, not the conjecture for general hypergraphs. [Alon–Kozma–Puder, 2025, Conj. 1.2 and §7](https://arxiv.org/pdf/2311.02505#page=31) prove the codimension-one case, plus certain tree-like and common-core hypergraphs; §7 also reports that the conjecture holds on all \(n\le6\), without supplying their finite argument. [Alon–Puder, 2026, §§1.2–1.4](https://arxiv.org/abs/2603.00353) and [Caputo–Quattropani–Sau, 2026, §1.4.6 and Remark 7.8](https://arxiv.org/pdf/2609.10450#page=19) distinguish other unitary/KMP spectral-gap reductions from the still-open permutation conjecture. Targeted exact searches including the Kiwi and Cinna Davis archives found no previous arbitrary-weight codimension-two theorem. No priority is claimed for the exterior-power observation alone.

## 1. Representation reduction

Write \(P_B=|S_B|^{-1}\sum_{\sigma\in S_B}\rho(\sigma)\) on an orthogonal representation. This is the orthogonal projection onto the \(S_B\)-invariants; its generator contribution is \(w_B(I-P_B)\). With \(C=\sum_B w_B\), the desired comparison is
\[
 \left\|\sum_B w_B P_B\right\|_{\rho_\lambda}
 \le \left\|\sum_B w_B P_B\right\|_V
 \tag{1}
\]
for every nontrivial irrep, where \(V=\mathbf 1^\perp\subset\mathbb R^n\) is the standard representation. This proves the usual spectral-gap identity for connected support, since the regular representation contains \(V\).

The branching rule says \(P_B=0\) if \(\lambda_1<|B|\). Thus only \((n-2,1,1)\) and \((n-2,2)\) require treatment beyond \(V\). In either of these irreps, hyperedges of size \(n-1\) or \(n\) add zero on the left of (1) and a positive semidefinite term on the right. It therefore suffices to treat size exactly \(n-2\).

In fact all exterior powers obey (1) for arbitrary hypergraphs. On restriction to \(S_B\), \(V=W_B\oplus U_B\), where \(W_B\) is the invariant subspace and \(U_B\) is the standard representation of \(S_B\). The positive-degree exterior powers of \(U_B\) are nontrivial irreducible hooks, so invariants in \(\wedge^j V\) are exactly \(\wedge^j W_B\). If \(P\) is an orthogonal projection on \(V\), then
\[
 I-\wedge^j P \ \succeq\ j^{-1} d\Gamma(I-P)
\]
on \(\wedge^j V\), where \(d\Gamma\) applies the single-particle operator to and sums over the factors. Diagonalizing \(P\), this is \(1_{\{k\ge1\}}\ge k/j\) for the number of complementary factors. After summing over \(B\), the right side is at least the smallest eigenvalue of the generator on \(V\), since \(d\Gamma\) adds \(j\) eigenvalues. This settles \((n-2,1,1)=\wedge^2 V\).

## 2. The two-row edge-array model

Denote \(N=n-2\), \(\rho_0=(N-1)/(N+1)\), and write \(w_e\) for the weight of \(B=[n]\setminus e\), where \(e\) is an unordered pair. Write \(v_i=e_i-\mathbf 1/n\), where \(e_i\) is the \(i\)-th coordinate vector. On \(V\), the invariant subspace of \(S_{[n]\setminus\{i,j\}}\) is \(U_{ij}=\operatorname{span}(v_i,v_j)\). Normalize the weights so that \(Q=\sum_e w_e P_{U_e}\) has norm 1 (zero weights are trivial). Thus \(Q\preceq I\), whence, by testing \(v_i/\|v_i\|\),
\[
 \sum_{e\ni i}w_e\le1.
 \tag{2}
\]
If \(e,f\) are disjoint, the normalized vectors in the directions \(v_i+v_j\) for the two pairs have inner product \(-2/N\). The two weighted rank-one projections on these unit vectors sum to an operator bounded by \(Q\preceq I\). Its \(2\)-column Gram matrix gives
\[
 (1-w_e)(1-w_f)\ \ge\ 4w_e w_f/N^2 .
 \tag{3}
\]

Consider the unordered edge-array subspace
\[
 K=\{x:\ \sum_{j\ne i}x_{ij}=0\ \text{for each }i,\quad x_{ij}=x_{ji}\}
\]
with norm \(\|x\|^2=\sum_{i<j}x_{ij}^2\). The permutation module on two-subsets is a direct sum of the trivial, standard and \((n-2,2)\) modules (Young's rule or Pieri); the row-sum map surjects onto the vertex permutation module, so \(K\) realizes \((n-2,2)\). The \(S_{[n]\setminus e}\)-invariant subspace in \(K\) is one-dimensional. Taking \(e=\{1,2\}\), its vector with \(x_{12}=1\) has coordinates \(-1/N\) on each of the \(2N\) pairs meeting \(e\) once and \(2/[N(N-1)]\) on pairs disjoint from \(e\); these values follow from the row sums. Its norm squared is \(1/\rho_0\). Averaging preserves the \(e\)-coordinate, therefore
\[
 \langle P_{[n]\setminus e} x,x\rangle=x_e^2/\rho_0 .
\]
It remains to show
\[
 \sum_e (w_e-\rho_0)x_e^2\le0 \quad (x\in K).
 \tag{4}
\]

## 3. Heavy-pair scarcity and the row-column charge

Call \(e\) heavy when \(w_e>\rho_0\). Since \(N\ge5\), (2) makes all heavy pairs vertex disjoint. For a heavy \(e\), put \(\delta_e=1-w_e\), so \(0\le\delta_e<\delta_*:=2/(N+1)\). For an endpoint \(i\) of \(e\), the \(N\) other incident weights have sum at most \(\delta_e\) by (2). For nonnegative \(a_1,\ldots,a_N\) with sum at most \(\delta<\rho_0\), convexity (or successively concentrating two summands at an endpoint) gives
\[
 \sum_{j=1}^N(\rho_0-a_j)^{-1}
 \le (N-1)/\rho_0+(\rho_0-\delta)^{-1}.
\]
Using the row-sum zero condition and Cauchy–Schwarz with this bound, the total nonheavy charge in that row is at least \(B(\delta_e)x_e^2\), where
\[
 B(\delta)=\frac{\rho_0(\rho_0-\delta)}{N\rho_0-(N-1)\delta}
 \ \ge\ \frac{\rho_0}{N}-\frac{\delta}{N(N-2)}.
 \tag{5}
\]
For the inequality, the exact loss from \(\rho_0/N\) equals \(\rho_0\delta/[N(N\rho_0-(N-1)\delta)]\), and the denominator's parenthesis is at least \(\rho_0(N-2)\) for \(\delta\le\delta_*\). In particular \(B(\delta)\ge(N-3)/[(N-2)(N+1)]\).

If there are at least two heavy pairs, pick \(f\ne e\) heavy. By disjointness and (3),
\[
 \frac{\delta_e}{1-\delta_e}\ \ge\ \frac4{N^2}\frac{w_f}{1-w_f}
 \ \ge\ \frac{2(N-1)}{N^2}.
\]
The degenerate case \(w_f=1\) cannot coexist with \(w_e>0\), by (3). It follows that
\[
 w_e-\rho_0=\delta_*-\delta_e
 \le\frac{2(2N-1)}{(N+1)(N^2+2N-2)}
 \le\frac{N-3}{(N-2)(N+1)}\le B(\delta_e).
\]
The middle inequality reduces to \(N^3-5N^2+2N+2\ge0\), true for \(N\ge5\). Sum (5) over the two endpoints of each heavy pair. A nonheavy pair is charged in at most two rows, proving (4).

If the only heavy pair is \(e=\{1,2\}\), let \(\delta=1-w_e\), and let \(b\) be the largest weight among the disjoint pairs. By (3),
\[
 b\le \frac{\delta}{\delta+4(1-\delta)/N^2}\le \delta N^2/4 .
\]
Also \(b\le\rho_0\). The two endpoint rows, disjoint as collections of pairs after removing \(e\), together contribute at least \(2B(\delta)x_e^2\). The sum of \(x_f\) over disjoint pairs \(f\) equals \(x_e\), by the two endpoint row constraints and \(\sum_f x_f=0\). Their weighted nonheavy charge is therefore at least \(2(\rho_0-b)x_e^2/[N(N-1)]\) by Cauchy–Schwarz. Combining and using (5), the total off-pair nonheavy charge is at least
\[
 \left[\frac2{N+1}
 -\delta\left(\frac{2}{N(N-2)}+\frac{N}{2(N-1)}\right)\right]x_e^2
 \ \ge\ (\delta_*-\delta)x_e^2.
\]
The last parenthesized sum is at most 1 already at \(N=4\) and decreases thereafter. This proves (4) also for one heavy pair; zero heavy pairs are immediate. The proof of (1) and of the theorem is complete.