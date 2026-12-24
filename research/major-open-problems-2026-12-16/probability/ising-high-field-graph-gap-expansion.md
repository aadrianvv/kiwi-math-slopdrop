# High-field Ising gap expansion on arbitrary finite graphs

Research companion, 18 December 2026. This extends the [complete-graph counterexample](kargin-mean-field-ising-field-nonmonotonicity.md) to the uniform-field monotonicity claim of [Kargin, 2011, Theorem 1](https://www2.math.binghamton.edu/lib/exe/fetch.php/people/kargin/publications/kargin11_relaxation_monotone.pdf#page=2). Kargin's printed claim is about complete graphs; the arbitrary-graph expansion below is a further result. None of these positive-field statements refutes the zero-field [Levin–Peres–Wilmer question](https://pages.uoregon.edu/dlevin/MARKOV/markovmixing.pdf#page=375).

Consider a finite graph with nonnegative edge weights \(J_{ij}\) and common external field \(H\). Update each vertex by conditional Gibbs resampling at independent rate one. Denote the continuous-time gap by \(\gamma(H)\) and put \(h=e^{-2H}\). Set \(s_i=\sum_j J_{ij}\), with \(J_{ii}=0\), and define the symmetric nonnegative matrix
\[
 S_{ij}=e^{-(s_i+s_j)}(e^{4J_{ij}}-1).
\]
Then
\[
                      \gamma(H)=1-h\,\rho(S)+O(h^2)
               \qquad (H\to+\infty),
 \tag{1}
\]
where the constant in \(O(h^2)\) is for the fixed finite graph and couplings, and \(\rho(S)\) is the largest eigenvalue of \(S\).

In particular, let a finite connected simple graph with at least one edge have
\[
                         D=\min_{ij\in E}(d_i+d_j)>4.
\]
Give every edge a common strength \(J>0\). For any two fixed couplings \(J_2>J_1>\frac14\log(D/(D-4))\), the gap at \(J_2\) is strictly greater than at \(J_1\) for all sufficiently large fixed \(H\). This includes every finite graph of minimum degree at least three, and also every star with at least four leaves. As on the complete graph, the discrete heat-bath gap is \(\gamma/|V|\). For disconnected graphs (1) remains true and the stated strict reversal holds if at least one edge is present and the degree-sum condition holds for every nonisolated component; no corresponding classification is claimed when \(D\le4\).

## Proof of the expansion

Let \(\eta_i=(1-\sigma_i)/2\) be the hole variable. Write \(Q_h=-\mathcal L_h\) for the negative generator and use the fixed function basis \(\eta_A=\prod_{i\in A}\eta_i\) indexed by all subsets of vertices. Its entries are analytic near \(h=0\): the conditional probability of a hole at \(i\), given the other bits, is
\[
   \frac{h\,q_i(\eta)}{1+h\,q_i(\eta)},\qquad
   q_i(\eta)=e^{-2s_i}\prod_{j\ne i}
                         \big[1+(e^{4J_{ij}}-1)\eta_j\big].
\]
At \(h=0\) every clock resets its bit to zero, so \(Q_0\eta_A=|A|\eta_A\). In particular the eigenvalue \(1\) is semisimple, with eigenspace the space of degree-one monomials. We have
\[
 Q_h\eta_i=\eta_i-hq_i(\eta)+O(h^2)
\]
as functions on the finite cube. The compression of the first-order perturbation to that eigenspace is therefore \(-C^{\mathsf T}\), where
\[
 C_{ij}=e^{-2s_i}(e^{4J_{ij}}-1).
\]
The transpose is the usual convention for the matrix whose \(i\)-th column is the image of the \(i\)-th basis vector. Writing \(T=\operatorname{diag}(e^{-s_i})\), we have \(T^{-1}CT=S\).

First suppose the positive-coupling support is connected and contains an edge. In blocks of degree one and all other degrees, \(Q_h\) has upper left block \(I-hC^{\mathsf T}+O(h^2)\), off-diagonal blocks \(O(h)\), and lower right block \(R_0+O(h)\) with \(1\notin\operatorname{spec}(R_0)\). Eigenvalues \(\lambda\) near \(1\) thus satisfy a Schur-complement equation
\[
       \det\big((1-\lambda) I-hC^{\mathsf T}+O(h^2)\big)=0.
\]
The remainder comes from an analytic matrix function of \(h,\lambda\) locally bounded after division by \(h^2\). This equation first gives \(|\lambda-1|=O(h)\), since otherwise the scalar diagonal term dominates the bounded perturbation in operator norm. Setting \(\lambda=1-h\theta\) and dividing the matrix by \(h\) gives an analytic determinant with limiting matrix \(\theta I-C^{\mathsf T}\). The Perron root \(\rho(S)\) is algebraically simple for the connected nonnegative symmetric matrix, so the implicit-function theorem yields one nearby real root \(\theta(h)=\rho(S)+O(h)\). Every other root in the near-one cluster has its \(\theta\) near a strictly smaller eigenvalue of \(S\), by compactness and spectral separation. This root therefore gives the smallest eigenvalue in that cluster. By continuity of the finite characteristic polynomial, the original simple zero eigenvalue is the only one near zero and all remaining clusters are initially at integers at least two. For \(h>0\) all eigenvalues are real nonnegative by reversibility. This proves (1).

If some weights are zero, decompose into components of the positive support; the chain is a product with additive generators, so the gap is the minimum of the component gaps. Isolated sites have gap \(1\) exactly, and \(\rho(S)\) is the maximum of the component Perron roots. The finitely many expansions give (1) in that case as well.

## Reversal of the monotonicity comparison

With common \(J\), along an edge
\[
 S_{ij}=(e^{4J}-1)e^{-(d_i+d_j)J}.
\]
For \(d_i+d_j>4\) its derivative is negative precisely when
\(e^{4J}>(d_i+d_j)/(d_i+d_j-4)\). This ratio decreases with the degree sum, so in the stated range every entry on an edge strictly decreases. The Perron root on a connected nonisolated component strictly decreases: test the old matrix on the positive unit Perron vector of the new. Now compare (1) at the two fixed \(J\)'s and take \(h\) sufficiently small. The finite maximum of the strictly decreasing component Perron roots is also strictly decreasing whenever every nonisolated component meets the same degree-sum condition. This comparison is between exactly the given single-site heat-bath chains and does not posit monotonicity of mixing times.

Targeted prior checks on high-field Ising gap expansions found general rapid-mixing bounds but not this explicit first correction or resulting coupling reversal. The primary close comparison remains Kargin's complete-graph claim above; absence from those searches is not proof of priority.