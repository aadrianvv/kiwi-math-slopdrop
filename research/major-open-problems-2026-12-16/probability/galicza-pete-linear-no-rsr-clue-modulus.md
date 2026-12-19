# Random sparse reconstruction has a linear small-clue modulus

Proposed proof, not externally refereed.

[Galicza–Pete, Question 8.2](https://arxiv.org/pdf/2406.09232#page=69) ([journal version](https://doi.org/10.1007/s00440-025-01395-4)) asks if the \(\sqrt{\delta}\) bound in their no-random-sparse-reconstruction Corollary 3.11 is sharp. **No:** under the same small-clue, or subsequence-stable absence of random sparse reconstruction, there is a constant \(C\), depending on the sequence of laws but not on the observable or reveal design, such that
\[
           \mathbb E_U\,\operatorname{clue}_{\mu_n}(f\mid U)
                                   \le C\delta(U),\qquad
           \delta(U)=\max_{v\in V_n}\mathbb P(v\in U).                       \tag{1}
\]
The exponent \(1\) is sharp already for fair independent spins. The proof uses the authors' averaging of independent sparse predictors (Lemma 3.1 and §3.3) and their projection/block-dynamics formulation (Lemma 5.1), but optimizes the finite-design amplification over the spectrum, losing no square. There is also a finite operator comparison, independent of the asymptotic assumption. A targeted search did not locate the same conclusion.

## 1. Finite union of independent designs

For a fixed finite coordinate set \(V\) and a law \(\mu\), work on \(H=L^2_0(\mu)\), the centered square-integrable observables. For \(A\subseteq V\), let \(P_A\) be the orthogonal projection given by conditional expectation on the coordinates in \(A\). Let \(U\) be a random subset independent of the data and set \(Q=\mathbb E_U P_U\); it is a positive self-adjoint contraction. Its quadratic form at \(f\), relative to \(\|f\|^2\), is expected clue. For \(k\ge1\) independent copies \(U_1,\ldots,U_k\), let \(W=\cup_i U_i\), \(Q_k=\mathbb E P_W\). Then
\[
                   Q_k\succeq k Q[I+(k-1)Q]^{-1}.                           \tag{2}
\]
This is a quadratic-form inequality and does not require the projections for different sets to commute.

Indeed for any \(h,f\in H\), let \(G=\sum_iP_{U_i}h\) as a random \(H\)-valued vector. For each realized tuple \(G\) lies in the range of \(P_W\); thus \(\langle f,G\rangle=\langle P_W f,G\rangle\), regardless of whether the tuple is retained in the final description of \(W\). Orthogonal projection and independence of the designs give
\[
 \mathbb E\langle P_W f,G\rangle=k\langle f,Qh\rangle,\qquad
 \mathbb E\|G\|^2=k\langle h,Qh\rangle+k(k-1)\|Qh\|^2.
\]
Cauchy–Schwarz bounds the square of the first quantity by \(\langle f,Q_kf\rangle\) times the second. Take \(h=[I+(k-1)Q]^{-1}f\). The second quantity becomes \(k\langle h,Qf\rangle\), equal to the first, which is nonnegative by the spectral calculus. Divide if it is positive; if zero the right-hand side of (2) at \(f\) is zero. This proves (2). In particular, if \(\lambda=\|Q\|\), monotonicity of the scalar function \(x\mapsto kx/(1+(k-1)x)\) and the spectral theorem give
\[
                \|Q_k\|\ge\frac{k\lambda}{1+(k-1)\lambda},\qquad
                \delta(W)=\max_{v\in V}\{1-(1-\mathbb P(v\in U))^k\}
                         \le k\delta(U).                                  \tag{3}
\]
No maximal eigenvector is needed.

## 2. Optimal modulus and quantifiers

Here absence of random sparse reconstruction means that for every sequence of indices going to infinity and independent designs with revealments tending to zero, the supremum of expected clue tends to zero. This is the subsequence-stable “small clue” meaning used when passing to \(n_K\) in Galicza–Pete's proof of Corollary 3.11, and is equivalent to small clue for every vanishing-revealment sequence on the entire sequence (extend a subsequence by empty designs). If instead one only rules out reconstruction with a positive lower bound at *every* sufficiently large index, without ruling it out on subsequences, neither their stated uniform square-root modulus nor a uniform linear modulus follows: alternate iid laws with all-equal fair spins.

Suppose (1) fails under the small-clue hypothesis. Choose indices and designs with \(\lambda/\delta\to\infty\), where \(\lambda=\|Q\|\) and \(\delta>0\). Since \(\lambda\le\mathbb P(U\ne\varnothing)\le |V|\delta\), one can extract a sequence of indices going to infinity; \(\delta\to0\) since \(\lambda\le1\). Choose \(k=\lceil(\lambda\delta)^{-1/2}\rceil\), so \(k\delta\to0\) but \(k\lambda\to\infty\). Equation (3) then gives vanishing revealment and maximal clue tending to one, a contradiction. This also produces a Boolean witness if one formulates RSR as in Definition 1.4: the mean projection \(Q_k\) is the Markov operator of the resampling dynamics that holds \(W\) fixed, as in their Lemma 5.1. Its norm on the centered space tending to one means its gap tends to zero; Cheeger's inequality supplies indicator functions with clue tending to one (their Corollary 5.5 makes the same Boolean reduction). This does not claim nondegeneracy of those indicators. The conclusion is precisely the uniform bound over all real observables of Corollary 3.11, not a result under the distinct hypothesis of failure of *non-degenerate* RSR only.

Conversely, (1) immediately gives small clue. For independent fair spins the product Fourier basis yields \(\mathbb E\operatorname{clue}(f\mid U)\le\delta(U)\), as already proved in their Theorem 1.2. Equality holds for a single coordinate spin when that coordinate has revealment \(\delta(U)\); also, for a transitive example, the normalized sum of iid spins has expected clue exactly \(\delta(U)\) when all revealments agree. Thus no uniformly smaller order than linear is possible. The constant need not be universal over sequences: for independent fair signs replicated identically on fixed disjoint blocks of size \(K\), the signs of blocks that are touched are all the available information. Their revealments are at most \(K\delta(U)\), so the product bound proves no RSR, but a single uniform coordinate from a fixed block has revealment \(1/K\) and clue \(1\) about that block's sign.
