# Aldous Conjecture 13: exact fixed-root degree domination in every regular graph

Research proof, 19 December 2026. Finite, connected, simple graphs throughout. No randomization of the root.

**Theorem.** For a uniform spanning tree \(T\) of any \(r\)-regular graph \(G\), any specified vertex \(v\), and \(r\ge2\), the variable \(D=\deg_T(v)-1\) dominates \(\operatorname{Bin}(r-1,1/(r+1))\) in likelihood-ratio order. Specifically the ratio of their masses is nondecreasing on \(\{0,\ldots,r-1\}\). The clique \(K_{r+1}\) attains equality. Every other \(G\) has strictly smaller \(\mathbb P(D\le k)\) for every \(0\le k\le r-2\). For \(r=1\) the only graph is \(K_2\) and \(D=0\).

Thus for every sequence of deterministic roots \(v_j\) in simple regular graphs of degrees \(r_j\to\infty\),
\[
 \limsup_j\mathbb P(\deg_{T_j}(v_j)-1\le k)
 \le \mathbb P(\operatorname{Poisson}(1)\le k)\qquad(k\in\mathbb Z).
\]
This strengthens the liminf inequality stated in [Aldous, SIAM J. Discrete Math. 3 (1990), 450–465, Corollary 12 and Conjecture 13, manuscript PDF p. 15](https://www.cs.cmu.edu/~15859n/RelatedWork/AldousRandomTrees.pdf#page=15), with his \(\operatorname{Poisson}(1/2)\) replaced by \(\operatorname{Poisson}(1)\). A finite estimate and equality statement are stronger than the literal conjecture.

## 1. Local tree law from a trace Laplacian

Delete \(v\), put \(A=N_G(v)\) and \(B=V(G)\setminus(A\cup\{v\})\), and let \(L\) be the combinatorial Laplacian of \(G-v\), with blocks on \(A,B\). Each component of \(G-v\) meets \(A\), so \(L_{BB}\) is positive definite if \(B\ne\varnothing\): its quadratic form is the graph energy of the extension zero on \(A\), which vanishes only for the zero vector. Define
\[
 S=L_{AA}-L_{AB}L_{BB}^{-1}L_{BA}
\]
with the correction absent if \(B=\varnothing\). This is the trace Laplacian: \(x^\top Sx\) is the minimum over extensions of the sum of squared edge differences of \(G-v\). In particular \(S\succeq0\), \(S{\bf1}=0\), and
\[
 \operatorname{tr}S\le\operatorname{tr}L_{AA}
 =\sum_{w\in A}(\deg_G(w)-1).
 \tag{1}
\]
If \(B\ne\varnothing\), connectivity implies \(L_{AB}\ne0\), so the subtracted positive semidefinite matrix is nonzero and (1) is strict.

Give every edge incident to \(v\) weight \(z\), leaving all others at weight 1. The weighted matrix-tree theorem, grounding at \(v\) and taking the above Schur complement, says that the tree enumerator is \(\det(L_{BB})\det(zI+S)\) (empty determinant 1). The identity is polynomial and holds for all \(z\). If the eigenvalues of \(S\) are \(0,\nu_1,\ldots,\nu_{r-1}\), including any additional zeros,
\[
 \mathbb E z^{\deg_T(v)}
 =\frac{\det(zI+S)}{\det(I+S)}
 =z\prod_{i=1}^{r-1}\frac{z+\nu_i}{1+\nu_i}.
 \tag{2}
\]
Hence \(D\) is a sum of independent Bernoulli variables with probabilities \(p_i=(1+\nu_i)^{-1}\). The exact generating function is a reformulation of the established determinantal edge law; the trace estimate is what compares all fixed roots at once.

## 2. Compare the entire law and characterize equality

Write \(n=r-1\). If \(\bar\nu=n^{-1}\sum_i\nu_i>0\), the mass of \(D\) at \(k\) is proportional to \(e_{n-k}(\nu)\), where \(e_j\) is the elementary symmetric polynomial and \(e_0=1\). Put \(b_j=e_j/\binom nj\). Newton's inequalities imply \(b_j/b_{j-1}\le b_1=\bar\nu\) as long as \(b_j>0\); the remaining \(b_j\)'s are all zero. Relative to the mass of \(\operatorname{Bin}(n,1/(1+c))\), where \(c\ge\bar\nu\), the ratio is proportional to \(c^k b_{n-k}\), which is nondecreasing. If \(\bar\nu=0\), \(D=n\) almost surely and the same assertion holds for \(c>0\), while \(c=0\) gives equality of the deterministic laws.

Because binomial masses with \(c>0\) are strictly positive, a nondecreasing likelihood ratio has at most one crossing of 1 from below. Summing masses before or after that crossing proves the stated CDF domination. In the regular case (1) gives \(\bar\nu\le r\). If \(B=\varnothing\), \(G\) is the clique because all its vertices have degree \(r\) on \(r+1\) vertices. Its \(S\) has nonzero eigenvalues \(r\), so (2) is exactly the claimed binomial law. Otherwise \(\bar\nu<r\). Comparison to the binomial with parameter \(1/(1+\bar\nu)>1/(1+r)\) (including the deterministic endpoint) proves strictness at every stated threshold, since the nondegenerate binomial CDF is strictly decreasing in its success parameter there. The asymptotic follows by the elementary binomial-to-Poisson limit.

More generally, in a nonregular graph with \(r=\deg_G(v)\ge2\), (1) gives the same finite likelihood-ratio lower bound with \(c=(r-1)^{-1}\sum_{w\in A}(\deg_G(w)-1)\), or success parameter \((r-1)/(\sum_{w\in A}\deg_G(w)-1)\), with the deterministic endpoint interpreted as above.

## 3. Prior scope

The harmonic-mean likelihood-ratio comparison for independent Bernoulli variables with a binomial is classical: [Boland–Singh–Cukic, Stochastic orders in partition and random testing of software (2002)](https://www.cambridge.org/core/search?eventCode=SE-AU&filters%5BauthorTerms%5D=Bojan+Cukic), recorded explicitly in [Xu–Balakrishnan, J. Appl. Probab. 48 (2011), 877–884, p. 879](https://doi.org/10.1239/jap/1316796922) and the [Boland–Singh (2006) survey](https://doi.org/10.1007/0-8176-4487-3_2). The Newton proof above is included for the parameters 1 and strict graph extremality. [Burton–Pemantle, Ann. Probab. 21 (1993), 1329–1371, manuscript §5](https://arxiv.org/pdf/math/0404048#page=23) give the transfer-impedance machinery, disprove Aldous's different Conjecture 11 and prove a Poisson limit under stronger return assumptions. [Nachmias–Peres, Probab. Theory Relat. Fields 182 (2022), 1133–1161](https://arxiv.org/abs/2011.08833) prove a full local-tree limit for a **uniformly random** root, not deterministic-root stochastic domination. Likewise the dense-graph results of [Hladký–Nachmias–Tran](https://arxiv.org/abs/1711.09788) concern random roots/degree counts. A targeted search for the exact Conjecture 13 and fixed-root stochastic comparison did not locate the finite conclusion above. No claim that every deterministic root has a Poisson limit; wider laws are the subject of the companion.
