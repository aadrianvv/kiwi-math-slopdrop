# The classical covering product can be superexponentially small

> **Review status:** Proposed proof; literature and mathematical assessment in [R195](../../../review/reports/r195.md). Not formally verified.

González Merino and Henze, [arXiv:1605.00443, Conjecture 4.7](https://arxiv.org/pdf/1605.00443#page=14) (González Merino and Schymura in the [journal version](https://doi.org/10.1007/s00454-017-9911-x)), proposed
$$
 \mathcal C(K,\Lambda):=
 \frac{\operatorname{vol}_n(K)}{\det\Lambda}
 \prod_{i=1}^n\mu_i(K,\Lambda)\ \ge\ \frac{n+1}{2^n}
$$
for the **classical** covering minima. Here volume is ordinary Euclidean volume, and $\mu_i$ is the supremum of covering radii over all $i$-dimensional lattice quotients, projecting the body and the lattice together. This is the standard Kannan–Lovász formulation. It is important not to substitute the larger common-frame quantities $\kappa_i$ of [Xue, Theorem 1.1](https://arxiv.org/pdf/2610.39034#page=2), for which the displayed lower bound holds in the centrally symmetric case.

**Theorem.** For an absolute $C$, in all sufficiently large dimensions there is a unimodular lattice $\Lambda$ with
$$
 \mathcal C(B_2^n,\Lambda)
 \le \left(\frac{C(\log(2n))^{3/2}}{n^{1/4}}\right)^n.
$$
Indeed this holds with probability tending to one for a Haar-random unimodular lattice. In particular no fixed positive constant to the power $n$ is a universal lower bound, even for ellipsoids with the fixed lattice $\mathbb Z^n$.

The argument combines two established results. For a lattice $L$ denote by
$$
 \alpha_j(L)=\min_{\substack{M\subseteq L\\\operatorname{rank}M=j}}
                     (\det M)^{1/j}
$$
the minimum root covolume in rank $j$, with all determinants measured in the corresponding spans.

* [Shapira–Weiss, *A volume estimate for the set of stable lattices*, Proposition 3](https://www.numdam.org/item/10.1016/j.crma.2014.08.019.pdf#page=2), using Thunder's estimates, prove that with probability tending to one a Haar-random unimodular $L$ satisfies **simultaneously**
$$
  \alpha_j(L)\ge (n/C_1)^{(n-j)/(2n)}\qquad(1\le j<n)
$$
for an absolute $C_1$. This extends to $j=n$ since $\det L=1$.
* [Regev–Stephens-Davidowitz, *A Reverse Minkowski Theorem*, Theorem 1.5 and the formula for $\mu_{\rm det}$ immediately preceding it](https://arxiv.org/pdf/1611.05979#page=4) give, for any full-rank Euclidean lattice $D$ of dimension $i$,
$$
 \mu(B_2^i,D)\le 10(\log i+10)^{3/2}
 \max_{1\le j\le i}\frac{\sqrt j}{\alpha_j(D^*)}.
$$

Take $L$ as in the first result and set $\Lambda=L^*$. Dualization preserves the invariant probability measure, by the automorphism $g\mapsto g^{-T}$ of $\mathrm{SL}_n(\mathbb R)$ preserving $\mathrm{SL}_n(\mathbb Z)$. For any $i$-space $E$ such that the orthogonal projection $D=\pi_E\Lambda$ is a lattice, its dual in $E$ is
$$
 D^*=E\cap L.
$$
Indeed for $y\in E$ the pairings with $\pi_E x$ and $x$ agree. In particular **every** rank-$j$ subgroup of $D^*$ is a subgroup of $L$ with unchanged Euclidean covolume. Since $\pi_E B_2^n$ is the unit ball in $E$, the two results imply, uniformly over the quotient,
$$
 \begin{aligned}
 \mu_i(B_2^n,\Lambda)
 &\le 10(\log i+10)^{3/2}
       \max_{1\le j\le i}\sqrt j\,(C_1/n)^{(n-j)/(2n)}\\
 &\le C_2(\log(2n))^{3/2}\, n^{i/(2n)} .
 \end{aligned}
$$
Here $\sqrt j\le\sqrt n$ and $j\le i$. Arbitrary quotient maps with the same kernel differ only by an invertible linear identification of the target and do not change the covering radius.

Multiplying, the powers of $n$ sum to $(n+1)/4$. The elementary volume estimate $\operatorname{vol}_n(B_2^n)\le(2\pi e/n)^{n/2}$ gives
$$
 \mathcal C(B_2^n,\Lambda)
 \le \left(C_3(\log(2n))^{3/2}\right)^n n^{-(n-1)/4}.
$$
Absorb $n^{1/4}$ into a constant to the power $n$. Finally a simultaneous invertible change of body and lattice preserves the normalized product, so this also supplies counterexamples in the fixed-lattice formulation. The estimate is an upper bound on the infimum, not a matching asymptotic formula.
