# Gaussian mixtures for weights in different bases

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r038.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

Fix a positive integer $K$. For each $n$, choose $K$ arbitrary bases of $\mathbb F_2^n$ and a translate for each. Let $H_i$ be the Hamming weight of a uniform random point in the $i$-th translated coordinate system. Then **every weak subsequential limit of the vectors**
$$
 ((n-2H_i)/\sqrt n)_{i=1}^K
$$
**is a mixture of centered Gaussian vectors with correlation matrices as covariances**. Singular covariances are allowed. A [converse construction](converse.md) describes exactly which limits are attainable. See [sources and scope](PRIOR.md).

In particular for each $c>0$, uniformly over all choices, a positive fraction depending only on $K,c$ of points have $|H_i-n/2|<c\sqrt n$ simultaneously for all $i$, for all large $n$. Hence for all sufficiently large $n$, if $K$ balls of radius at most $n/2-c\sqrt n$ in arbitrary affine coordinate systems cover the whole space together with a set $S$, then every element belongs to $S+S$, indeed with $\gg_{K,c}2^n$ representations. To see the last statement, apply the simultaneous result to the original balls and all their translates by the target element. More generally the intersection of any fixed number of translates of $S$ has positive density.

## Prior work and scope

[Green's Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26) asks whether some cell in any partition has its pairwise sumset containing a coset of bounded codimension. The Hamming-ball case in the comments motivates this partial result. The literal example of three balls with deficit $\sqrt n$ is not the advance: for that radius each ball has density at most $1/4$ by Chebyshev's inequality.

[Jaber and Kumar, Theorem 1](https://arxiv.org/pdf/2606.07918#page=2) already prove $S+S=\mathbb F_2^n$ for two balls plus $S$ at radius $r<n/2-7$, which also implies noncovering by three such balls. For two balls our radius condition $r\le n/2-c\sqrt n$ is more restrictive. Here we allow **any fixed number** of balls, with **every fixed** $c>0$, and obtain uniform positive proportions, not just existence. The number of balls needed for such a cover without $S$ therefore tends to infinity. We do not give a sharp growth rate for that number (compare [their §1.2](https://arxiv.org/pdf/2606.07918#page=3)), handle constant deficit for general $K$, or resolve arbitrary partitions.

The principal statements are the limit-law description, its [converse](converse.md) and the sharp overlap formula below. These allow arbitrary dependencies between the bases. The limit need not be jointly Gaussian: for example take sign coordinates $Z_1,\ldots,Z_n$ from one basis, and $Z_1,Z_1 Z_2,\ldots,Z_1 Z_n$ from the other. The pair of normalized sums tends to $(G,\xi G)$, where $G$ is standard normal and $\xi$ an independent fair sign.

## A counting lemma

Write $\mathcal V$ for the labeled union of the $K$ dual bases. Each of its $Kn$ labels has a vector $v$ attached. All tuples below are ordered, and repetitions are allowed. Write $R_s(t)$ for the number of $s$-tuples whose vectors sum to $t$. Uniformly in $t$,
$$
 R_s(t)\ll_{K,s} n^{s/2},\qquad \sum_t R_s(t)^2=R_{2s}(0)\ll_{K,s} n^s.
$$
Indeed $R_s(t)$ is a Fourier coefficient of the $s$-th power of the sum of all the characters indexed by the labels. Each basis gives a sum of independent signs, with $L^s$ norm $O_s(\sqrt n)$, so the triangle inequality suffices.

**Lemma.** For fixed $m\ge1,\epsilon>0$ and all sufficiently large $n$, for each $t$ there is a list of $O_{K,m,\epsilon}(1)$ vectors such that all but $\epsilon n^{m/2}$ tuples counted by $R_m(t)$ can be partitioned into pairs of slots, each pair summing to a listed vector.

The cases $m=1,2$ follow from $R_1(t)\le K$ and the one-element list $\{t\}$, respectively. Suppose $m\ge3$. Call a vector popular for length $s$ if $R_s(u)\ge\theta n^{s/2}$, for a small constant $\theta>0$ to be chosen. There are $O_{K,s}(\theta^{-2})$ such vectors.

First consider the family of tuples counted by $R_m(t)$ in which **no** nonempty proper subset of slots has a sum popular for its length. We show that this family has size at most $\epsilon n^{m/2}/2$ for sufficiently small constant $\theta$.

Otherwise let $D_x$ count its tuples with first label $x$. Since $\sum_x D_x^2\le K\sum_u R_{m-1}(u)^2\ll_{K,m}n^{m-1}$, Cauchy–Schwarz gives at least $\eta n$ labels with
$$
 D_x\ge b n^{(m-2)/2},\qquad b=\epsilon/(4K),
$$
where $\eta>0$ depends only on $K,m,\epsilon$. Call these labels heavy.

For each slot $3,\ldots,m$ take an independent Bernoulli sample of labels with inclusion probability $\rho>0$, independently between labels as well. A tuple survives if all its labels in these slots are sampled in their respective slots. For a heavy $x$ the surviving count has expectation $\rho^{m-2} D_x$ and variance at most
$$
 (m-2)D_x\,\theta n^{(m-2)/2}.
$$
Indeed two tuples contribute no covariance unless sharing a label in the same sampled slot. For a fixed tuple and slot the number of such other tuples is at most $\theta n^{(m-2)/2}$, since fixing the first label and this slot fixes the sum on the complementary $m-2$ slots, which is not popular if any such tuple exists. The same bound holds for the number with first label $x$ and any given second label.

Choose $\rho$ small in terms of $K,m,\eta$, then $\theta$ small in terms of these constants and $\rho,b$. By Chebyshev, for each heavy $x$ the probability of at least $\rho^{m-2}D_x/2$ survivors exceeds $3/4$. This many survivors require more than $K$ distinct second labels by the preceding bound, on taking $\theta<\rho^{m-2} b/(2K)$.

Let $W$ be the span of $t$ and all sampled vectors. Each such successful $x$ belongs to a coset of $W$ containing more than $K$ labels, since the second labels lie in the same coset. But after deleting at most $K\dim W$ labels, the projections of the remaining labels from each individual basis are linearly independent in the quotient. Thus each coset has at most $K$ remaining labels, and the total original number in cosets of size greater than $K$ is at most $(K+1)K\dim W$. Taking expectations gives
$$
 (3/4)\eta n\le (K+1)K(1+(m-2)\rho Kn),
$$
impossible for our choice of $\rho$ and large $n$.

The remaining tuples split across some nonempty proper set of slots of length $s$ with sum a popular $u$. Apply induction to these slots with target $u$ and to the complement with target $t+u$. For each split and target, error tolerance $\epsilon'$ in the two applications costs at most $O_{K,m}(\epsilon')n^{m/2}$ tuples by the uniform $R_s$ bounds. There are boundedly many splits and targets, so choose $\epsilon'$ sufficiently small and combine their lists. This proves the lemma.

## Gaussian comparison

Write the original vector as normalized sums of characters in the respective bases, with the fixed signs given by the translations. For any fixed $M,\epsilon$, apply the lemma with $t=0$ through all orders $1\le m\le M$ and let $W$ be the span of the resulting lists. Its dimension is bounded in terms of $K,M,\epsilon$. Delete at most $K\dim W$ labels to ensure each basis projects to an independent family modulo $W$. This changes each original normalized sum by $o(1)$ uniformly, and changes all fixed joint moments by $o(1)$ by the independent-sign norm bounds.

For a uniform point $X$ and independent standard real normals $G_C$, one per coset $C$ of $W$ and independent of $X$, form
$$
 Y_i=\frac1{\sqrt n}\sum_{v\text{ retained in basis }i}
       \sigma_v(-1)^{v(X)}G_{v+W},
$$
where $\sigma_v$ is the original fixed sign of that label. Conditionally on $X$, this is centered Gaussian with diagonal variances $1-o(1)$ since within each basis the cosets are distinct.

Compare moments of any length $m\le M$ with those of the retained original sums. Averaging the characters over $X$ keeps precisely tuples summing to zero, with the same signs in both expansions. In the Gaussian model a tuple has the extra factor equal to the number of pairings within cosets, by Wick's formula. All but $\epsilon n^{m/2}$ zero-sum tuples have at least one such pairing, by the lemma. For even $m$, more than one pairing requires a coset containing at least four slots, and all occupied cosets have even multiplicity. There are only $O_{K,m}(n^{m/2-1})$ such tuples since each coset has at most $K$ retained labels. For odd $m$ there are no pairings. Therefore absolute moment errors are at most $\epsilon+o(1)$.

Along any weakly convergent subsequence take a further diagonal subsequence with $M\to\infty$, $\epsilon\to0$ and $n$ sufficiently large at each step. The laws of the conditional covariance matrices have a convergent subsequence by compactness, with limit supported on correlation matrices. Gaussian moments are continuous polynomials in the entries. The original sums have uniformly bounded moments of each fixed order, so the weak limit and the resulting Gaussian mixture agree in all joint moments. The latter is moment determinate since all marginals are standard normal. This proves the assertion.

Every centered Gaussian with a correlation matrix as covariance assigns positive probability bounded below in terms of $K,c$ to the cube $(-2c,2c)^K$. Indeed multiply a standard Gaussian vector of Euclidean norm less than $2c$ by a matrix square root, whose rows have norm one. The asserted uniform positive fraction now follows by tightness and subsequence extraction.

## Sharp central bands

For fixed $c_1,\ldots,c_K>0$, the least possible fraction of points in the intersection of the bands $|H_i-n/2|<c_i\sqrt n$ is
$$
 \prod_{i=1}^K \Pr(|G|<2c_i)+o(1),\qquad G\sim N(0,1).
$$
In fact every Gaussian component above has at least this product as its box probability, by [Šidák's Gaussian rectangle inequality (1967)](https://doi.org/10.1080/01621459.1967.10482935). Singular matrices follow by approximation, since the boundary has probability zero by the standard normal marginals. The weak limit argument therefore gives the lower bound. Conversely even for any prescribed bases, averaging over independent uniform translations makes the expected fraction exactly the product of the binomial band probabilities. The ordinary central limit theorem proves sharpness.

For clarity, a direct proof of the inequality uses the standard Prékopa theorem on log-concave marginals. Condition on the last coordinate $G_K=t$. The other coordinates are an independent centered Gaussian vector $U$ shifted by $t v$ for a fixed $v$, by Gaussian regression. For an origin-symmetric box $B$ the function $g(t)=\Pr(U+t v\in B)$ is even and log-concave, by integrating the Gaussian density on the support of $U$ against the indicator of the convex set $\{(u,t):u+tv\in B\}$. It is thus decreasing for $t\ge0$, in the weak sense. Consequently $g(G_K)$ and the indicator of the final band have nonnegative covariance, since both decrease with $|G_K|$. Induction gives the product bound.
