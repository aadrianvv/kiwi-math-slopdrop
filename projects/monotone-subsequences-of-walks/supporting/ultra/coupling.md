# A shared almost sure limit for growth and sampling at every bias

Fix $0<p<1$ and use the notation of the [all-bias distributional proof](../../p5g-separable-permutations.md). On a single growing signed binary Yule tree, let $\pi_n$ be the recursive permutation at size $n$ and $\mu$ its limiting recursive separable permuton. Let $\sigma_n$ be given by the first $n$ conditionally iid points sampled from $\mu$, using fresh randomness. For a permutation $\pi$ let $L(\pi)$ denote its longest increasing subsequence length.

**Proposed theorem.** Almost surely,
$$
 n^{-\beta}L(\pi_n)\longrightarrow D,\qquad
 n^{-\beta}L(\sigma_n)\longrightarrow D
$$
with the **same** positive random variable $D$, measurable with respect to $\mu$, of law $D_p$ in the distributional proof. The argument needs no condition on $2\beta-1$. The original infinite-walk coupling at $p=1/2$ has no almost sure limit with this normalization, as explained in the [fair-sign supplement](fair.md).

## 1. Comparison at all thresholds

Let $V$ denote the limiting law of $U_s1=e^{-\beta s}T_s1$. Thus $U_s V$ has law $V$ for every $s\ge0$. For every $\epsilon>0$ and all sufficiently large $s$,
$$
 (1+\epsilon)^{-1}V\preceq U_s1\preceq (1+\epsilon)V.                 \tag{1}
$$
This strengthens weak convergence. To see it, apply the neighborhood argument of [§3](../../p5g-separable-permutations.md#3-strict-improvement-of-the-scale) with $X=Y=V$ and $c=1+\epsilon$. Since $V\preceq cV$ strictly in law and $V$ has full positive support, there is a fixed duration $h$ after which $T_h X'\preceq cT_h Y'$ for nearby $X',Y'$ having the same uniform exponential moment bound. In detail the moment lifetime and finite-time moment continuities used there hold on any such family. The lower tail estimate uses only weak lower semicontinuity on an open set and the positive probability of an all-sum tree. Use the family consisting of $V$ and the whole orbit, which has a uniform exponential tail. Substitute $U_{s-h}1$ for $X'$ or $Y'$ and $V$ for the other. Scale both sides by $e^{-\beta h}$ to obtain (1).

## 2. A martingale of conditional scores

Write $\mathcal F_t$ for the tree and signs through time $t$ and $N_t$ for the leaf count. Conditional on it, for each law $Z$ let $H_t(Z)$ be the score of this realized tree with iid leaf weights of law $Z$, independent of the tree. Define
$$
 B_t=e^{-\beta t}\mathbf E[H_t(V)\mid\mathcal F_t].
$$
This is a nonnegative martingale by branching, homogeneity and $U_sV\overset{d}=V$. It is bounded in every finite moment by conditional Jensen and the same identity. Denote its almost sure limit by $B$. Here the paths of $B_t$ are right-continuous, being an exponential factor times a quantity constant between jumps.

For any family of nonnegative inputs $Z$ with a uniform exponential tail we have the uniform bound
$$
 e^{-2\beta t}\mathbf E\operatorname{Var}(H_t(Z)\mid\mathcal F_t)
 \ll (1+t)e^{-\beta t}.                                             \tag{2}
$$
In fact the score is a maximum of sums over a family of leaf subsets fixed by the tree. Conditional on the tree choose one maximizing subset $I$ deterministically from the weights. On replacing weight $Z_i$ by an independent copy the positive part of the score decrease is bounded by $Z_i\mathbf1_{\{i\in I\}}$. The Efron–Stein inequality and symmetry of resampling bound the conditional variance by the conditional expectation of
$$
 \sum_{i\in I}Z_i^2\le (\max_i Z_i) H_t(Z).
$$
Cut the maximum at $K(1+t)$. Below that cutoff use $\mathbf E H_t(Z)=O(e^{\beta t})$ from the threshold integral of [§1](../../p5g-separable-permutations.md#1-weighted-evolution), uniformly in the family. For the tail one can instead bound the sum of squares directly by
$$
 K(1+t) H_t(Z)+\sum_{i=1}^{N_t} Z_i^2\mathbf1_{\{Z_i>K(1+t)\}},
$$
whose second term has bounded expectation for sufficiently large $K$, since $\mathbf E N_t=e^t$. This proves (2). In particular $B$ has law $V$, by applying (2) to $V$.

If $Z=Z_t$ is a deterministic family with uniform exponential tails sandwiched between $(1+\epsilon)^{-1}V$ and $(1+\epsilon)V$ in increasing convex order for every fixed $\epsilon>0$ eventually, then
$$
 e^{-\beta t}\mathbf E[H_t(Z_t)\mid\mathcal F_t]\longrightarrow B
 \quad\text{almost surely}.                                        \tag{3}
$$
Indeed the score is increasing convex in each coordinate separately, so comparison holds even on each fixed tree. By (2) the actual normalized scores converge almost surely along $t=j/k$, $j\to\infty$ for every positive integer $k$, by Chebyshev and Borel–Cantelli. This last assertion only needs conditionally iid weights at each such time, without independence between times.

## 3. Growth and the limiting permuton

At time $2t$ the growing-tree score, multiplied by $e^{-2\beta t}$, has the representation $e^{-\beta t}H_t(U_t1)$ by using descendants from time $t$. By (1)–(3) it converges almost surely to $B$ along the grids just described, simultaneously for all $k$. The unnormalized scores increase, so squeezing between adjacent grid points and then letting $k\to\infty$ gives almost sure convergence at all real times.

The leaf-count martingale $e^{-s}N_s$ converges almost surely to a unit exponential variable $W$ by the geometric marginals. At the jump times to size $n$ we obtain
$$
 n^{-\beta}L(\pi_n)\longrightarrow D=B/W^\beta.
$$
This has law $D_p$ by [the distributional result](../../p5g-separable-permutations.md).

We describe the limiting measure explicitly. For each leaf $i$ at time $t$ let $W_i$ be the limit of its descendant count after a further duration $s$, multiplied by $e^{-s}$. Conditional on $\mathcal F_t$ these are iid unit exponentials and
$$
 W=e^{-t}\sum_i W_i.
$$
Assign that leaf mass $e^{-t}W_i/W$ in the limiting permuton. The descendant blocks form consecutive intervals in both coordinates, ordered by the tree and its signs. The assigned masses are consistent under refinement by the branching identity. At each split the relative child fractions are $U,1-U$ for uniform $U$, independent of their internal normalized subdivisions and signs. Indeed the ratio of two independent exponentials to their sum (taking the first as numerator) is uniform and independent of the sum and of the initial holding time. Induction over every finite depth gives the independence of the subdivisions from the total martingale limit and from other subtrees. Equivalently, within any leaf the entire embedded permutation growth chain is independent of its holding times and hence of its total limit.

For clarity the fractions determine a measure with uniform coordinate marginals. At depth $j$ the expected sum of squared block masses is $(2/3)^j$, so the maximum mass tends to zero almost surely. The nested squares of these side lengths, each of mass its side length, therefore specify a unique measure. This is also the weak limit of the growing permutations since at every fixed depth the proportions converge to the assigned masses and the block order is fixed. It is the recursive separable permuton of [Féray and Rivera-Lopez](https://arxiv.org/abs/2306.04278). Conditional on $\mathcal F_t$ the normalized subpermutons are iid with this law, independent of the $W_i$.

## 4. Sampling the same measure

Use a rate-one Poisson process $P_s$ independent of the tree and the nested samples. Take the first $P_{e^{2t}W}$ samples. Given the tree, the numbers entering the time-$t$ leaves are independent Poisson variables of means $e^t W_i$. Integrating over the $W_i$ conditionally on $\mathcal F_t$ gives independent geometric variables on the nonnegative integers of mean $\lambda=e^t$, independent of the internal subpermutons. Given their sizes, the sampled permutations inside the leaves are independent with the recursive law at those sizes by the sampling identity in [§1 of the exponent proof](../../p5f-ultra-fat-tails.md#1-comparisons-sampling-and-tails). The score decomposes exactly by the top tree.

Set $s=\log(1+\lambda)$ and $a=\lambda/(1+\lambda)$. Each leaf count is positive with probability $a$, and conditional on positivity is geometric on the positive integers with parameter $e^{-s}$. Hence the sampled score multiplied by $e^{-2\beta t}$ is $e^{-\beta t}H_t(Z_t)$ where
$$
 Z_t=\mathbf1_{\{\text{positive count}\}}e^{\beta(s-t)}U_s1
$$
in law, with an independent Bernoulli factor. By Jensen and stochastic domination,
$$
 a e^{\beta(s-t)}U_s1\preceq Z_t\preceq e^{\beta(s-t)}U_s1.
$$
Both deterministic factors tend to one. Thus (1) gives the sandwich required by (3), and the exponential tails are uniform. The sampled score after normalization converges almost surely to the same $B$ on all the grids. Monotonicity again gives convergence as $t\to\infty$. Since $P_{e^{2t}W}/e^{2t}\to W$ almost surely and the process passes through each sufficiently large integer, the sampled scores at size $n$ divided by $n^\beta$ converge almost surely to $D$ as well.

Finally the sample sequence is conditionally independent of the growing tree given $\mu$. Its limiting score is also measurable in the growing tree. Conditional independence therefore forces $D$ to be measurable in $\mu$ up to null sets. This proves the assertion.
