# Logarithmic exponents need not exist, even without ties

Take the compact space of mean-zero probability laws on $[-1,1]$ in the weak topology. For a law in this space let $L_n$ denote the longest increasing subsequence length of the walk through its first $n$ positions. Put
$$
 A_n(x)=\frac{\log(x/\sqrt n)}{\log\log n},\qquad n\ge3.
$$

**Proposed theorem.** On a dense $G_\delta$ set of laws, every convolution power is atomless and singular, and the set of subsequential limits of $A_n(L_n)$ is the entire interval $[0,3/2]$ almost surely. The same holds for $A_n(\mathbf E L_n)$. Both statements hold for strict and weak increase.

The same oscillation occurs for $X=\operatorname{Bernoulli}(p)-p$ for a dense $G_\delta$ of irrational $p\in(0,1)$. In contrast, [Lebesgue-almost every such parameter](supporting/walks/rotation.md) gives exponent $3/4$. The relevance of Baire category is that arbitrary neighborhoods of an increment law can exhibit both extremes at arbitrarily late finite horizons. The two-point examples need no rare extra atoms.

## Universal bounds

For every nondegenerate law in our space the [occupation bound](supporting/walks/clock.md) and [stopping argument](p5a-centered-walks.md) give upper limit at most $3/2$, for expectations and almost surely. For the lower limit, a displacement $D>0$ in any consecutive block gives a strictly increasing subsequence of length at least $D$ by taking strict records, since each step is at most one. By the central limit theorem a block of length $m$ has probability bounded below of displacement at least $c\sqrt m$ for large $m$. Use one block for the expectation, and $\lceil(\log\log n)^2\rceil$ independent blocks at dyadic sizes $n$ for the almost sure estimate. The failure probabilities are summable over these sizes. Monotonicity then gives lower limit at least zero. The change of either normalized statistic in a single step tends to zero since the length increases by at most one. It suffices to attain both endpoints as limits.

## Two perturbations

Nondegenerate centered finite laws on rational points strictly inside the interval are dense. For instance shrink slightly towards zero, then round to a rational mesh randomly preserving each point's conditional mean. Arbitrarily small symmetric contamination ensures nondegeneracy. Write $\lambda$ for one such law, with support in $q^{-1}\mathbb Z$.

Fix a positive integer $j$. At any horizon $n$ put
$$
 U_n=\sqrt n(\log n)^{3/2-1/j},\qquad V_n=\sqrt n(\log n)^{1/j}.
$$
For each arbitrarily large lower cutoff on $n$, consider two requirements on the law, allowing different $n$ beyond that cutoff.

* The strict length exceeds $U_n$ with probability greater than $1-2^{-j}$ and has expectation greater than $U_n$.
* The weak length is below $V_n$ with probability greater than $1-2^{-j}$ and has expectation below $V_n$.

Each defines an open set. Indeed for any fixed $n$, strict length is lower semicontinuous in the increments and weak length is upper semicontinuous, by the finite lists of strict or closed inequalities. Use weak convergence of product laws, boundedness for the expectation, then take the union over $n$.

For density, first choose $n$ large for $\lambda$. Its weak length exceeds $2U_n$ with probability tending to one by the [finite lattice lower bound](p5a-centered-walks.md). The expected number of distinct positions is $O_\lambda(1+q\sqrt n)$ by the maximal inequality applied to the range. Now shift every increment by $+\epsilon$ or by $-\epsilon$, with $0<n\epsilon<1/q$, small enough to stay inside the interval. Restore centering by mixing in the opposite endpoint with probability $\epsilon/(1+\epsilon)$. With probability at least $1-n\epsilon$ the entire sample consists of shifted original increments.

On that event every strict comparison of original positions survives. The positive shift resolves all ties in the increasing direction, so the new strict length dominates the old weak one. The negative shift resolves all ties downwards, so even the weak length is at most the original number of distinct positions. The error in expectation from exceptional samples is at most $n^2\epsilon$. Choose $n$ sufficiently large and then $\epsilon$ arbitrarily small. The two perturbations give the respective requirements within any neighborhood of $\lambda$, using Markov's inequality for the second. Both open sets are dense.

Intersect over $j$ and all lower cutoffs. For each law in this residual set choose deterministic witnessing horizons increasing with $j$ for each requirement. Borel–Cantelli gives both extremes almost surely. The expectation requirements give the same directly for the means.

Atomless laws contain a dense $G_\delta$ here. They are dense by shrinking and adding an independent small centered uniform noise, and the probability that two independent samples agree is upper semicontinuous. For every fixed convolution power, singularity also holds on a dense $G_\delta$. For each $j$ require mass greater than $1-2^{-j}$ on some open set of Lebesgue measure less than $2^{-j}$. These open requirements contain every finite law and imply singularity by taking the limsup of the sets. Intersect over the countably many powers. Atomlessness passes to all powers. In particular with probability one there are no ties anywhere in the walk.

## Two-point laws

Repeat the open-set argument in parameter space starting with any rational $p_0\in(0,1)$. Moving to $p=p_0\mp\epsilon$ shifts the increments by $\pm\epsilon$ on the event that the underlying Bernoulli trials agree, whose complement has probability at most $n\epsilon$ under a common uniform coupling. Thus the same two perturbations work at every rational parameter. Intersect also with the irrationals, so distinct times can never give equal positions. This proves the parameter version.
