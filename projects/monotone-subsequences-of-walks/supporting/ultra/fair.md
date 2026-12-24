# A fair-sign scaling limit with exponential convergence in Yule time

In the setting of [the ultra-fat-tailed proof](../../p5f-ultra-fat-tails.md), take $p=1/2$. We use only $a_n\asymp n^\beta$ and $2\beta-1>1/\sqrt3-1/6$, which follow from that proof including the short integer certificate. In particular no numerical profile estimate is needed. We prove that $L_n/n^\beta$ converges in law and in all positive moments to a positive nonconstant random variable. In the increasing recursive separable permutation growth coupling it also converges almost surely. The latter is a statement about that coupling of permutation sizes.

## 1. Mean-normalized shapes

Use the fair signed rate-one Yule tree from §3 there. Write $X_t$ for its optimal score, $\mu(t)=\mathbf E X_t\asymp e^{\beta t}$ and $Z_t=X_t/\mu(t)$. For a mean-one nonnegative variable $Z$, let
$$
 r_Z=\mathbf E\min(Z,Z'),\qquad b_Z=1-r_Z/2
$$
with $Z'$ an independent copy. Then $(\log\mu)'(t)=b_{Z_t}$ by (5) there. The geometric comparison from (2) there gives
$$
 \operatorname{Var}(Z_t)\le 1+1/\mu(t).
$$
All positive moments of $Z_t$ are uniformly bounded by (3) there.

For fixed $s\ge0$ put
$$
 v(t)=W_2^2(\mathcal L(Z_t),\mathcal L(Z_{t+s})).
$$
The crucial fact is that $v$ contracts exponentially in $t$, uniformly in $s$. Couple $Z=Z_t$ and $Y=Z_{t+s}$ by increasing quantiles of a common uniform variable $U$ on $(0,1)$, so $D=Z-Y=d(U)$ has mean zero and $\mathbf E D^2=v(t)$. Use independent copies $(Z',Y')$ from $U'$ and put
$$
 \Delta=\min(Z,Z')-\min(Y,Y').
$$
Since $\Delta=d(\min(U,U'))$, centering gives
$$
 |\mathbf E\Delta|=\left|\int_0^1 (1-2u)d(u)\,du\right|
 \le \sqrt{v(t)/3}.                                                \tag{1}
$$
This cancellation will give the strict contraction.

Advance both laws by a time $h>0$ using a common top Yule tree of duration $h$, then independent copies of the quantile pair at the leaves. Multiply the resulting two scores by $\mu(t)/\mu(t+h)$ and $\mu(t+s)/\mu(t+s+h)$ respectively. This couples the desired normalized laws by the branching property and homogeneity of sum and maximum. The ratios are $1-h b_Z+o(h)$ and $1-h b_Y+o(h)$. The one-leaf and two-leaf probabilities are $1-h+O(h^2)$ and $h+O(h^2)$. The contribution to squared distance from at least three leaves is $O(h^2)$ since given $k$ leaves the scores are bounded by sums with second moments $O(k^2)$ and the count is geometric.

In the two-leaf case the mean squared difference before applying the ratios is
$$
 \tfrac12\mathbf E(D+D')^2+
 \tfrac12\mathbf E(\max(Z,Z')-\max(Y,Y'))^2
 =2v(t)-\tfrac12\mathbf E\Delta^2.
$$
Indeed the quantile coupling sorts both pairs the same way, so the two squared differences for the minimum and maximum sum to $D^2+(D')^2$. Expanding the single-leaf term now gives the upper right Dini derivative estimate
$$
 D^+v(t)\le(1-b_Z-b_Y)v(t)
   -\tfrac12\mathbf E\Delta^2+
    \mathbf E\Delta\cdot\mathbf E[D(Z+Y)/2].
$$
Here $b_Z-b_Y=-\mathbf E\Delta/2$. By Cauchy–Schwarz and the variance estimate,
$$
 |\mathbf E[D(Z+Y)/2]|\le (1+C e^{-\beta t})\sqrt{v(t)}.
$$
Using (1), $\mathbf E\Delta^2\ge(\mathbf E\Delta)^2$, and the fact that $x-x^2/2$ is increasing on $[0,1/\sqrt3]$, we conclude
$$
 D^+v(t)\le\big(1-b_Z-b_Y+1/\sqrt3-1/6+C e^{-\beta t}\big)v(t).
$$
All functions are continuous, for instance by the geometric mixture and local uniform bounds on its moments. Integrating the Dini inequality by the usual integrating factor and using $\log\mu(u)=\beta u+O(1)$ yields
$$
 \sup_{s\ge0}W_2^2(\mathcal L(Z_t),\mathcal L(Z_{t+s}))\le C e^{-\kappa t},
 \qquad \kappa=2\beta-1-1/\sqrt3+1/6>0.                            \tag{2}
$$

The normalized laws converge in $W_2$ by completeness, with the displayed rate for squared distance. By (1), $b_{Z_t}$ converges to a constant at rate $O(e^{-\kappa t/2})$. That constant must be $\beta$ since $\log\mu(t)=\beta t+O(1)$. Integration to infinity gives
$$
 e^{-\beta t}\mu(t)=c+O(e^{-\kappa t/2}),\qquad 0<c<\infty.         \tag{3}
$$
Hence $V_t=e^{-\beta t}X_t$ has a limiting law in $W_2$ and convergence of all positive moments by the uniform tail estimate.

## 2. Fixed sizes

A monotone Tauberian transfer already suffices for the distributional assertion. For each integer $k\ge1$, write $c_k=\lim_t\mathbf E V_t^k>0$. With $z=1-e^{-t}$ the geometric mixture gives
$$
 \sum_{n\ge1}\mathbf E L_n^k z^{n-1}
 \sim c_k(1-z)^{-1-k\beta}.
$$
The coefficients are nondecreasing. By the Hardy–Littlewood–Karamata power-series theorem and monotone density theorem,
$$
 \mathbf E (L_n/n^\beta)^k\longrightarrow c_k/\Gamma(1+k\beta).
$$
Explicitly, the power-series theorem gives partial sums asymptotic to $c_k n^{1+k\beta}/\Gamma(2+k\beta)$, then difference quotients on the ranges $[(1-\epsilon)n,n]$ and $[n,(1+\epsilon)n]$ squeeze the coefficients as $\epsilon\downarrow0$. The exponential tails of $L_n/n^\beta$ give moment determinacy, tightness and convergence of all positive moments.

## 3. Convergence on the growing tree

The following argument also proves the fixed-size transfer independently, including almost sure convergence on the recursive permutation growth space. Couple the variables $V_t$ at all times on the same growing signed tree. For $s\ge0$ write
$$
 A(t)=\mathbf E(V_t-V_{t+s})^2,\qquad m(t)=\mathbf E(V_t-V_{t+s}).
$$
Expose the initial tree of duration $h$. Each of its leaves carries an independent coupled pair $(V_t,V_{t+s})$, the same branch signs are used for both, and both outputs are multiplied by $e^{-\beta h}$. In the two-leaf case the sum operation has expected squared difference $2A(t)+2m(t)^2$, and the maximum operation has expected squared difference at most $2A(t)$ by the Euclidean Lipschitz inequality. As above, the events with more leaves contribute $O(h^2)$. Thus
$$
 D^+A(t)\le(1-2\beta)A(t)+m(t)^2.
$$
Continuity follows on the growing tree by almost sure continuity at each deterministic time and local moment bounds. By (3), $m(t)^2=O(e^{-\kappa t})$ uniformly in $s$. Since $\kappa<2\beta-1$, integration gives $\sup_s A(t)\le C e^{-\kappa t}$. We obtain convergence to a variable $V$ in $L^2$, with $\mathbf E(V_t-V)^2\le C e^{-\kappa t}$. By Borel–Cantelli this holds almost surely in the sense of convergence along the grids $j+i/j$, $0\le i\le j$, $j\ge1$. The unnormalized scores increase with time, and the mesh tends to zero, so convergence holds almost surely for all real times tending to infinity.

Write $N_t$ for the leaf count. The nonnegative martingale $e^{-t}N_t$ converges almost surely to $W$, which has the unit exponential law by the geometric marginals. At the jump times when the size is $n$ we therefore obtain
$$
                    L_n/n^\beta\longrightarrow Y=V/W^\beta
                    \quad\text{almost surely}.
$$
The limit $Y$ is independent of $W$, because the recursive growth chain and the holding times are independent. This recovers the moment formula above. The small-value bound of (3) of the main proof implies $Y>0$ almost surely. To see it is nonconstant, the uniform root split recursion gives the distributional identity
$$
 Y\overset{d}=\mathcal A(U^\beta Y_1,(1-U)^\beta Y_2),
$$
where $\mathcal A$ selects sum or maximum fairly, $Y_i$ are independent copies and $U$ is uniform, all independent. This follows by conditioning on the split and letting both random sizes tend to infinity. A positive constant cannot satisfy the identity since the maximum case makes the value strictly smaller.

## 4. Samples from a single recursive separable permuton

For a fixed random recursive separable permuton and nested iid samples from it, $L_n/n^\beta$ also converges almost surely to a variable with the law of $Y$, measurable with respect to the random permuton.

First we record a polynomial rate for the means:
$$
              a_n/n^\beta=\mathbf E Y+O(n^{-\eta})                 \tag{4}
$$
for some $\eta>0$. Work on the growing tree. Write $W_t=e^{-t}N_t$. The geometric law and martingale property give $\mathbf E(W_t-W)^2=e^{-t}$. At any deterministic $t\in[\log n-2,\log n+2]$ both $V_t-V$ and $W_t-W$ thus have second moments $O(n^{-\kappa})$. Use a deterministic grid including endpoints with spacing at most $n^{-\kappa/8}$ and $O(n^{\kappa/8})$ points. With error probability $O(n^{-\kappa/2})$, both absolute differences are at most $n^{-\kappa/8}$ at every grid point, by Chebyshev and a union bound. By monotonicity of the unscaled variables they are at most $C(1+V+W)n^{-\kappa/8}$ throughout. On $1\le W\le2$, the endpoint counts bracket $n$ on this good event, and $W_t$ is bounded below by a positive constant throughout the interval. Evaluating at the jump time to size $n$ gives
$$
 |L_n/n^\beta-Y|\le C(1+V)n^{-\kappa/8}
$$
there, using the separate bound $|W_t-W|\le C(1+W)n^{-\kappa/8}$. The exceptional event costs $O(n^{-\kappa/4})$ in first moment by Cauchy–Schwarz. Since $(L_n,Y)$ is independent of $W$, conditioning on $1\le W\le2$ proves (4).

Next decorate an infinite binary tree by independent uniform split fractions and independent fair signs at the vertices. At each split use the two fractions $U,1-U$ as side lengths in both coordinates, ordering the squares by the sign. This defines the random recursive separable permuton by [Féray–Rivera-Lopez, Proposition 1.6](https://arxiv.org/pdf/2306.04278). Indeed the nested random measure construction is well defined since the expected sum of squared side lengths at depth $k$ equals $(2/3)^k$, so the maximum side tends almost surely to zero. Assigning mass equal to side length gives uniform marginals and the required distributional recursion.

On this tree there is a variable $Y_*$ with law $Y$, determined entirely by the decorations, satisfying the displayed recursion of §3 pointwise with the same variable in each child subtree. To verify this, place independent copies of $Y$ at depth $k$ and evaluate the recursion to the root, using the tree's signs and fractions. For any deeper cutoff, the two root values have squared distance in expectation at most $4\mathbf E Y^2(2/(2\beta+1))^k$. Indeed both evaluations at any fixed vertex have the same mean. At a sum the cross term of independent differences disappears, and at a maximum the Euclidean Lipschitz bound applies. Averaging the squared multipliers gives $2/(2\beta+1)<1$. This proves convergence in $L^2$. Two independent choices of boundary randomness on the same tree yield the same limit by this bound, so the limit is measurable in the tree. The recursion follows by passing to the limit at the root and similarly at every descendant.

Let $B_n=L_n/n^\beta$ for $n$ iid sample points in this tree, put $B_0=0$ and let $D_n=\mathbf E(B_n-Y_*)^2$. Conditional on $U$, the number $K$ entering the left child has the binomial law with parameters $n,U$. The two subproblems are independent given $U,K$ and independent of the root sign. The normalized sample recursion uses multipliers $(K/n)^\beta,(1-K/n)^\beta$, while the limit uses $U^\beta,(1-U)^\beta$. Replacing the latter multipliers by the former in the limit incurs squared error in expectation $O(n^{-\beta})$, by the $\beta$-Hölder bound on powers, the finite second moment and $\mathbf E(K/n-U)^2\le1/(4n)$.

With common multipliers, the squared difference for a maximum is bounded by the sum of child squared differences times squared multipliers. For a sum the additional cross term in expectation is $O(n^{-2\eta})$ uniformly in $K$, using (4) and $\eta<\beta$, since $(k/n)^\beta|\mathbf E B_k-\mathbf E Y|\le C n^{-\eta}$ including at zero. Since $K$ is uniform unconditionally, for every fixed $\epsilon>0$ the squared triangle inequality yields
$$
 D_n\le(1+\epsilon)\frac{2}{n+1}
           \sum_{k=1}^n(k/n)^{2\beta} D_k
       +C_\epsilon n^{-\min(2\eta,\beta)}.
$$
Choose $0<\delta<\min(2\eta,\beta)$ and $\epsilon>0$ small enough that $(1+\epsilon)2/(1+2\beta-\delta)<1$. The Riemann sum then gives $D_n=O(n^{-\delta})$ by induction, moving the $k=n$ term to the left for large $n$. Borel–Cantelli on $n=\lfloor j^q\rfloor$ with $q>1/\delta$, and monotonicity between these sizes, give almost sure convergence. Since the sample points are taken using only the permuton and independent sampling randomness, the limit, already determined by the tree, is measurable with respect to the permuton itself by conditional independence.

For an infinite sequence of independent signed priorities in the original walk, almost sure convergence of $L_n/n^\beta$ is impossible. Altering finitely many priorities and signs changes all scores by at most a constant depending on the last altered index, by deleting the affected prefix. Any almost sure limit would therefore be a tail variable, contradicting nondegeneracy by Kolmogorov's zero-one law.
