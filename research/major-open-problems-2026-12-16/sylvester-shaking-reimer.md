# Arbitrary-order one-endpoint shaking via disjoint occurrence

Take the notation of the [six-point shaking proof](sylvester-six-shaking.md) and the elementary parking and determinant expansion in §§2–3 of the [forest note](sylvester-shaking-forest.md), for arbitrary $m\ge2$.

**Theorem.** For all lists $P,Q$ of interior hinge labels, with repetitions allowed, and all $a,b\ge0$ with $|P|+|Q|+a+b=m$ and $ab=0$,
\[
                 D(P,Q,a,b)\ge D(PQ,\varnothing,a,b).
\]
Thus all one-endpoint powers, including order zero, obey the coefficient comparison. This proves shaking of the conditional two-chain probability with one sampled extreme chord shrunk to a point. It does not by itself establish the unconditional triangle minimum: mixed endpoint powers remain.

The combinatorial input is the finite-cube inequality of [D. Reimer, *Proof of the Van den Berg–Kesten Conjecture*, Combin. Probab. Comput. 9 (2000), 27–32](https://doi.org/10.1017/S0963548399004113), Theorem 1.2 or equivalently 1.3, in the formulation of [van den Berg–Jonasson, Proposition 1.3](https://arxiv.org/pdf/1105.3862#page=5): for arbitrary events $A,B\subseteq\{0,1\}^d$,
\[
              |A\square B|\le |A\cap\overline B|.
\]
Here $\overline B=\{\omega:1-\omega\in B\}$, and disjoint occurrence means there exist disjoint coordinate sets on which fixing the current values separately guarantees the two events, no matter how all other bits are filled. We need the bitwise-complement version for arbitrary events, not just an increasing-event estimate.

## 1. Removing endpoint chips

By reflection suppose $b=0$, put $x_0=0$ and let $R=x_{m+1}$. In the parking formula dispatch the $m-a$ interior chips first, in any prescribed order, repeated labels representing independent walks. For each fixed red/blue target partition and each successful outcome of the interior walks, the remaining target colors uniquely specify the number of red and blue left endpoint chips in the sum defining $D$. There is no binomial factor in that sum. The left chips then contribute the product of $1/x_i$ over all remaining targets $i$.

Let $p_{ij}$ be the original coordinate-martingale transition probabilities on the nearest-neighbor grid with absorbing endpoints. For interior $i$ define
\[
                        \widehat p_{ij}=p_{ij}\frac{x_j}{x_i}.
\]
These sum to one by the martingale equation; the transition to zero is impossible, and the walk stops on reaching $R$. Every path from interior label $k$ to a target $i$ before absorption has its weight multiplied by $x_i/x_k$. The walk has finite lifetime almost surely: from any interior site the probability of reaching $R$ in at most $m$ steps is bounded below by the product of the finitely many strictly positive right-transition probabilities.

Writing the product over labels with multiplicity, the weight of all successful original paths **including** the remaining left endpoint factors equals
\[
        \frac{\prod_{i=1}^m x_i^{-1}}{\prod_{k\in PQ}x_k^{-1}}
        \ \times\ 
        \Pr_{\widehat p}\{\text{all interior chips park at targets of their colors}\}.
\]
Indeed the adjusted path weights supply $\prod_{\rm occupied}x_i/\prod_{\rm chips}x_k$, and multiplication by the displayed common constant leaves exactly $\prod_{\rm remaining}1/x_i$ times the original path weights. The determinant factors of the target partition are kept separate. The common constant is the same in the aligned and mixed comparisons.

## 2. Cube of target partitions

Fix any one orientation appearing in the expansion of $d(S)d(T)$ for the target partition. Recall that the only condition on $S,T$ is that the two sites of each reciprocal pair have opposite colors, and these pairs are disjoint. Thus the compatible partitions form a full binary cube: use one bit per unpaired site to choose its color and one bit per pair to choose which member is red. All partitions have the same weight for this orientation and complementing every bit interchanges the red and blue sets. In every partition each bit specifies at most one red target.

Fix one full trajectory up to $R$ for each interior chip, sampled independently from $\widehat p$. A chip in the parking scheme takes the first currently available site of its own color on its trajectory or fails. Keep the same global dispatch order for all comparisons, with a sublist using the induced order. Let $A$ be the event on the cube that the $P$ chips alone succeed using red targets, and $B$ the analogous event for the $Q$ chips alone using red targets.

If all the interior chips park in the aligned case, take the targets actually used by the $P$ chips and those actually used by the $Q$ chips. Each group succeeds on its own with just its assigned targets: the successive claimed sites are unchanged since no earlier site along a chip's trajectory could have been one of the still available assigned targets. Moreover adding targets never hurts a deterministic list of walks. Starting with nested available sets, after each successful step they remain nested: the larger set either gives the same first available target or an extra target outside the smaller set. Therefore fixing the bits corresponding to the targets actually used by one group guarantees that group's success. These two witnesses are disjoint because each bit supplies at most one red target.

The aligned success event is consequently contained in $A\square B$. The mixed success event is exactly $A\cap\overline B$, since red and blue chips claim disjoint target sets and do not interfere. Reimer's inequality proves the desired comparison after summing over the compatible target partitions. Average over trajectories, restore the common factor of §1, and sum over orientations with their nonnegative conductance weights. This proves the theorem.

