# Sharp convergence in total variation of the extreme gaps of a random walk

Let $S_0=0$ and let $S_j$ be a random walk with iid real increments of finite, nonzero variance. Denote the order statistics of $S_0,\ldots,S_n$, counting ties with multiplicity, by $M_{0,n}\le\cdots\le M_{n,n}$. Put $W_{j,n}=M_{j,n}-M_{0,n}$ and $D_{j,n}=W_{j,n}-W_{j-1,n}$. Write $W_j,D_j$ for the limits of [Pitman and Tang, Theorem 1.1 and Proposition 1.2](https://arxiv.org/abs/2007.13991v2), also constructed below.

**Theorem.** Suppose $\mathbb E S_1=0$. For fixed $K\ge1$ the total variation distances for the first $K$ order statistics above the minimum and for the first $K$ gaps are identical and satisfy
$$
      d_{\rm TV}\big(\mathcal L((W_{j,n})_{j=1}^K),\mathcal L((W_j)_{j=1}^K)\big)
                                      \asymp n^{-1/2}.
$$
The same order holds for the laws of the entire point configurations
$$
             \left.\sum_{j=1}^n\delta_{W_{j,n}}\right|_{[0,w]},
       \qquad \left.\sum_{j\ge1}\delta_{W_j}\right|_{[0,w]}
$$
for every fixed $w>0$, equivalently the counting processes in their (1.6). With nonzero drift all these distances are $O(1/n)$. Constants may depend on the increment law and on the fixed cutoff $K$ or $w$.

This answers the optimality question immediately before Proposition 1.6 of Pitman and Tang. Their stated upper bound is $O(n^{-1/4})$ for continuous increments with finite second moment. We need neither continuity nor aperiodicity.

## 1. One insertion, viewed from the two ends

In the Feller construction, run the walk forever. Form an upward list of increments $S_i-S_{i-1}$ with $S_i>0$ and a downward list with $S_i\le0$, in their original order within each list. At stage $m$ keep the partial sums of the upward list through time $m$ and the negatives of the partial sums of the downward list through $m$. Count the initial zero once, and use multiplicities. This gives a nested sequence of point configurations, whose infinite union gives the limiting order statistics including the initial zero. At each stage $m$ the increasing rearrangement has the law of $(W_{j,m})_{j=0}^m$ by [Pitman and Tang, Lemma 2.1 and §3.1](https://arxiv.org/abs/2007.13991v2).

The useful observation is that the point added at time $m$ is the **larger of the two endpoint heights**. Indeed let $A,B$ be the final upward partial sum and the negative final downward partial sum, using zero for an empty list. Then $A-B=S_m$. We insert $A$ when $S_m>0$ and $B$ otherwise. By the same Feller identity the configuration together with these two heights has the law of
$$
      \big(\{S_j-\min_{0\le i\le m} S_i:0\le j\le m\},
                     S_m-\min_{0\le i\le m} S_i,\ -\min_{0\le i\le m} S_i\big).
$$
Consequently an insertion changing the first $K$ values requires that at most $K$ of the $m+1$ unshifted walk values lie strictly below $\max(0,S_m)$. An insertion into $[0,w]$ requires both endpoints to be within $w$ of the minimum. A fixed-stage probability can therefore be estimated on an ordinary walk. Independence between stages is unnecessary.

## 2. The upper bounds for zero drift

We use [Addario-Berry and Reed, Theorem 2 and Lemma 3(iii)](https://arxiv.org/abs/0802.2491) for the elementary bounds, also valid for the reflected walk,
$$
  \sup_x\Pr(S_l\in[x,x+1])\le C l^{-1/2},\qquad
  \Pr(\min_{j\le l} S_j\ge-h)\le C(1+h)l^{-1/2}\quad(h\ge0).
$$
For a walk starting at $x$ the probability of at most $K$ strictly negative positions in the next $l$ steps is at most
$$
                   C_K(1+x^+) l^{-1/2}.                             \tag{1}
$$
To see this consider its first strict descent below zero, then successive strict descents below the previously attained negative record. At most $K$ negative positions imply the $(K+1)$st such time exceeds $l$. One of the first $K+1$ waiting times must exceed $l/(K+1)$. The first is bounded in tail by the survival estimate from height $x^+$ and the others have the same bound from zero by the strong Markov property.

Divide the increments into three blocks with the two exterior blocks of length $l=\lfloor m/3\rfloor$. Read the first block forward starting at zero, and read the last backward from $S_m$ subtracting $S_m$, so the latter has reflected increments. For the fixed-interval insertion both blocks must stay above $-w$ and $|S_m|\le w$. Conditional on the exterior blocks the last constraint costs $O_w(m^{-1/2})$ by the interval bound applied to the middle block. The independent survival bounds each cost $O_w(m^{-1/2})$, giving $O_w(m^{-3/2})$.

For a change to the first $K$ order statistics both exterior walks must have at most $K$ strictly negative positions. In addition
$$
                       |S_m|\le R+R',
$$
where $R,R'$ are the respective maxima of their first $K$ steps including zero. Indeed if $S_m\ge0$ then at least one of the first $K+1$ positions must be at least $S_m$. The other case uses the reversed walk. For $l>2K$, condition on these first $K$ steps of each exterior walk. The remaining exterior restrictions cost at most $C_K(1+R)(1+R')/m$ by (1). After the exterior blocks are fully exposed the middle block constraint costs at most $C(1+R+R')/\sqrt m$. The product is integrable with expectation $O_K(m^{-3/2})$ by independence and the finite second moments of $R,R'$. Summing the insertion bounds over $m>n$ gives both asserted upper bounds by coupling. The gap vector and the shifted order vector are related by an invertible linear map.

## 3. A matching lower bound from a single threshold

Fix $w>0$. We will choose $0<a<w$ so that
$$
        \Pr(W_{1,n}>a)-\Pr(W_1>a)\ge c n^{-1/2}.                      \tag{2}
$$
This distinguishes both types of observations. In the nested coupling the left side equals the sum over $m>n$ of the probabilities that stage $m$ changes the first gap from above $a$ to at most $a$. Indeed only one crossing can occur, and the first value stabilizes almost surely by the construction. By §1 an ordinary walk event sufficient for this change is
$$
       |S_m|\le a,\qquad
       S_j>\min(0,S_m)+a\qquad(0<j<m).                              \tag{3}
$$
Then the two endpoints account for precisely the two points in the closed window of height $a$, and the added point is one of those two, including when both are zero after centering.

Choose support points $p>0$ and $-q<0$ of the increment law. We may assume $q\ge p$ by reading the entire path in reverse relative to its endpoint if needed, which preserves (3) and changes the increments to iid reflected ones. Choose $a<\min(p,q)/4$. Require the first and last increments to be within $a/16$ of $p$ and $-q$ respectively. For the middle $m-2$ increments require nonnegative partial sums and total in
$$
                    [q-p,\ q-p+a/4].
$$
These independent conditions on the three blocks ensure (3). For any list with nonnegative total, some cyclic rotation has all partial sums nonnegative, by starting after a minimum. Thus the middle requirement has probability at least
$$
              \frac{1}{m-2}\Pr(S_{m-2}\in[q-p,q-p+a/4]).
$$
For nonlattice increments the last probability is at least $c/\sqrt m$ for all large $m$ by Stone's local limit theorem. In the lattice case take the maximal span $h>0$, with increments supported on $b+h\mathbb Z$. The point $q-p$ belongs to $-2b+h\mathbb Z$. Thus whenever $mb$ modulo $h$ lies in $[0,\min(a/4,h/2)]$, the interval contains a point of $(m-2)b+h\mathbb Z$. The maximal-span lattice local limit theorem gives the same lower bound for such $m$. These indices have positive asymptotic density, by periodicity for rational $b/h$ and equidistribution otherwise. Summing over the resulting positive proportion of $n<m\le2n$ proves (2).

## 4. Nonzero drift

For positive drift use the original walk and its almost surely locally finite infinite set of positions. Put $H=w+\max_{0\le j\le K}S_j$. If all positions after $n$ are above $H$, both observations have already stabilized, since the current minimum is at most zero and at least $K+1$ positions are at most $H$. For drift $\mu>0$, $\Pr(H>\mu n/2)=O(n^{-2})$ by the second moment. On its complement, any later position below or equal to $H$ forces $|S_m-m\mu|\ge m\mu/2$ for some $m\ge n$. Kolmogorov's maximal inequality on dyadic blocks bounds this by $O(1/n)$ after summation. The stabilized laws coincide with the Pitman–Tang limits by uniqueness. For negative drift reverse time relative to the endpoint at each finite horizon to get the same observations in law with iid reflected increments.

See the [source notes](PRIOR.md) for prior results and the search scope.
