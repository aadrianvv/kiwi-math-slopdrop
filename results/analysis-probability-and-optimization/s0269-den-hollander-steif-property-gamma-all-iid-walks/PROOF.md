# The den Hollander–Steif block-intersection condition holds without moment assumptions

Research draft. This proves property ♠ for every nonconstant iid-increment lattice walk, resolving den Hollander–Steif's Conjecture 2.9 and their survey §4 Question 1. The proof is one-dimensional after projection, does not require recurrence, and uses no moment or regular variation. In the original RWRS setting this removes the technical condition of the authors' non-VWB theorem; the remaining moment and Bernoulli qualifications are stated separately below.

**Primary sources.** [den Hollander–Steif, *Mixing properties of the generalized T,T\(^{-1}\)-process* (1997), DOI 10.1007/BF02843158](https://doi.org/10.1007/BF02843158), [full author preprint, Definition 2.7 and Conjecture 2.9, p.15 / PDF p.16](https://pure.tue.nl/ws/files/4402329/495710.pdf#page=16) (setting on preprint p.9), and [their 2006 RWRS survey, §4 Question 1](https://arxiv.org/pdf/math/0608219#page=11). Their walk is two-sided with iid lattice steps; in the general setup the step support generates \(\mathbb Z^d\), steps do not hold, and mean zero is assumed when the mean is finite. We prove the property ♠ estimate even without these extra specifications, except for the necessarily excluded walk with all increments identically zero. If all increments are a single nonzero vector, the estimate holds trivially as noted below. Targeted searches for this problem number/name and the property-\(\gamma\) formulation did not identify an exact prior solution.

## 1. The event and a block approximation lemma

For integers \(M,N≥1\), write \(I_i=\{S_u:(i-1)M\le u\le iM\}\) for the actual visited lattice sites, including the two endpoints. For \(r\in(0,1)\), the event \(E^M_{N,r}\) in the source is that some collection of at least \(rN\) of these blocks has \(I_i\cap I_j\ne\varnothing\) for **every** pair in the collection. Property ♠ asks for \(\mathbb P(E^M_{N,r})\le C/(N^\gamma r^2)\), uniform in \(M,N,r\). We obtain \(\gamma=2/5\). Project to a coordinate with nonconstant step law if there is one: any original intersection survives projection. So below the increments are nonconstant integer-valued. If every coordinate is a constant and the constant vector is nonzero, distinct linear blocks only intersect when they are consecutive, so the maximum collection has size at most two and the required bound is immediate.

Let \(S=(S_0,\ldots,S_M)\), \(S_0=0\), be the path of one scalar block, \(S'\) an independent copy, \(Y=S_M\) and \(Y'=S'_M\). Fix \(\eta=r/64\). Choose the least **positive integer** \(h\) such that
\(\mathbb P(|Y-Y'|>h)\le\eta\); this exists and explicitly avoids a zero discretization scale. The difference walk has symmetric iid increments. Lévy's maximal inequality shows
\(\mathbb P(\max_{u\le M}|S_u-S'_u|>h)\le2\eta\);
one can see it directly by stopping at the first positive or negative exit and using the symmetry of the independent remaining displacement. By conditioning on \(S'\), there is a deterministic \(d_0,\ldots,d_M\), with \(d_0=0\), such that
\[
  \mathbb P\big(\max_{0\le u\le M}|S_u-d_u|\le h\big)\ge1-2\eta.
\tag{1}
\]
For each \(t=0,\ldots,M-1\), cyclically rotate the increment list by t. Its law is unchanged, so there is positive probability that both the original and rotated block paths satisfy (1) with the same deterministic \(d\) (at least \(1-4\eta\)). On that event the exact sum formula for the rotated increments, for all \(u=0,\ldots,M-1\), gives
\[
 |d_{(t+u)\bmod M}+\mathbf1_{\{t+u\ge M\}}d_M-d_t-d_u|\le4h .
\]
This is now a deterministic inequality for each pair \((t,u)\); no simultaneous success of all the random rotations was used. Set \(\mu=d_M\) and \(q_u=d_u-u\mu/M\) for \(0\le u<M\). Then \(|q_{(t+u)\bmod M}-q_t-q_u|\le4h\). Averaging over u and using cyclic invariance of the average proves \(|q_t|\le4h\). At \(u=M\) the affine fit is exact. Consequently a block is **good** with probability at least \(1-2\eta\), where good means
\[
   \max_{0\le u\le M}|S_u-u\mu/M|\le5h .
\tag{2}
\]
In addition, (1) gives \(\mathbb P(|Y-\mu|\le h)\ge1-2\eta\). The good indicators of the N blocks are IID, as (2) uses only each block's relative path.

## 2. A summed return bound at the block scale

Set \(W=|\mu|+10h\). A good block's range is in the translate, by its starting point, of the *same* interval \([\min(0,\mu)-5h,\max(0,\mu)+5h]\) of width W. Thus two good blocks with even one common visited point have their starting points within W of each other. In particular all these pairwise close-start conditions hold simultaneously for every good subcollection of a pairwise-intersecting collection. We will not require a common lattice site of the original ranges.

The needed bound is
\[
  \sum_{j=1}^{N}\mathbb P(|S_{jM}|\le W)\le C\eta^{-1/2}\sqrt N .
\tag{3}
\]
To prove it, let \(Q(Z,\ell)=\sup_s\mathbb P(Z\in[s,s+\ell])\) and \(Z=\epsilon Y\) for an independent fair Bernoulli \(\epsilon\). There is a scale \(\ell>0\) with \(2W/\ell\) bounded by an absolute constant and \(1-Q(Z,\ell)\ge c\eta\) (c may depend on the increment law), as follows.

If \(|\mu|\le10h\), set \(\ell=h/2\). When \(h\ge2\), minimality gives \(P(|Y-Y'|>h-1)>\eta\), hence \(P(|Y-Y'|>\ell)>\eta\). When \(h=1\), two distinct integer endpoints differ by more than \(\ell=1/2\). The largest atom of \(Y\) is at most \(p_*=\sup_xP(S_1=x)<1\) by convolution, so \(P(|Y-Y'|>\ell)\ge1-p_*\). For any closed interval J of length \(\ell\), squared probability that both independent endpoints lie in J is bounded by the probability their difference is at most \(\ell\). Thus \(1-Q(Y,\ell)\ge c\eta\) in both cases. Mixing with the 0 atom at weight \(1/2\) preserves half this deficit. Also \(2W/\ell\le80\).

If \(|\mu|>10h\), set \(\ell=|\mu|/2\). The high-probability event \(|Y-\mu|\le h\) places Y farther than \(\ell\) from 0. An interval of length \(\ell\) including 0 can have \(Z\)-mass at most \(1/2+\eta\), and one not including 0 at most \(1/2\). This gives the deficit at a scale with \(2W/\ell\le8\). The lazy step is essential in this case: an unlazy almost deterministic drift need not have concentration deficit at scale \(W\).

Use the [Kolmogorov–Rogozin concentration inequality](https://doi.org/10.1137/1106010) at length \(2W\) with all input scales \(\ell\) for iid copies \(Z_i\) of Z. It bounds \(\mathbb P(|\sum_{i=1}^{n}Z_i|\le W)\) by \(C/\sqrt{\eta n}\) for \(n\ge1\). If \(K_n\) is the independent count of heads in n fair coin tosses, the lazy sum has the distribution of \(S_{K_n M}\). For each \(1\le j\le N\),
\[
 \sum_{n=0}^{4N}\mathbb P(K_n=j)
 =E[\#\{0\le n\le4N:K_n=j\}]
 \ge P(K_{4N}\ge j)
 \ge \tfrac12.
\]
The first lower bound uses unit count increments, and the last uses binomial symmetry about \(2N\). Thus summing the lazy concentration bounds over \(0\le n\le4N\) and expanding in \(K_n\) proves (3). This de-lazifies an **averaged** return bound; a pointwise estimate for deterministic j is not required.

## 3. Counting pairs and the RWRS consequence

Let \(P_N\) count all pairs of block starts at distance at most W in the chosen coordinate, without conditioning on goodness. Block-start displacements at gap j have law \(S_{jM}\); hence \(E P_N\le C\eta^{-1/2}N^{3/2}\) by (3). By the binomial Chernoff bound, more than \(rN/2\) bad blocks occurs with probability at most \(\exp(-c_0rN)\), since the individual bad probability is at most \(2\eta=r/32\). If this does not happen and \(E^M_{N,r}\) occurs, its pairwise-intersecting collection includes at least \(rN/2\) good blocks. For \(rN\ge4\) this forces \(P_N\ge c_1 r^2N^2\) by the simultaneous interval observation. Thus
\[
   \mathbb P(E^M_{N,r}) \le C N^{-1/2}r^{-5/2}+\exp(-c_0rN).
\]
For \(r\ge N^{-1/5}\) this is at most \(C' N^{-2/5}r^{-2}\) (absorbing finitely small N and the case \(rN<4\)). When \(r<N^{-1/5}\) the same last bound follows from the trivial probability bound. This proves the exact property ♠ inequality of Definition 2.7, uniformly in M, and resolves both numbered sources.

**Separate consequence.** The original [Theorem 2.8, preprint p.15](https://pure.tue.nl/ws/files/4402329/495710.pdf#page=16), or Theorem 2.3 of the survey, already proves non-VWB of recurrent RWRS under ♠ *and* a positive fractional step moment. In their standing setting (with the stated nontrivial finite iid scenery), that moment gives finite one-step entropy, so their Theorem 1.8 turns non-VWB into non-Bernoulli. Our result removes the property ♠ gate altogether, giving the Bernoulli/non-Bernoulli recurrent–transient dichotomy in the positive-moment class by their prior transient theorem. The no-step-moment recurrent non-Bernoulli problem is not asserted here.