# A one-way path factor from the critical beta-splitting tree to the beta coalescent

> **Verification campaign (2026-12):** VERIFIED (full read) — [report](../../../review/reports/r289.md)

Proposed proof. The review is internal, not peer review or formal verification.

## 1. Statement

[Aldous and Janson, *The Critical Beta-splitting Random Tree II*, §6.4, Open Problem 19](https://arxiv.org/pdf/2303.02529#page=58) ask for precise connections between the exchangeable fragmentation $\mathrm{CTCS}(\infty)$ and the beta$(2,1)$ coalescent. They note an identity in law for two frequency processes and matching leading collision / height asymptotics. We give a structural answer: a deterministic causal map on the *whole exchangeable partition process*, in one direction only. We classify the coalescents obtainable this way subject to a natural geometric condition.

Time units matter. We normalize CTCS so a given pair separates at rate one. We take beta$(2,1)$ with measure $\Lambda(dp)=p\,dp$; this is the clock for which the singleton mass has the same law as the tagged CTCS mass. Taking the beta **probability** measure $2p\,dp$ simply runs the coalescent twice as fast, so in that convention read the path correspondence at coalescent time $t/2$ versus tree time $t$.

All partitions here are on $\mathbb N$, and histories include the labels. An equivariant map commutes almost surely with every finite permutation of the labels. Causal means that at each time $t$ the output through $t$ is measurable in the input through $t$ (modulo null sets). The input is the unmarked CTCS history only: neither an extra distinguished label nor independent random bits are supplied. A **ray factor** is such a deterministic, causal, equivariant map to a coalescent for which, almost surely simultaneously for all $t$, the set of singleton labels of the output is **one entire clade** of the input at $t$.

**Theorem.** Let $\Lambda$ be a finite measure on $(0,1)$ with $\int p^{-1}\Lambda(dp)<\infty$, and put
$$
\gamma(dp)=p^{-2}\Lambda(dp),\qquad f(p)=\min(p,1-p).
$$
A ray factor from CTCS to the $\Lambda$-coalescent exists if and only if
$$
f_\#\gamma(dx)=\nu(dx):=\frac{dx}{x(1-x)},\qquad 0<x<1/2,
\tag{1}
$$
where the equality includes no atom at $1/2$. This holds in particular for $\gamma_0(dp)=dp/p$, the beta$(2,1)$ case. In this case the selected clade's process, including the labels of its successive discarded sides, has the law of the clade of an extra sampled tag with the tag itself erased. Conversely there is **no** deterministic equivariant map from the beta$(2,1)$ coalescent history to the CTCS history, even allowing use of the whole future.

This is not a time reversal. In fact even a deterministic decreasing clock $u(t)$ cannot turn the unmodified CTCS partitions into this coalescent. On two labels the probability of being together would force
$e^{-u(t)}=1-e^{-t/2}$ for $t>0$. This clock is continuous and strictly decreasing, so the reversed restriction to three labels could only merge two blocks at a time. The coalescent has a positive triple-merger rate $\int p\,\Lambda(dp)=1/3$ from three singletons.

Nor is the factor an operation on an isolated $n$-leaf tree. The common output has the required law on **all** finite restrictions simultaneously. A label whose first merger in the infinite coalescent is at time $t$ may still be singleton at $t$ after restriction; the statement about one clade applies before restriction.

**Relation to the scalar embedding theorem.** The folding condition itself has a precise precedent. [Pitman and Winkel, *Regenerative tree growth: Markovian embedding of fragmenters, bifurcators, and bead splitting processes*, Definition 12 and Theorem 14](https://arxiv.org/pdf/1304.0802#page=17) characterize a multiplicative **mass process** as a Markovian path in a binary homogeneous fragmentation: its jump measure in retained fraction $u$ plus its reflection gives the symmetric dislocation measure. With $u=1-p$ and the smaller-daughter convention this is exactly (1) at the scalar level. Their construction (p. 19 of the linked PDF) follows named labels and uses probabilistic switching. Their definition allows an enlarged filtration and has a conditional independence clause concerning the future outside the current fragment. Our requirement is different: we ask for the entire labeled coalescent as a deterministic, permutation-equivariant causal function of the input. We do not require that extra conditional independence; in fact we use discarded subtrees. We prove necessity directly for our notion, give a weighted ray rule, and explain how to supply all the requisite random choices from the observed past.

## 2. Two point-process descriptions

### 2.1. Ghost tag

Write $F$ for CTCS, and call the blocks of $F_t$ clades. We recall the exchangeable construction and give the calculation needed here; see also [Aldous and Janson, Part III, §§4.2–4.6](https://arxiv.org/pdf/2412.09655#page=17). On a finite clade of size $m$, each specified unordered bipartition with part sizes $k,m-k$ occurs at rate
$$
\frac{(k-1)!(m-k-1)!}{(m-1)!}.
\tag{2}
$$
Clades evolve independently. These rates are consistent under deletion by the beta integral (the two ways to place a deleted label in a visible split have rates summing to the original rate). The total rate is $H_{m-1}$, and the two-label separation rate is one. Consistent finite histories give the infinite process, with independent fresh evolutions inside the clades at a deterministic time. We always use the right-continuous version on every finite restriction.

Add a ghost label $\star$. The clade containing it is described by points $(s,p)$ of a Poisson process of intensity $ds\,\gamma_0(dp)$. At a point, every ordinary label still with $\star$ is independently peeled away with probability $p$. The peeled labels form a fresh independent CTCS starting then; use separate histories for distinct peels. The construction is well-defined: each label is hit at rate one. For a finite restriction containing $\star$, the rate of peeling a given set of $k$ out of $m-1$ ordinary labels is $\int p^k(1-p)^{m-1-k}\,dp/p$, precisely (2). Thus the construction is exact, including the conditional independence of the discarded subtrees given the peel times, proportions and sets of labels.

Conditional on the points, the mass still accompanying the ghost at $t$ is
$$
M_t=\prod_{s\le t}(1-p_s)>0,
$$
and each peel has mass $M_{s-}p_s$. Here and below mass means asymptotic frequency, relative to the starting clade when working inside a subtree. Positivity on bounded intervals follows from $\int p\,\gamma_0(dp)<\infty$ and no mark at 1. The identities follow by conditional strong laws for all the countably many peels and for survival (or the empirical distribution of first-hit times). The same description holds for any fixed ordinary label used as tag instead. Consequently, simultaneously along every ordinary label's history, all its splits have positive unequal daughter masses, every clade at finite time has positive mass, and these masses can be read from the labeled history. At fixed times the masses sum to one: by exchangeability the chance a sampled label belongs to zero-frequency dust is zero. This also follows from the partition paintbox representation; by refinement the conclusion holds for all times using rational upper endpoints.

Given the entire ordinary history, the conditional probability that $\star$ belongs to a particular clade at $t$ is its mass. For example, test against a bounded cylinder in finitely many ordinary labels, replace $\star$ by each of many labels outside the cylinder and average by exchangeability. The empirical frequency gives the asserted conditional probability, first for the clade of a specified label, then for all clades; cylinder approximation gives the claim for the full history. The chosen clade at any terminal time determines all ancestral choices up to it.

We will use one source of intrinsic randomness. For a fresh CTCS and $\ell>0$, let $V_\ell$ be the largest clade mass at time $\ell$. Its law is atomless. Indeed $-\log M_\ell$ is atomless: restrict the Poisson sum to $p\ge\delta$, whose law is continuous except for the no-point atom of mass $\delta^\ell$, and let $\delta\downarrow0$, using independence of the remainder. An atom of $V_\ell$ at $v>0$ would give an atom of $M_\ell$ there since the ghost picks such a clade with conditional probability at least $v$. Thus
$$
U_\ell=G_\ell(V_\ell), \qquad G_\ell(v)=\mathbb P(V_\ell\le v)
\tag{3}
$$
is uniform on $(0,1)$. The CDF is a fixed deterministic function, jointly measurable in $(\ell,v)$ by measurability of the clade frequencies. This formula applies conditionally whenever the elapsed time is given and the normalized subtree is fresh.

### 2.2. Coalescent marks

For $\gamma$ as in the theorem the analogous Poisson points of intensity $ds\,\gamma(dp)$ give the coalescent: mark blocks independently with probability $p$, merging all marked blocks. For $b$ current blocks on a finite restriction, the rate for a specified $k$-tuple, $2\le k\le b$, is
$$
\int p^k(1-p)^{b-k}\gamma(dp)
=\int p^{k-2}(1-p)^{b-k}\Lambda(dp).
\tag{4}
$$
It is useful to implement this by peeling **primary** labels (those not yet marked), exactly as for the ghost. At each point, form a new **secondary** block from the newly peeled labels together with all existing secondary blocks independently marked with probability $p$. Each point peels infinitely many labels, since the primary mass just before it is positive. Thus the primary labels are precisely the singletons in the infinite partition. These are standard extended-coalescent ideas, not a new block-count coupling; see [Gnedin, Iksanov and Marynych (2011)](https://doi.org/10.1239/jap/1324046023) and [Gnedin et al., §3 and §4](https://arxiv.org/pdf/1708.03938#page=10).

For clarity, assign each secondary block its birth point as identifier, and put independent uniforms on every ordered pair of points in increasing time, independent conditionally on the primary history. A block born at $u$ goes to the first later point $s$ whose $(u,s)$ uniform is below $p_s$; continue from that new identifier. There is no problem of ordering a dense set of points: on every bounded interval $\sum p_s<\infty$ almost surely. Conditional on the points, the expected number of admissible increasing paths of $k$ steps from a given birth is at most $(\sum p_s)^k/k!$. Thus all these trajectories are well-defined and locally finite, simultaneously for countably many births. Equivalently on finite restrictions, jumps involving a marked block occur at finite rate, including possible single-block changes of identifier, and the fresh marking rule gives (4). The singleton mass is the product above with intensity $\gamma$, with relative decrements exactly $p_s$.

## 3. Necessity of (1)

This direction allows even independent auxiliary randomness available at time zero. Suppose the singleton set $S_t$ is one entire CTCS clade, with the stipulated causality. By §2.2 it has positive mass at every finite time. For any finite $T$, choose any $i\in S_T$. Pathwise, for **every** $s\le T$,
$$
S_s=F_s(i),
$$
where $F_s(i)$ is the clade of $i$. Indeed singleton sets are nested decreasing, and there is only one clade at time $s$ containing $i$. This rules out sibling switches. Every split on this ancestral path ejects a positive-mass side, so its time and relative loss
$$
p_s=1-\operatorname{mass}(S_s)/\operatorname{mass}(S_{s-})
$$
are observable from the output, including arbitrarily small losses. The left-limit set is the intersection of earlier singleton sets; its mass is the left limit by the tagged description. Conversely every loss arises at such a split.

The choice of $i$ above may use the future, so it cannot be used directly for rates. Instead, for each fixed ordinary label $l$ record the unordered smaller fractions $x$ of splits along $F(l)$. By §2.1 the counting measure of these splits has compensator $ds\,\nu(dx)$ in the full CTCS filtration, also with independent auxiliary randomness. Indeed after any deterministic time the clade containing $l$ evolves afresh, and pushing $dp/p$ through $f$ gives this measure. This conditional expectation identity on time rectangles proves the predictable integral formula on each band $x\ge\delta>0$.

At a time $s>0$ use the selector $I_s=\min S_{s-}$, predictable since the individual singleton indicators have adapted left limits. Count the splits for label $l$ against the indicator $1_{\{I_s=l\}}$, and sum over $l$. The selected label is in the pre-split clade, so at each split this counts exactly its unordered fraction, regardless of which daughter contains the selector afterward. There are no other counts: any label in $S_{s-}$ shares the whole ancestral history before $s$, so if it splits then, the ancestral clade splits. The compensators sum to $ds\,\nu(dx)$ by nonnegativity. On the other hand, §2.2 gives expected counts $ds\,(f_\#\gamma)(dx)$ from the coalescent law. This proves (1).

## 4. A biased ray selected with a fresh seed

Assume (1). We first work on a fresh CTCS for a fixed bounded time interval $[0,T]$. We will select a descending ray using one independent uniform variable and the observed history, so that its relative losses have intensity $ds\,\gamma(dp)$ with the full Poisson law and independent Bernoulli peeling as in §2.2. The normalized discarded subtrees are to be independent fresh CTCS copies conditional on the peeling record, which records all the points and the peeled labels, **not** their internal evolutions.

Write $\gamma=h\gamma_0$. This density exists by (1), since either branch of $f$ is injective and the folded measure is absolutely continuous. For almost every $0<x<1/2$,
$$
(1-x)h(x)+x h(1-x)=1.
\tag{5}
$$
Choose a version satisfying (5) everywhere there. Then
$$
\int |h-1|\,d\gamma_0<\infty,\qquad
\int (h-1)\,d\gamma_0=0.
\tag{6}
$$
Indeed on $p>1/2$ both measures are finite by the dust condition. By (5) the signed difference on the lower half is the negative of its reflection from the upper half, including equality of the absolute integrals.

In the ghost construction of §2.1 change probability by the density
$$
Z_T=\prod_{s\le T}h(p_s).
$$
By (6) the sum of absolute differences from 1 is finite almost surely, and zero factors are allowed. The Poisson product formula gives expectation one and changes the intensity to $ds\,\gamma(dp)$, preserving the conditional peeling and independent discarded subtrees. For example first truncate to $f(p)\ge\delta$, where this is the elementary finite Poisson formula. The products converge in $L^1$ by domination by $\prod(1+|h-1|)$, of finite expectation by (6). Every fixed band has the asserted tilted law.

**Key point:** the marginal law of the ordinary untagged history has not changed. Conditional on the entire ordinary history the original ghost chooses a mass-sampled terminal clade. Look first at the product for the first $k$ splits on its ancestral path with $f(p)\ge\delta$ through $T$, or all such splits if fewer. These splits are locally finite along every clade path by §2.1. Each next eligible pre-split clade is reached by the mass-sampled ghost with its mass probability. Within it, given that it is reached, the two daughters are chosen with their relative masses $1-x,x$. The previous product is constant throughout that pre-split clade. Thus the conditional average change of the product there is zero by (5); the pre-split clades for the same ordinal eligible split are disjoint, and the product stays unchanged on any remaining paths. Induction gives conditional mean one for every $k$. The same integrable domination permits $k\to\infty$, then $\delta\downarrow0$. This proves the key point.

Here is an adapted implementation. For a clade $C$ at time $t$ let
$$
w_t(C)=\operatorname{mass}(C)\prod_{s\le t\text{ along }C} h(p_s(C)),
\tag{7}
$$
where the loss is the fraction going to the side **not** containing $C$. Under the tilted law these are the conditional probabilities of the ghost at $t$ given the whole ordinary history through $T$. To see this, condition on the ghost reaching $C$ and average the future product in its subtree: the same conditional-mean-one argument there applies to a mass-sampled descendant. Equivalently, on each ordinary label path the products are well-defined, and summing terminal weights over descendants of $C$ gives (7). Thus the weights sum to one and refine consistently at every fixed set of times.

Order the clades by their first separation, putting the daughter of larger relative mass to the left. This order is measurable from the observed history, has all descendants of each clade consecutive, and does not use label names. Give the clades successive intervals of lengths $w_t(C)$ in $[0,1]$: the left endpoint is the sum of weights strictly to the left. One independent uniform selects a clade by its interval, consistently at all rational times and $T$; for any additional fixed time the same through-time rule agrees almost surely. The selected ancestral path up to $T$ can also be taken as the ancestry of the selected terminal clade. This yields the right-continuous restriction paths, with output through each fixed $t$ measurable in the input through $t$ and the seed. No local ordering of a dense set of split times was needed. The joint law is exactly the tilted construction, so in particular the desired conditional freedom of the discarded subtrees holds.

Applying this on successive slabs with independent uniforms and using independent additional uniforms for the secondary identifications in §2.2 proves the ray characterization **with auxiliary randomness**, jointly on all finite restrictions. In the case $h=1$ the ray is just the ghost ray. The remaining issue is to obtain the output as a factor of the unmarked history alone.

## 5. Removing every external random bit

### 5.1. A forward step

Use the time slabs $(a,2a]$, $a=2^j$, $j\in\mathbb Z$. Suppose a current clade at $a$ and its ancestry through the preceding slab $(a/2,a]$ are known. In that preceding slab take the peel of largest relative loss $p$ along this ancestry. In the target Poisson law it exists and is unique: there are infinitely many points, finitely many above every positive cutoff, and no ties. Its time $u$ is strictly less than $a$ almost surely. Apply (3) to that discarded side, normalized to unit initial mass, using only its history from birth to $a$ and $\ell=a-u$. Split the binary digits of the resulting uniform into one uniform for (7) on $(a,2a]$ and a countable independent array of uniforms for secondary marking in that slab. Fix any bijective digit allocation in advance, ignoring the null binary ambiguities.

The array can be addressed causally without using label names. Give each point the triple consisting of its slab index $j$, the band $2^{-k-1}<p\le 2^{-k}$ for $k\ge0$, and its chronological ordinal in that band and slab. For a secondary born at a previous point use the uniform addressed by the pair of triples, in the array of the **later** point's slab. Both addresses are known when required, even if the earlier birth lies in the same slab.

To verify this step, temporarily initialize at $a$ via the auxiliary rule of §4 from time zero to $a$. Retain only the peeling record, not the numerical seed used to choose the ray or the internal histories of the discarded subtrees. Conditional on the record the indicated discarded side has fresh normalized CTCS law, independently of the fresh future in the current clade. Consequently (3) gives an independent uniform and the forward step realizes exactly the target Poisson/Bernoulli record and the required independent marking array. In the new slab, the choice uniform and array are independent. Using (7) and retaining the record and array but not the choice uniform leaves the newly discarded subtrees conditionally fresh, by §4. The array gives no extra information about them. Induction therefore proves the desired joint law over arbitrarily many successive slabs. In particular, conditional on the resulting peeling record, the arrays used for secondary marking are independent uniforms, including across slabs. This is independence relative to the retained data, **not** to the full input tree.

### 5.2. Entrance from time zero

There is no first positive slab from which to start. For the deterministic approximation indexed by $N$ start at $a_N=2^{-N}$ in the **largest** clade at that time, using the leftmost in the hierarchy order for ties. Its preceding ancestral history is determined by the ordinary input. Iterate §5.1 forward. Only a record from $a_N$ onward is needed for this approximation. All operations are defined almost surely: for example along every fixed label the preceding-slab Poisson description with intensity $\gamma_0$ guarantees a unique largest peel and a nondegenerate elapsed time. More generally the auxiliary starting law may put zero weight on some clades; on any ill-defined input to a forward rule one can use fixed defaults. To make such choices harmless for causality, (7) at a fixed time can always use sums of preceding weights in the stated order, taking a fixed default if necessary. Only the eventual values, where the consistent rules hold, will matter.

Compare this start on the same input to the auxiliary initialization of §5.1 at $a_N$. The chosen auxiliary mass $M_{a_N}$ satisfies, with $d=\int p\,\gamma(dp)<\infty$,
$$
\mathbb E M_t=e^{-dt}.
$$
If the auxiliary clade has mass greater than $1/2$ it is the deterministic start. The probability of disagreement is therefore at most $2(1-e^{-da_N})\le2da_N$. On agreement the whole previous-slab ancestry coincides and all forward steps coincide. Under the auxiliary rule the chosen clade at $2a_N$ is likewise the largest except with probability at most $4da_N$, by §5.1. Thus except with probability at most $6da_N$ the $N$ and $N-1$ deterministic approximations agree from $2a_N$ onward, **including** the seeds for the next step: their common clade at $2a_N$ determines its whole preceding-slab ancestry. This comparison need not be independent across $N$.

The bounds are summable. By Borel–Cantelli the records and arrays stabilize almost surely on every slab and all subsequent slabs. For each fixed starting slab, comparison with the auxiliary initialization for arbitrarily large $N$ shows that the stabilized record and arrays there and forward have exactly the desired joint law: the comparison error is at most $2da_N$ and the auxiliary restrictions have the same law for all sufficiently large $N$. Taking all starting slabs gives the law on $(0,\infty)$. In particular the primary labels at each time are precisely the labels of the selected clade. There is no initial loss at zero: the mass tends to one as $t\downarrow0$, and by the peeling law each given label is present for all sufficiently small times almost surely (its first hit has rate $d$). Put the whole population in the root at zero.

For precision about measurability on exceptional paths, one may compute approximations only at the dyadic endpoints and at a desired deterministic query time $t$ within a slab. The ancestral paths of the endpoint clades determine all peels in completed slabs, and the ancestry of the selected clade at $t$ determines all peels so far in its slab. Clades, ancestral separations, masses, counts on finite bands, order sums and products in these rules are measurable functions of the countable labeled restriction histories through the query time. When a product, choice or intermediate record fails to be defined, use a fixed failure value for that query and approximation. The comparisons above show that almost surely all sufficiently early starts are consistent on the dyadic endpoints and at all rational query times, and at any further fixed $t$ the same conclusion holds. The resulting history can be taken from the consistent endpoints and their ancestries. Its restriction through $t$ agrees almost surely with the through-$t$ computation, by consistency of the auxiliary rules at each such $t$. This yields causality in the completed filtration. The hierarchy order, amplitudes, chosen seeds and array addresses commute with finite relabelings. Null sets can be united over the countable finite permutations.

Apply the secondary construction of §2.2 to the stabilized record and arrays. Every event peels a positive-mass side and the secondary construction never creates a singleton from it. This proves the claimed ray factor. For $\gamma=\gamma_0$ the marginal ray record is precisely the ghost record, as asserted; this does not assert that the deterministic selected ray is a conditionally independent mass sample given its input.

## 6. No equivariant factor in reverse

A transposition of two labels peeled at the same coalescent point leaves the **entire** coalescent history unchanged: each was a singleton before that point and the two are together forever afterward. Such pairs exist almost surely for the beta$(2,1)$ coalescent, by §2.2. Almost surely no transposition preserves a CTCS history. Indeed for any two specified labels the time they separate is finite almost surely by (2). Immediately after separation they belong to distinct positive-mass clades by §2.1, so a transposition changes the partition. Take a countable union over pairs. Equivariance would preserve every input stabilizer in the output stabilizer, which is impossible. The argument does not require causality.

## 7. The finite comparison

In the beta case let $K_{n,r}$ count peels with exactly $r$ previously unmarked labels from $[n]$. Then $\sum_{r\ge1}K_{n,r}$ has the law of the number of splits to a tagged leaf in CTCS$(n+1)$: it is the spine of the ghost on these $n$ labels. If $X_n$ counts coalescent collisions on $[n]$, the exact pathwise comparison is
$$
X_n=\sum_{r\ge1}K_{n,r}-K_{n,1}+D_n,
$$
where $D_n$ counts visible collisions involving at most one previously unmarked label. This last primary/secondary decomposition belongs to the extended-coalescent framework cited above. What the factor adds is that the entire construction lives on the unmarked CTCS history itself, with a precise criterion for which coalescent laws can be represented by one evolving clade.

A [companion](DICHOTOMY.md) extends the criterion to conservative homogeneous binary fragmentations, including the additional obstructions from finite split intensity and equal-mass splits.
