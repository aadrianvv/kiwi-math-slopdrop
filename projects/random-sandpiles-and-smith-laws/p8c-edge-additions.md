# Exactly how many edge additions decorrelate a sandpile group?

Research proposal, 12 December 2026. Use the complete graph clock process, time $\tau$ of disappearance of isolated vertices, pencils and laws of [the joint Smith theorem](p8b-smith-laws.md). Observe the graph at $\tau$ and after exactly $m_1,m_1+m_2,\ldots,m_1+\cdots+m_r$ additional edges in clock order. The gaps are deterministic. If the graph runs out of edges keep it complete.

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r004.md)

**Theorem.** Suppose $r$ is fixed, $\sum m_j=o(n^2)$ and $\min m_j\to\infty$. At each observation take a fixed list of primary cokernels as in the joint Smith theorem. The restrictions on residues apply **within** an observation only. The joint law of all these groups and $\tau$ has total variation distance $o(1)$ from the product of the stated individual group laws and the true law of $\tau$. The same holds starting at the first connected time.

In particular the same prime and the same matrix may be tested repeatedly. There is no lower bound on the rate of divergence. The result concerns the unconditional joint distribution, without revealing the initial graph.

**Fixed gap.** For the sandpile group at one prime $p$, no fixed gap $m\ge0$ gives independence. Write $Z_j$ for the number of homomorphisms to $\mathbb F_p$ from the sandpile module after $j$ further edges. Conditional on $n\tau-\log n$ belonging to any fixed nondegenerate bounded interval,
$$
 \mathbb E Z_0,\ \mathbb E Z_m\ \longrightarrow 2,\qquad
 \mathbb E Z_0 Z_m\longrightarrow 4+2(p-1)p^{-m}.                    \qquad(1)
$$
This moment assertion uses the isolate stopping time. The obstruction to product convergence transfers to the connectivity stopping time by coupling.

## 1. Randomize the future first

As in the proof of the joint Smith theorem, fix $t=(\log n+c)/n$ for $c$ in a compact interval and a last edge $vu$, with $v$ isolated immediately before it rings. For now omit the case when $u$ is also isolated. The old graph on the $n-1$ core vertices is Bernoulli of density $t$ conditioned to have no isolates. The future edges form a uniform ordered sample from the missing pairs, excluding $vu$. Put
$$
 N=\binom n2-1,\qquad N_0=\binom{n-1}2,\qquad M=\sum m_j .
$$

Use the following substitute experiment. Choose the ordered future list uniformly without replacement from the $N$ pairs other than $vu$. Let $B$ be the number of core pairs on this list. The host consists of the $N_0-B$ unused core pairs. Sample it independently at density
$$
 q=tN_0/(N_0-B),
$$
conditioning on no isolates in the core. Then attach the leaf and use the scheduled updates.

To justify substitution, initially drop the no-isolates condition in both experiments. Write $k$ for the initial core edge count. Given $k$ and the pattern of positions occupied by pairs incident to $v$ in the list, both experiments are uniform on the same configurations by permutation symmetry of core pairs and of pairs incident to $v$. In the substitute experiment, conditionally on the pattern, $k$ is binomial with parameters $N_0-B,q$. This is within $o(1)$ in total variation of the original binomial with parameters $N_0,t$, uniformly in $B$. Both means are $N_0t$, the variance ratio tends to one and both variances diverge. This follows directly by Stirling's formula on each fixed number of standard deviations from the mean and Chebyshev outside.

In the original experiment conditional on $k\le2N_0t$, the pattern also has distance $o(1)$ from the uniform-list pattern. Expose which of the $n-2$ available pairs at $v$ occur in the sample, then place the selected pairs uniformly within it. After $j$ inclusion tests, with $a$ successes, the two next probabilities are $(M-a)/(N-k-j)$ and $(M-a)/(N-j)$. Both vanish together or have ratio $1+O(t)$ and are bounded away from one. The relative entropy per test is $O(t^2)$ by the chi-square bound. The chain rule and Pinsker give distance $O(\sqrt n\,t)=o(1)$. The upper tail for $k$ is negligible. This proves the unconditioned comparison.

With probability $1-o(1)$ on the uniform list, all deleted core degrees differ from $(n-2)B/N_0$ by at most $\sqrt n\log n$, by hypergeometric concentration conditional on $B$. Call these lists regular. On each such host the minimum degree is $(1-o(1))n$ and for every host degree $d_w$,
$$
 \pi_w=(1-q)^{d_w}=(e^{-c}+o(1))/n.
$$
Thus the core has no isolates with probability $\exp(-e^{-c})+o(1)$ uniformly, by the factorial moment calculation in [the window proof](p8a-connectivity-window.md). We may discard irregular lists and condition separately for each regular list, at cost $o(1)$ in total variation. This completes the justification. In the rest of the proof we work on regular lists.

## 2. Removing defects in the presence of the update phases

Use the joint Smith proof's product label space $T$, including **all** observations as coordinates. Put $h^2=|T|$ and let $h_L$ be the product of the Laplacian target orders. The initial core edge phase $F$ sums over all coordinates. For the $j$th update block use $F_j$, the same sum restricted to coordinates at observations $j,\ldots,r$, numbering from zero. Let $x_v$ be the new leaf label. In the normalized Fourier sum on the core the multiplier is
$$
 V(x)=\prod_{w\ne v} e(-Q_b(x_w))
 \frac1h\sum_{x_v\in T} e\left(-Q_b(x_v)+F(x_v,x_u)
     +\sum_{j=1}^r\sum_{ab\text{ in block }j} F_j(x_a,x_b)\right).   \qquad(2)
$$
It is bounded by $h$. Write $Z$ for the product of all the Hom counts. We claim, uniformly over regular lists,
$$
 \mathbb E[Z\mid J=0]=\frac1{h_L}\sum_C \mathbb E_{C} V+o(1),         \qquad(3)
$$
where $J$ counts initial core isolates, $C$ ranges over the compatible cosets of size $h$ for $F$ in §3 of the joint Smith proof, and the core labels under $\mathbb E_C$ are independent uniform on $C$. We impose no vertex phase condition on $C$ at this stage. Distinct pairs of residues are unnecessary here.

Here are details of the cancellation. Apply Bonferroni to the nonnegative $Z$ before Fourier inversion. At order $a$ force a set $I$ of $a$ core isolates. Its probability is $(1+o(1))\prod_{w\in I}\pi_w$ for fixed $a$, and the remaining core has the same degree estimates. Sum the labels on $I$ freely with normalization $h^{-a}$. On the remaining vertices the concentration and large-exception estimates in [§§3–4](p8b-smith-laws.md#3-large-compatible-sets) use only absolute values, so still apply with (2) and with the $a$ labels fixed. The factor $h^a$ from their normalized sum is harmless at fixed $a$.

For a fixed set $S$ of $s$ exceptional vertices outside $I$, their labels outside $C$, and the remaining labels independent uniform on $C$, the product of all remaining core edge factors equals
$$
 \left(\prod_{w\in S}\pi_w\right)(1+o_{L^1}(1))
$$
for fixed $a,s$. Indeed, expand the logarithm. The internal exceptional edges and removal of $I$ cost $O(q(s+a)^2)$, and the quadratic error costs $O(nq^2s)$. The remaining random part is $q$ times a sum of independent centered complex variables of modulus at most $s$, one per ordinary vertex, by (2) of the joint Smith proof. Its second moment is $O(nq^2s^2)=o(1)$ and the exponential of twice its real part has bounded expectation by the bounded-variable exponential inequality. This proves the asserted relative $L^1$ estimate and permits the arbitrary bounded factor (2). For $s\le n/\log^4 n$ the same expansion bounds the absolute expectation of the product by
$$
 \prod_{w\in S}\pi_w\ \exp(O(q(s+a)^2+nq^2s^2)).
$$
The tails in $s$ are therefore bounded by exponential series tails, as in the window proof.

Now integrate all core labels using the following measures on each label space. Let $P$ be uniform on $C$, and let $D$ give mass $1/h$ to every point outside $C$ and zero to $C$. The order-$a$ calculation has measure $\pi_w(P+D)$ for each forced isolate, $\pi_w D$ for an unforced exception and $P$ elsewhere. Apply these measures to $V$ and multiply by $1/h_L$. All errors tend to zero for fixed Bonferroni order, by first truncating $s$ and then taking the limit. The resulting signed expansion over $I,S$ is absolutely summable uniformly in $n$, with total at sizes $a,s$ bounded up to a fixed factor by
$$
 (h\sum\pi_w)^a((h-1)\sum\pi_w)^s/(a!s!).
$$
Hence both even and odd bounds approach the same full expansion as the truncation order grows. At every vertex the signed measure is exactly
$$
 P+\pi_w D-\pi_w(P+D)=(1-\pi_w)P .
$$
The product of scalar factors is $\exp(-e^{-c})+o(1)$. Division by the no-isolates probability gives (3).

## 3. Averaging the update blocks

In (3) the approximating term is bounded, so we may now average it over the original uniform lists, dropping regularity. Suppose for a given $C$ some $F_j$ is nonconstant on $C\times C$. With probability tending to one the core labels have frequencies within $o(1)$ of uniform on $C$. Thus among core pairs two distinct phases of $F_j$ each have positive limiting frequency. This uses all ordered label pairs, including equal labels, and symmetry of the phase.

Sample the other blocks first. For block $j$ draw $2m_j$ remaining edges without replacement in random order, pair them consecutively, and choose one from each pair by independent fair coins. This samples the required block. Condition on the leaf label too. For a pair of edges of the two indicated phases the modulus of the coin average is bounded by a constant strictly below one. At each pair, given all previous draws, the probability of this event is bounded below by a positive constant since $M=o(n^2)$. Iterated expectation of the product of the moduli gives an exponentially small bound in $m_j$. This eliminates the coset when $m_j\to\infty$.

Otherwise all tail phases are constant on $C\times C$. Write $C=z+U$. Double differencing a tail phase gives $B(P_jU,U)=0$ where $P_j$ projects onto its coordinates. Thus $P_jU\subset U$. Taking successive differences shows that $C$ is a product over observations. Each factor is self-orthogonal in its coordinates and the single-observation edge phase is constant on its square.

If $Q_b$ is nonconstant on $C$, the vertex average has modulus $\rho<1$. Conditional on a list and the leaf label, the update phases between core vertices are constant. All but $o(n)$ core vertices avoid the leaf and its original neighbor role with high probability, since the expected number of future pairs at the leaf is $O(M/n)=o(n)$. Averaging these untouched vertex phases gives a bound $\rho^{n-o(n)}$. Thus $Q_b$ must be constant, hence constant on each observation factor.

The splitting calculation of [§3 of the joint Smith proof](p8b-smith-laws.md#3-large-compatible-sets) now applies within each observation. It uses only constancy of the edge phase and $Q_b$ to obtain its equation (3), by subtraction. The residue conditions then show that each single-observation phase and $Q_b$ actually vanish. Conversely all products of the contributing single-observation cosets work.

On these products (2) has mean one. For $x_v\in C$ every phase vanishes. For $x_v\notin C$, averaging over $x_u$ kills the term by the character identity in the joint Smith proof, since $vu$ cannot occur again. Consequently (3) gives precisely the product of the single-coordinate Hom moments after list averaging. The argument applies to every tuple of targets, and the substitute experiment is the same for every such tuple. The determinacy and tilting proof in [§5](p8b-smith-laws.md#5-determinacy-and-the-stopping-time) gives joint total variation convergence in that experiment, hence also for the true process. The comparison and limits hold along every bounded sequence of $c$ and every ordered pair $v,u$. The double-isolate case has conditional probability $O(1/n)$ on compact windows and the clock is tight after centering and rescaling. Integrating as in the joint Smith proof proves the theorem.

## 4. A fixed number of updates

For (1), use two copies of the Laplacian with targets $\mathbb F_p$, one at each observation. Here $Q_b=0$. Each compatible coset has direction given by the full character lift of an alternating form on a subspace $K\le\mathbb F_p^2$, and each direction has $p^2=h_L$ translations. The leaf average still gives one after averaging the core labels when the $m$ new edges have distinct endpoints avoiding $u,v$, an event of probability $1-o(1)$. Each update then contributes independently the average of $e(Q_2(w))$ over uniform $w\in U$, since the endpoint difference is uniform on the direction and $Q_2$ denotes the second component.

There are four split directions from the coordinate subspaces with zero form, each with average one. The other $p-1$ lines have both coordinates active, and their annihilators do too. The second coordinate of the vector and that of the character are independent uniform scalars. For the full plane with any of its $p-1$ nonzero alternating forms the character's second scalar is a nonzero multiple of the vector's first, again giving independence. In both cases the average is $p^{-2}\sum_{a,b} e(ab/p)=1/p$. This gives the mixed moment in (1). For a single target at either time the two directions each contribute one.

Finally these particular moments transfer from the substitute to the true experiment. Adding an edge is a rank-one update modulo $p$, so $Z_m\le p^m Z_0$ by nullity, using $Z_0=p^{\mathrm{nullity}(D-A)-1}$. All fixed moments of $Z_0$ are bounded uniformly on the compact window by the single-time Hom argument applied to powers of $\mathbb F_p$, also on the regular hosts of the substitute. In the double-isolate case the last edge forms a separate $K_2$ and the remaining core is conditioned on no isolates, adding just one free sandpile coordinate. These bounds imply uniform integrability, so the total variation comparison suffices.
For unconditional nonindependence, the same rank bound gives $|\log_p Z_m-\log_p Z_0|\le m$ deterministically. Each marginal has the original limit. Indeed, for the later observation alone and arbitrary target, the only update phase is the full compatible phase so the same coset proof applies. Independent limiting laws put positive probability on the trivial group paired with $\mathbb F_p^{m+1}$, since both admit perfect symmetric pairings. Their log counts differ by $m+1$, an impossibility.

The [finite check](supporting/algebranew/check_hitting.py) also enumerates the split and nonsplit directions at two and three and checks their second-coordinate phase distributions.

## Prior work and what is new

*Added by the verification campaign (December 2026).*

- The starting point is the joint Smith theorem of this project ([P8b](p8b-smith-laws.md)), with its Fourier and isotropic-coset framework from [Jung, Lee and Yu, arXiv:2603.12879](https://arxiv.org/abs/2603.12879) and the determinacy results of [Wood, arXiv:1402.5149](https://arxiv.org/abs/1402.5149) cited there.
- The closest known result is the analogous dichotomy for Haar-random non-symmetric $p$-adic matrices: [J. Lee, "Joint distribution of the cokernels of random $p$-adic matrices", arXiv:2201.09572](https://arxiv.org/abs/2201.09572), Theorem 1.3 (= Theorem 4.1) shows that $\mathrm{cok}(A)$ and $\mathrm{cok}(A+B_n)$ become independent when $n-\log_p n-r_p(\mathrm{cok}\,B_n)\to\infty$ (the rank of $B_n$ modulo $p$ minus $\log_p n$ diverges), and Lemma 4.4 shows that independence fails when the rank of $B_n$ modulo $p$ stays bounded. Here the perturbation is a random rank-$m$ update by $m$ edges of a sparse graph Laplacian (and other pencils), the base matrix is not Haar, and any diverging $m$ suffices.
- Markov-chain views of cokernels under bordering or conditioning on submatrices are in [Lvov, arXiv:2408.06492](https://arxiv.org/abs/2408.06492) and [Lvov, arXiv:2609.10894](https://arxiv.org/abs/2609.10894); joint laws along matrix products are in [Nguyen and Van Peski, arXiv:2209.14957](https://arxiv.org/abs/2209.14957). None treats a random graph process.
- **New here:** joint asymptotic independence of the cokernels at the hitting time and after any diverging deterministic numbers of further edges (horizon $o(n^2)$), and the explicit fixed-gap mixed moment (1) showing that a bounded gap never decorrelates. No earlier statement of either was found (searches recorded in the review report); this is a negative search result, not a priority claim.

## Reproducibility

The proof uses no computation. [`supporting/algebranew/check_hitting.py`](supporting/algebranew/check_hitting.py) (sanity only) enumerates, at $p=2,3$, the $2p+2$ directions of §4 and asserts that four have trivial second-coordinate phase and $2(p-1)$ have the phase distribution of a product of two independent uniform scalars, i.e. average $1/p$. Run `python3 projects/random-sandpiles-and-smith-laws/supporting/algebranew/check_hitting.py` from the repository root (Python 3, standard library only); it exits 0 in under a second, printing `F_2: 60 cosets tested for each of 6 pencils` and `F_3: 72 cosets tested for each of 36 pencils`.

## Scope of the search

The [stopping-time references](p8b-smith-laws.md#prior-work-and-what-is-new) cover the starting point. Searches for sandpile groups and cokernels in random graph processes on arXiv, GitHub repository readmes and DataCite did not locate the exact-update theorem or the fixed-gap formula. Some indexing services rejected or throttled queries. We make no priority guarantee. The result gives no uniform rate as the number of observations grows.
