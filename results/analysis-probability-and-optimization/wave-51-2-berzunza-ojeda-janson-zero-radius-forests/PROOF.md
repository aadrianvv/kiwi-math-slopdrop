> **ID:** `Wave 51.2` · **Category:** Result on Externally Posed Problem
> **Field:** Analysis, probability and optimization · **Source Year:** 2020
> **Target / Source:** [Berzunza Ojeda–Janson (2020/2021), Problem 3.4 (arXiv:2009.00572)](https://arxiv.org/abs/2009.00572)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Source corrected to arXiv:2009.00572 / CPC Problem 3.4 (fixing earlier mangled ID). Credits Janson’s type-III empirical leaf law; retained scope is the conditional singleton law and forest consequence.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-51-2.md)

---

# The zero-radius forest theorem and an exact singleton law

## Setup, notation and the source problem

*Weights and forests* (Berzunza Ojeda–Janson, arXiv:2009.00572v2 §§3.1, 3.4; CPC 31 (2022) 368–410). A weight sequence is $`\varphi=(\varphi_k)_{k\ge0}`$ with $`\varphi_k\ge0`$, $`\varphi_0>0`$ and $`\varphi_k>0`$ for some $`k\ge2`$; its generating function is $`\Phi(z)=\sum_k\varphi_kz^k`$. A plane forest with $`m`$ trees is an ordered $`m`$-tuple $`(T_1,\dots,T_m)`$ of ordered rooted trees; its size is $`n=|T_1|+\dots+|T_m|`$ and its weight is $`\prod_v\varphi_{d^+(v)}`$, the product over all vertices of the weight of the outdegree. The random simply generated forest $`\mathcal T^{\varphi}_{n,m}`$ is a forest with $`m`$ trees and size $`n`$ chosen with probability proportional to its weight; only sizes $`n`$ whose partition function $`Z(n,m)=\sum\text{weights}`$ is positive are considered. Write $`|\mathcal T_{n,m;(1)}|\ge\dots\ge|\mathcal T_{n,m;(m)}|`$ for the tree sizes in decreasing order.

*Source problem.* Lemma 3.1 of the source states that for fixed $`m`$ and a conditioned Galton–Watson forest, $`|\mathcal T_{n,m;(1)}|=n-O_p(1)`$ and $`|\mathcal T_{n,m;(i)}|=O_p(1)`$ for $`i=2,\dots,m`$; this covers simply generated forests whose $`\Phi`$ has positive radius of convergence. Problem 3.4 reads: "We conjecture that Lemma 3.1 holds for simply generated forests also in the case when the generating function has radius of convergence 0, but we leave this as an open problem." (The same open question is repeated after Lemma 7.3 for the two-tree forest $`\mathcal T_{n,2}^{\varphi}`$ of §7.)

*Notation used below.* $`n_j`$ is the number of vertices of outdegree $`j`$ in the forest, $`N_0=n_0`$ the number of leaves, $`S`$ the number of singleton trees (trees with one vertex), and $`(a)_k=a(a-1)\cdots(a-k+1)`$ the falling factorial.

## Theorem

**Theorem.** [Berzunza Ojeda–Janson, Problem 3.4](https://doi.org/10.1017/S0963548321000304) has a positive answer. For any nonnegative simply generated weight sequence $`\varphi=(\varphi_j)`$ with $`\varphi_0>0`$ and radius of convergence zero, any fixed number $`m`$ of ordered rooted plane trees, conditioned to have total size n, consists with probability tending to one of one tree on $`n-m+1`$ vertices and $`m-1`$ singleton trees. Limits are along sizes with positive partition function. This strengthens the requested tightness of the small trees.

More generally, for any allowed n>m and conditional on any particular outdegree counts with $`N_0`$ leaves, the number of singleton components has exactly the hypergeometric law for $`m-1`$ draws from $`n-1`$ objects, $`N_0`$ of them marked. Neither radius zero nor fixed m is required for this finite formula. If n=m there are m singleton components deterministically.

## Exact law at fixed outdegree counts

Let $`n_j`$ be the number of degree-j vertices. Always $`\sum_j n_j=n`$ and $`\sum_j j n_j=n-m`$. Conditionally on the degree counts, the weight of each forest is the same. The standard cycle lemma for preorder outdegree sequences gives the number of forests

```math
\frac{m}{n}\frac{n!}{\prod_j n_j!}.
```

Indeed, read the entries as outdegrees, starting with m open tree slots and updating the slot count by $`d_i-1`$ at each read; the good sequences maintain positive slot count strictly before n and end at zero. Of the n indexed rotations of any sequence with those counts, exactly m are good, counting multiplicities even for a periodic sequence. Hence the formula by double counting. In particular every nonnegative sequence of counts satisfying the two totals is realizable.

Prescribe a set of k ordered component indices to be singletons (k<m). Removing them is a bijection with forests with n−k vertices, m−k components and $`n_0-k`$ leaves; if there are not enough leaves the count is zero. By the cycle-lemma count the conditional probability that $`k`$ prescribed components are singletons is therefore

```math
\frac{\frac{m-k}{n-k}\,\frac{(n-k)!}{(n_0-k)!\prod_{j\ge1}n_j!}}{\frac mn\,\frac{n!}{\prod_{j\ge0}n_j!}}
=\frac{m-k}{m}\cdot\frac{n}{n-k}\cdot\frac{(n_0)_k}{(n)_k}
=\frac{m-k}{m}\cdot\frac{(n_0)_k}{(n-1)_k},
```

which depends only on $`k`$. For S the number of singletons, summing over the $`\binom mk`$ prescribed subsets gives

```math
\mathbb E\!\left[\binom{S}{k}\ \middle|\ (n_j)\right]
=\binom mk\frac{m-k}{m}\frac{(n_0)_k}{(n-1)_k}
=\binom{m-1}k\frac{(n_0)_k}{(n-1)_k}.
```

Both laws have support in 0,...,m−1, so their binomial moments determine them. The right side is the factorial-moment formula for sampling without replacement, proving the law. In particular the conditional probability of exactly one nonsingleton is

```math
\frac{\binom{n_0}{m-1}}{\binom{n-1}{m-1}}.
```

## Radius zero forces a vanishing fraction of nonleaves

An elementary argument gives the needed limit in this precise forest setting. Normalize $`\varphi_0=1`$ without changing the model. Fix j≥1 with $`\varphi_j>0`$ and fix ε>0. Because $`\limsup_{d\to\infty}\varphi_d^{1/d}=\infty`$, choose a fixed $`d>j`$ with

```math
\frac j d\log\varphi_d-\log\varphi_j>\frac{2\log 4+2}{\varepsilon}.
```

For a forest with $`n_j\ge \varepsilon n`$, replace $`d\lfloor n_j/d\rfloor`$ occurrences of degree j in its multiset of degrees, in batches of d, by j occurrences of degree d and d−j occurrences of degree zero per batch. This preserves both totals, so the resulting counts occur for at least one plane forest. For $`n\ge 2d/\varepsilon`$ the replacement changes at least $`\varepsilon n/2`$ entries, and the weight increases by a factor at least $`4^n e^n`$. (In detail: there are $`\lfloor n_j/d\rfloor\ge \varepsilon n/d-1\ge\varepsilon n/(2d)`$ batches; each multiplies the weight by $`\varphi_d^{\,j}\varphi_0^{\,d-j}/\varphi_j^{\,d}=\exp\bigl(d[\tfrac jd\log\varphi_d-\log\varphi_j]\bigr)>\exp\bigl(d(2\log4+2)/\varepsilon\bigr)`$, so the total factor exceeds $`\exp(n(\log 4+1))=4^ne^n`$.) Thus every original forest in this bad event had weight at most $`4^{-n}e^{-n}`$ times the total partition function, since the replacement forest occurs in that partition function. There are fewer than $`4^n`$ ordered plane forests on n vertices with any given m (inject into nonnegative integer sequences summing to n−m by preorder). Consequently $`P(n_j\ge \varepsilon n)\le e^{-n}`$ eventually. If $`\varphi_j=0`$ the bad event is empty.

For each fixed K this gives $`\sum_{j=1}^K n_j/n\to0`$ in probability, whereas $`\sum_{j>K} n_j\le(n-m)/(K+1)`$. Hence $`n_0/n\to1`$, even without requiring m fixed. For fixed m the displayed hypergeometric probability converges in probability to one and is bounded, so its expectation converges to one. The largest component then has exactly n−m+1 vertices. The authors' two-branch construction in §7 likewise has its smaller branch a singleton with high probability in the zero-radius setting (it is the forest $`\mathcal T^{\varphi}_{n,2}`$ with $`\varphi`$ given by (6.2) of the source, so the case $`m=2`$ applies whenever that $`\varphi`$ has radius of convergence zero).

## Prior work and what is new

Berzunza Ojeda–Janson prove positive-radius tightness and explicitly leave Problem 3.4 open in zero radius. Janson's 2012 survey (*Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*) already gives the type-III empirical degree/leaf concentration for single trees and closely related allocation models; no novelty is claimed for leaf concentration by itself or for the cycle lemma. The point here is the exact conversion from a degree histogram to component singleton counts, with an elementary concentration proof covering arbitrary allowable forest sizes and possible gaps in weight support. Targeted searches by DOI, authors, exact problem number, singleton/hypergeometric keywords, and the public proof repository did not find an earlier solution at this scope. The original published proof's claimed positive-radius law is not being re-scored.

Precise credits (verification campaign, 2026-12):
- *Source.* G. Berzunza Ojeda and S. Janson, *The distance profile of rooted and unrooted simply generated trees*, arXiv:2009.00572v2; Combin. Probab. Comput. 31 (2022) 368–410. Lemma 3.1 (positive radius) and Problem 3.4 (radius zero, open); the same question for two trees after Lemma 7.3.
- *Cycle lemma.* The count $`\frac mn\frac{n!}{\prod_j n_j!}`$ of plane forests with a given outdegree histogram is the classical cycle lemma (Dvoretzky–Motzkin 1947; Raney 1960); in the form used here (a sequence in $`\{-1,0,1,\dots\}`$ with sum $`-r`$ has exactly $`r`$ good cyclic shifts, counted with multiplicity) it is Lemma 14.3 of Janson's survey cited next, with references there to Takács, Wendel and Pitman.
- *Leaf concentration.* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and condensation*, Probab. Surveys 9 (2012) 103–252 (arXiv:1112.0510). Theorem 7.11(ii) gives $`N_0/n\to1`$ in probability for a single simply generated tree when $`\rho=0`$ (case III). For forests it follows from Theorem 10.4 (balls in boxes; case $`\rho=0`$ proved in §13): by the cycle-lemma count the outdegree histogram of $`\mathcal T^{\varphi}_{n,m}`$ has exactly the law of the box-occupancy histogram $`(N_k(B_{n-m,n}))_k`$ of $`n-m`$ balls in $`n`$ boxes with weights $`\varphi`$, since both are proportional to $`\frac{n!}{\prod_j n_j!}\prod_j\varphi_j^{n_j}`$; with $`(n-m)/n\to\lambda=1`$, $`\nu=\rho=0`$ and $`\tau=0`$, (10.13)–(10.15) give $`\pi_0=1`$ and $`N_0/n\to1`$. The elementary concentration argument above is therefore an alternative, self-contained proof of a known fact.
- *What is new here.* The exact conditional hypergeometric law of the number of singleton trees given the outdegree histogram (no earlier occurrence found), and the resulting positive answer to Problem 3.4 in the stronger form "all $`m-1`$ small trees are singletons w.h.p.". Given Janson's Theorem 10.4, the answer to Problem 3.4 is a short corollary; no earlier statement of that corollary was found (searches listed in the verification report).

## Reproducibility

The proof is pure mathematics; no computation is used in it. The bundled check is **SANITY-ONLY** (added in the 2026-12 verification campaign): [`checks/check-forest-singleton-law.py`](checks/check-forest-singleton-law.py) enumerates every ordered plane forest with $`n\le12`$ vertices and $`m\le n`$ trees, groups them by outdegree histogram, and verifies with exact rationals both the cycle-lemma count and the conditional hypergeometric law of the number of singleton trees (2421 point probabilities); it then prints, for the radius-zero weights $`\varphi_k=k!`$, the exact values of $`P(S=m-1)`$ for $`m=2,3,4`$ and $`n=10,20,40,80`$ (illustration only, nothing asserted).

```bash
python3 checks/check-forest-singleton-law.py        # Python 3 standard library, about 2 s
```

Expected first line of output: `Part 1: n<=12: 618 (n,m,histogram) classes, 2421 point probabilities, 0 mismatches`. An optional argument raises the bound (`14` takes about 15 s: 5219 point probabilities, 0 mismatches).

## Lean ranked closure

[`wave51_2_ranked_closure`](../../../formalization/KiwiLean/Wave51_2Closure.lean)
proves both ranked obligations: the exact histogram-conditional hypergeometric
singleton law for every admissible finite histogram, and the stronger zero-radius
limit for actual recursive plane forests. For every fixed positive `m` and sizes
tending to infinity through positive-partition-function values, the probability of
exactly `m−1` singleton components and one component of size `n−m+1` tends to one.
This is the source's admissible-size scope, not an additional hidden restriction.

From `formalization/`, run `./replays/check-wave51-2-cold.sh`. The strict 16-module
cold replay passed with source hashes, warnings as errors, `--error=hasSorry`, and
15 axiom reports using only `propext`, `Classical.choice`, and `Quot.sound`. See
[the scope and verification record](../../../formalization/WAVE51-2-FOREST-SCOPE.md).
