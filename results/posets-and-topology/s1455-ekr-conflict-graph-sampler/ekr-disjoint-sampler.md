# An exact disjoint sampler for weighted uniform set systems

Let the label set be finite. For $1\le j\le m$ let $\mu_j$ be a distribution on $r_j$-element sets, with zeros allowed. Put $D=\sum_j r_j$ and take $d\ge D$. Suppose for each $j$ and every $(r_j-1)$-set $B$ and $i\notin B$ that
$$
(d-r_j+1)\mu_j(B+i)\ \le\ \sum_{a\notin B}\mu_j(B+a).
\tag{1}
$$
This requirement is vacuous at rank zero. Distributions need not share their positive labels.

**Theorem.** There is an explicit recursive sampler producing pairwise disjoint sets $X_1,\ldots,X_m$ with $X_j\sim\mu_j$. It runs in expected polynomial bit complexity on explicitly listed rational weights (use $d=D$ for the algorithm). If $d>D$, it can place positive mass on every supported disjoint tuple simultaneously. More precisely, for $D\ge1$ and every disjoint tuple $(A_j)$,
$$
\Pr[\forall j,\ X_j=A_j]\ \ge\
\frac{(d-D)^D}{(d-1)(d-2)\cdots(d-D)}\prod_j\mu_j(A_j).
\tag{2}
$$

For the uniform measure on a nonempty uniform hypergraph, (1) is the condition that each positive codegree at level $r_j-1$ is at least $d-r_j+1$. In particular it holds for uniform rank-$r_j$ faces of **any** hereditary family with minimum facet size at least $d$: every positive shadow lies in a facet of at least that size. The hosts may be completely unrelated. For at least two positive ranks the common size threshold $D$ is sharp for this guarantee: on the same simplex on $D-1$ labels each level exists but the disjoint tuple does not.

## 1. Sampling

Zero ranks need no choices. If there is at most one positive rank, sample it directly. Otherwise let
$$
p_{ij}=\Pr_{A\sim\mu_j}(i\in A),\qquad s_i=\sum_j p_{ij}.
$$
Summing (1) over $B$ avoiding $i$ and subtracting the terms $B+i$ gives
$(d-r_j)p_{ij}\le r_j(1-p_{ij})$, since each avoiding set is counted $r_j$ times. Thus $p_{ij}\le r_j/d<1$, $s_i\le1$.

We pick one label $i$ and declare the unique host $j$ to receive it. In this host condition on containing $i$ and remove $i$; in all other hosts condition on avoiding $i$. Recurse on the new hosts, with $D$ and $d$ both reduced by one, then restore $i$ in host $j$. For any choice with $p_{ij}>0$, these conditioned laws exist and satisfy (1) at the new parameters. For the receiving host the coefficient does not change and one applies (1) with $i$ adjoined to the smaller shadow. In an avoiding host of rank $r$, deletion removes from a shadow sum $M$ at most $M/(d-r+1)$, by (1) for the removed term. The remaining sum therefore dominates $(d-r)$ times each surviving summand. Renormalization preserves the inequalities.

If $s_i=1$ for some $i$, take any such label, giving it to $j$ with probability $p_{ij}$. Each host then gets its own conditional law mixed in its original proportions. Otherwise define
$$
L_i=\frac{\sum_j p_{ij}(1-p_{ij})}{1-s_i},\qquad
\lambda_{ij}=p_{ij}(L_i+1-p_{ij}).
$$
The row sum of $\lambda$ is $L_i$. Take $(i,j)$ with probability $\lambda_{ij}/Z$, where $Z=\sum_i L_i>0$.

To check the marginals, assume inductively that the recursive call samples its prescribed laws. For a fixed host $h$ and supported face $A$, the multiplier of its probability is
$$
\frac1Z\left[
\sum_{i\in A}(L_i+1-p_{ih})
+
\sum_{i\notin A}(L_i-p_{ih})\right]=1.
$$
Indeed, the first sum uses $\lambda_{ih}/p_{ih}$, and the second uses
$\sum_{j\ne h}\lambda_{ij}/(1-p_{ih})=L_i-p_{ih}$. The final cancellation is $|A|=\sum_i p_{ih}$. This proves the claimed coupling.

For explicit rational input, every current law is the original law restricted to the surviving faces and renormalized, with forced labels erased. Recompute from the original weights so no nested denominators accumulate. Each step uses polynomially many rational operations of polynomial bit length: one may first clear denominators in each input list, then form the displayed sums, products and divisions with at most polynomially many factors. Clearing denominators of the resulting choices and drawing a uniform integer by binary rejection uses fewer than two trials in expectation (or one for a power of two). There are at most $D$ steps. The procedure does not sample a uniform law on all disjoint tuples; the specified marginals are uniform when the inputs are.

## 2. Positive mass above threshold

Assume $d>D$ and put $a=d-D>0$. At an intermediate stage with remaining total rank $R$, the parameter in (1) is $a+R$. Then $s_i\le R/(a+R)$, and
$$
p_{ij}\le L_i,\qquad
L_i\le\frac{s_i(1-s_i/R)}{1-s_i}
\le s_i\,\frac{a+R-1}{a}.
$$
The first bound uses $1-p_{ij}\ge1-s_i$; the second uses Cauchy–Schwarz and at most $R$ active hosts; the last uses monotonicity of $(1-s/R)/(1-s)$. Hence $Z\le R(a+R-1)/a$. For the positive-mass assertion use the displayed lottery even when only one positive rank remains (it is valid there because $s_i<1$). The chance of picking $(i,j)$ is at least
$$
\frac{a}{R(a+R-1)}\ p_{ij}
\ \ge\
\frac{a}{R(a+R-1)}\ p_{ij}\prod_{h\ne j}(1-p_{ih}).
$$
Given a target disjoint tuple in the supports, follow any one order of its $D$ labels with their prescribed recipients. The products of the factors $p_{ij}\prod_{h\ne j}(1-p_{ih})$ telescope to the product of the original target masses: in each host they are successive conditional probabilities of the required presence and absence events, and the prescribed positive labels exhaust its rank. The $D!$ orders are disjoint paths. Summing their lower bounds proves (2).

## 3. Sharp consequences

Let $\mathcal F_j$ be pairwise cross-intersecting families in the respective supports: whenever $j\ne k$, each member of $\mathcal F_j$ meets each member of $\mathcal F_k$. Then
$$
\sum_j\mu_j(\mathcal F_j)\le1,
\tag{3}
$$
since a disjoint sample can hit at most one. More generally, if no subcollection of $b$ of the families admits a disjoint selection, the sum in (3) is at most $b-1$. For a fixed subcollection with no disjoint selection this conclusion instead applies to the partial sum over that subcollection. With two hosts the normalized sum bound for all cross pairs is equivalent to the coupling: take the second family to be the complement of the disjoint neighborhood of the first, obtaining exactly fractional Hall. For two copies of the same uniform host this also gives a permutation pairing every face to a disjoint face by ordinary bipartite Hall.

When $d>D$ equality in (3) forces exactly one family to be the whole of its support and all others empty. More generally, if $\sum_j f_j(A_j)$ is constant on all supported disjoint tuples, then every $f_j$ is constant on its support. To see the latter, induct on $D$, the cases with at most one active host being immediate. For every $i,j$ with $p_{ij}>0$, condition by assigning that label to that host as in §1. The expected sum under the conditioned laws is unchanged by existence of a conditional coupling. Write
$$
x_j=\mathbb E[f_j\mid i\in A_j]-\mathbb E[f_j\mid i\notin A_j]
$$
for that fixed label, setting $x_j=0$ when $p_{ij}=0$. The change in the sum of means is $x_j-\sum_h p_{ih}x_h=0$. Since this holds for every possible recipient and $s_i<1$, all the $x_j$ vanish. By induction the receiving function is constant on its entire conditioned support, and its conditional mean equals the original mean. Every nonempty supported face contains a possible label, proving the claim. Apply it to indicators, using (2) to pass from almost sure constancy to all supported disjoint tuples.

Taking $m$ copies of one intersecting rank-$r$ family gives density at most $1/m$ under (1) with $d\ge mr$. For two copies at $d=2r$ this is a half-level bound, **not** the Holroyd–Talbot–Borg maximum-star conjecture.

## 4. Previous work and scope

[Peng and Wu, *Exterior-rank sampling, cross-intersecting hereditary families, and the Holroyd–Talbot conjecture* (10 Dec 2026), Corollary “Two hereditary hosts”](https://doi.org/10.5281/zenodo.25021477) already give the sharp two-host normalized inequality and disjoint coupling for uniform hereditary levels. Their exterior-rank inequality also has strictness above threshold; we claim no priority for those two-host facts. Their sampling argument via first-label probabilities and recursive links also adapts naturally to (1). See [their manuscript source](https://github.com/zxcipo753/exterior-rank-hereditary-ekr-and-trees/blob/v1.0.0/manuscript/exterior_rank_hereditary_ekr_and_trees.tex). [Frankl and Kupavskii](https://arxiv.org/abs/2201.03865) treat matchings between whole downsets. [Borg](https://doi.org/10.1016/j.disc.2020.111900) treats cross-intersection extremizers for levels and unions of levels under different size conditions. The point here is an elementary, explicit multi-host sampler under local weighted codegrees with a support-wise quantitative bound, not a claim that the corresponding existence statement could not be deduced from exterior algebra.

An independent exact rational replay used two unrelated rank-one hosts of size five and the rank-two faces of the complex with facets \(\{0,2,3,5,6\}\) and \(\{1,2,4,5,6\}\), at \(d=5,D=4\). It found all 178 supported disjoint tuples and recovered each exact uniform marginal and inequality (2).
