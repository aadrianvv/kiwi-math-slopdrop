# The cube-root missing-product bound in every finite group

**Theorem.** Let $`G`$ be a finite group of order $`N`$, not necessarily abelian. If $`|A|+|B|>N`$ and a matching of pairs in $`A\times B`$ is forbidden, at most $`(360N)^{1/3}`$ group elements fail to occur as an allowed product $`ab`$. This removes the prime-order and commutativity assumptions entirely from the exponent in 02c; the sharper prime-field constant there is unaffected. No Pollard or additive theorem is needed. The three inputs are the rectangle argument from [Lev (2000)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v7i1r4/pdf), a packing argument on a Cayley-graph shortest path, and descent to a subgroup.

## Rectangle and boundary bounds

Let $`S`$ be the missing set and $`k=|S|`$. In the bipartite graph on two copies of $`G`$, join $`x`$ on the left to $`y`$ on the right when $`xy\in S`$. The induced graph on $`A,B`$ has maximum degree one. There is no rectangle in the full graph: the four vertices of any rectangle can be translated by $`(x,y)\mapsto(xg,g^{-1}y)`$ for every $`g\in G`$. Each translated rectangle contains at most two vertices from $`A,B`$, while summing over $`g`$ counts $`2(|A|+|B|)>2N`$ such vertex incidences. In particular every nonidentity left quotient $`s^{-1}t`$ of elements $`s,t\in S`$ occurs for only one ordered pair: if $`s^{-1}t=(s')^{-1}t'\ne1`$ for distinct pairs, the left vertices $`s,s'`$ and the right vertices $`1,s^{-1}t`$ give a rectangle.

Choose $`n=|B|\le|A|`$, replacing $`(A,B,S)`$ with $`(B^{-1},A^{-1},S^{-1})`$ and swapping/inverting each forbidden pair if necessary. Put $`C=B^{-1}`$, $`U=G\setminus A`$, and $`\delta=|A|+|B|-N>0`$. For $`s\in S`$, let $`e_s=|(sC)\cap A|`$, the number of representations of $`s`$. The matching gives $`\sum_s e_s\le n`$, and every $`e_s\ge\delta`$. Consequently $`k\delta\le n`$ and $`2n\le N+\delta`$. Since $`|U|=n-\delta`$, we have $`|sC\triangle U|=2e_s-\delta`$. The boundary $`\beta(g)=|C\triangle gC|/2`$ obeys $`\beta(gh)\le\beta(g)+\beta(h)`$ and

```math
\beta(s^{-1}t)\le e_s+e_t-\delta.
```

Also the average $`\beta`$ over $`G`$ is $`n(1-n/N)`$ by counting the total of $`|C\cap gC|`$, which is $`n^2`$. For $`k\ge2`$, the two inequalities above imply $`n\le2N/3`$, so the average is at least $`n/3`$.

## The diameter argument and the subgroup case

Induct on the group order, with $`k\le1`$ trivial. Take $`S_0=\{s\in S:e_s\le5n/k\}`$, with $`g_0=|S_0|\ge4k/5`$. Set $`D=S_0^{-1}S_0`$ and $`H=\langle D\rangle`$. The set $`D`$ is symmetric and contains the identity, and

```math
|D|=g_0(g_0-1)+1\ \ge\ k^2/4,\qquad
\max_{d\in D}\beta(d)\le10n/k.
```

For the size inequality use $`g_0\ge4k/5>1/2`$, and compare $`16k^2/25-4k/5+1`$ with $`k^2/4`$; their difference is a quadratic with positive leading coefficient and negative discriminant.

If $`H=G`$, take a shortest path of length $`\ell`$ from the identity to any element in the undirected Cayley graph whose neighbor moves multiply on the right by $`D`$. The radius-one balls (including their centers) around path vertices numbered $`0,3,6,\ldots`$ are disjoint: otherwise a path subsegment of length at least three has a walk of length at most two between its endpoints, contradicting shortestness. Each ball has size $`|D|`$, so $`\ell<3N/|D|`$. Thus every $`\beta(g)\le (10n/k)(3N/|D|)\le120nN/k^3`$. Compare to the lower bound $`n/3`$ for the average to obtain $`k^3\le360N`$.

If $`H\ne G`$, fix $`s_0\in S_0`$, so $`S_0\subseteq s_0H`$. Replace $`A`$ by $`A'=s_0^{-1}A`$, translating the forbidden matching accordingly, and the missing palette $`S_0`$ by $`s_0^{-1}S_0\subset H`$. Now split $`A'`$ and $`C=B^{-1}`$ into the same right cosets $`Hx`$. There is a coset with $`|A'\cap Hx|+|C\cap Hx|>|H|`$, because the sum of these local sizes over cosets exceeds $`N`$. Set

```math
A_0=(A'\cap Hx)x^{-1}\subset H,\qquad B_0=x(B\cap x^{-1}H)\subset H.
```

The two sizes have positive excess in $`H`$. Moreover $`(ax^{-1})(xb)=ab`$, so a product allowed under the restricted matching in this local problem would also be an allowed product in the shifted original problem. Thus all of $`s_0^{-1}S_0`$ are missing locally. The induction hypothesis and $`|H|\le N/2`$ give

```math
(4k/5)^3\le g_0^3\le360|H|\le180N.
```

Since $`2(4/5)^3=128/125>1`$, this yields $`k^3<360N`$ in the proper-subgroup branch. This finishes the proof.

## Lower bound transport and a genuine distinction between groups

A matching construction in a subgroup $`H\le G`$ lifts to $`G`$ with the same palette and the same absolute density excess. In the $`C=B^{-1}`$ notation, retain the two original sets inside $`H`$; outside $`H`$ put every element in $`A`$, none in $`C`$. For a color $`s\in H`$, left multiplication sends $`C\subseteq H`$ into $`H`$, so no new representation of that color is created. The excess over $`|G|`$ is the original excess over $`|H|`$. The buffered digit construction in 02 used no primality beyond working in a cyclic group of sufficiently large modulus, so groups containing a large cyclic subgroup inherit a logarithmic lower bound in the subgroup order. This does not give a growing lower bound in every finite group: in an elementary abelian group of exponent two, two distinct missing colors are already impossible, since they give a repeated ordered quotient and hence a rectangle.

**Source check.** Lev's paper gives the square-root argument for finite abelian groups; its rectangle argument works word-for-word with the product-preserving action above. [Ouyang, §5](https://arxiv.org/html/2503.09121v3#S5) asks for a power saving in the prime-field case. Exact-scope searches and a check of the Davis catalogue did not locate the subgroup-descent bound. This is not a comprehensive priority certification.
