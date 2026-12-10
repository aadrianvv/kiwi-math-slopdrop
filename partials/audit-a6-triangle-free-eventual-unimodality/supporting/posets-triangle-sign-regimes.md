# MO435881: consecutive-comparison work and exact remaining gap

**Not a full solution or a counterexample.** [MO435881](https://mathoverflow.net/q/435881) asks for unimodality by edge count in every number of vertices, for labelled graphs. [Left to Solve](https://lefttosolve.com/p/mo-435881) lists it open, has merged an exact statement, and records an R1 reduction (not a proof) that excludes some sparse and dense tails. The earlier Wave 36 draft gives the eventual exact mode and a central window, not the global sequence. Below are actual consecutive comparisons, including a proof of the whole eventual decreasing half and uniform increasing comparisons in several separate ranges; the remaining ranges are not silently omitted.

Let $`F_m=f(n,m)`$, $`N=\binom n2`$, $`M=\lfloor n^2/4\rfloor`$, and let $`A(G)`$ count missing vertex-pairs whose addition stays triangle-free. For $`G`$ uniform at layer $`m`$,

```math
(m+1)F_{m+1}=F_m\,\mathbb E A(G).
```

All $`F_m>0`$ up to $`M`$, by subgraphs of a balanced complete bipartite graph. Mantel implies all higher layers vanish.

## 1. Sparse comparison by an inductive deletion estimate

For every fixed $`c<1/(3\sqrt 3)`$, all $`0\le m\le c n^{3/2}`$ satisfy $`F_{m+1}>F_m`$ for sufficiently large $`n`$. In fact, the inductive estimate is $`F_{j+1}/F_j\ge\gamma N/(j+1)`$ with $`\gamma=2/3`$.

There are exactly $`W_0=n\binom{n-1}{2}`$ possible wedges (unordered pair of edges, marked by their common vertex). For a specified wedge $`W`$, deletion of both edges injects graphs at layer $`m`$ containing $`W`$ into graphs at layer $`m-2`$. Therefore, if the desired inductive ratios hold up through $`m-1`$, for $`m\ge2`$,

```math
\mathbb E W(G)\le W_0 F_{m-2}/F_m
\le W_0 m(m-1)/(\gamma N)^2.
```

Every forbidden missing edge is the pair of endpoints of at least one wedge, so $`\mathbb E A(G)\ge N-m-\mathbb E W(G)`$. For $`m\le c n^{3/2}`$ we have $`m=o(N)`$ and the bound on $`\mathbb E W(G)/N`$ is at most $`(4/\gamma^2)c^2+o(1)<1-\gamma`$. This sustains induction, starting at $`m=0,1`$ where there are no wedges. Finally $`\gamma N/(m+1)>1`$ in the stated range.

This does not extend to an arbitrarily large constant multiple of $`n^{3/2}`$: even optimizing $`\gamma`$ in this argument gives the ceiling $`c=1/(3\sqrt3)`$. A bound on the expected number of wedges is not a bound on how they overlap when the upper estimate exceeds $`N`$.

## 2. A fixed-layer bridge for the superconstant sparse-above-critical regime

If $`n^{3/2}\ll m\ll n^2`$, then $`F_{m+1}>F_m`$ along every such sequence of $`(n,m)`$. More generally comparison above the bipartiteness threshold works up to $`(1/8-\eta)n^2`$ for each fixed $`\eta>0`$. This proof explicitly transfers the result from fixed-defect fibers to uniform graphs; a grand-canonical estimate alone is not being used to compare fixed layers.

### The defect band below the bipartiteness threshold

For $`n^{3/2}\ll m\le t_3=(\sqrt3/4)n^{3/2}\sqrt{\log n}`$, [Osthus–Prömel–Taraz, Corollary 32 in the authors' preprint](https://web.mat.bham.ac.uk/D.Osthus/triangles.ps) gives, with high probability, a cut with at most $`\delta m`$ internal defect edges, where $`\delta=\exp(-8(1+o(1))m^2/n^3)`$. In particular $`\delta(m/n^{3/2})^2=o(1)`$. Any such cut may be required to have both shores of size at least $`n/4`$: an unbalanced cut has cross capacity at most $`(3/4+o(1))M`$. For a fixed number $`r\le\delta m`$ of defects, count such graphs ignoring triangle-freeness by selecting $`r`$ defects arbitrarily and $`m-r`$ crossing edges. Relative to $`\binom{M}{m}`$, their count for each cut is at most

```math
(3/4+o(1))^{m-r}\left(\frac{C m}{r}\right)^r
```

for an absolute $`C`$, interpreting the last factor as $`1`$ at $`r=0`$. This follows from the binomial ratios, $`\binom Nr\le(eN/r)^r`$, and $`m=o(M)`$. The logarithm of the last factor is uniformly $`o(m)`$ for $`r\le\delta m`$, and summing over at most $`2^n`$ cuts and $`m+1`$ possible defect counts remains $`o(1)`$ relative to the balanced-cut count, since $`m\gg n`$.

Fix such a balanced cut $`(S,T)`$ and fix the defect edges (their induced subgraphs must be triangle-free, or the fiber is empty). The crossing edges form a uniformly random $`k`$-element independent set $`I`$ in the Cartesian conflict graph $`H`$ of the two defect graphs, where $`k=m-r`$. Its vertex set is the $`V=|S||T|\ge3n^2/16`$ crossing pairs; two crossing pairs are adjacent in $`H`$ if jointly they complete a triangle with a defect edge. Thus $`H`$ has $`E\le nr\le n\delta m`$ edges and maximum degree at most $`2n`$. If $`i_j`$ is its independent $`j`$-set count, deletion of a specified included vertex gives

```math
(j+1)i_{j+1}/i_j\ge V-j-2E\,i_{j-1}/i_j.
```

Indeed, a $`j`$-set leaves at least $`V-j-\sum_{v\in I}\deg_H(v)`$ extendible choices, and each particular $`v`$ is included with probability at most $`i_{j-1}/i_j`$. Starting at $`j=0`$ gives inductively $`i_{j+1}/i_j\ge V/[2(j+1)]`$ throughout $`j\le k`$, because $`k/V=o(1)`$ and $`kE/V^2=O(\delta m^2/n^3)=o(1)`$. Deleting a specified subset $`U`$ then gives, for the uniform $`k`$-set,

```math
\mathbb P(U\subseteq I)\le (2k/V)^{|U|}.
```

Set $`X=\sum_{v\in I}\deg_H(v)`$. For fixed $`K>0`$, expanding the product of exponentials and applying these joint bounds gives

```math
\mathbb E e^{(K/n)X}
\le \prod_{v}\left[1+\frac{2k}{V}\big(e^{(K/n)\deg_H(v)}-1\big)\right]
\le \exp\left[\frac{2k}{V}\frac E n (e^{2K}-1)\right]=\exp(o(n)).
```

The second step uses convexity on $`0\le \deg_H(v)\le2n`$ and the degree sum $`2E`$. Hence $`\mathbb P(X>V/4)\le e^{-3Kn/64+o(n)}`$. Choose $`K=64`$, so the decay beats $`2^n`$. In each fiber with $`X\le V/4`$, at least $`V-k-X\ge V/2`$ crossing edges can be added. In the full graph class, a graph counted in any balanced, small-defect fiber is counted in at most $`2^n`$ such fibers. Consequently the number of graphs bad in at least one such fiber is at most $`2^n e^{-3n+o(n)}F_m=o(F_m)`$; there is no assumption of uniformity conditional on the cut being canonical. With high probability there exists a good fiber. Thus $`\mathbb E A(G)=\Omega(n^2)\gg m+1`$.

### Around and above the bipartiteness threshold

Jenssen–Perkins–Potukuchi [Theorem 1.11 and (1.2)–(1.9)](https://arxiv.org/html/2312.09202v2#S1.SS1.SSS2.Thmtheorem11) cover the neighborhood from $`13n^{3/2}\sqrt{\log n}/56`$ up to (e.g.) $`n^{3/2}\sqrt{\log n}/2`$. Their exact-edge structural theorem yields with high probability a strongly balanced cut and defect maximum degree at most $`50\max(q_2n,\log n)`$. Here $`\lambda=\Theta(\sqrt{\log n/n})`$ and $`q_i\le \lambda n^{-\Omega(1)}`$ for $`i=0,1,2`$ from their displayed formulas: $`\lambda^2 n=\Theta(\log n)`$, $`\lambda^3n=o(1)`$, and $`\lambda^3n^2q_0,\lambda^3\mu=o(1)`$. In particular the defect maximum degree is $`o(\sqrt{n/\log n})`$. Each cross edge rules out at most twice that many further cross edges; their total forbidden count is $`o(n^2)`$, proving the comparison.

Above this band, [Osthus–Prömel–Taraz's bipartiteness threshold](https://web.mat.bham.ac.uk/D.Osthus/pubdo.html) gives with high probability bipartiteness. For any fixed imbalance fraction $`\epsilon>0`$, the union bound $`2^n\binom{(1-\epsilon)M}{m}/\binom M m\le2^n(1-\epsilon)^m`$ shows with high probability that all cuts which contain every edge have capacity $`(1-o(1))M`$. Hence $`\mathbb E A(G)\ge M-m-o(n^2)`$ and is greater than $`m+1`$ if $`m\le (1/8-\eta)n^2`$ for any fixed $`\eta>0`$. This last coarse bound by itself is insufficient in the near-central left band when $`(1/8)n^2-m=o(n^2)`$.

## 3. Entire eventual decreasing half

For any finite downset with layer counts $`F_j`$, [the Lovász form of Kruskal–Katona](https://real.mtak.hu/115975/1/P01.pdf#page=10) shows that $`F_{m+1}<F_m`$ whenever $`F_m\le\binom{2m}{m}`$ and $`F_m>0`$. If $`F_{m+1}>0`$, write $`F_{m+1}=\binom{x}{m+1}`$ for real $`x\ge m+1`$; the shadow has size at least $`\binom xm`$. Thus $`x\le2m`$, and $`\binom{x}{m+1}=\binom xm(x-m)/(m+1)<F_m`$. Empty layers above $`M`$ cause no issue.

The [Erdős–Kleitman–Rothschild bound](https://www.renyi.hu/~p_erdos/1976-03.pdf) gives $`F_m\le O(2^{n^2/4+n})`$ uniformly in $`m`$. For $`m\ge\lfloor n^2/8\rfloor+\lfloor n\log n/2\rfloor`$, the lower bound $`\binom{2m}{m}\ge 2^{2m}/(2m+1)`$ is larger than this for sufficiently large $`n`$. This overlaps the central window of the existing Wave 36 draft, so together the arguments cover all $`m`$ from the eventual mode down through the entire right tail.

## 4. Gap, not a local-mode claim

The main sparse obstruction is the bounded-constant critical region $`m/n^{3/2}=\Theta(1)`$ above the elementary range of Section 1. [Current nonlinear lower-tail estimates](https://arxiv.org/abs/2610.10233) control the logarithm of the fixed-size count to additive $`o(m)`$ or fixed $`\varepsilon m`$ precision, which cannot sign consecutive differences on their own. An exact enough addable-edge estimate or new microcanonical switching is needed there. The simple bipartite averaging argument also needs a quantitative error improvement just below the central window. None of the arguments is a certificate for every finite $`n`$, nor does any produce an actual counterexample.

**Later work supersedes the two asymptotic gaps listed in §4.** The root's critical-scale bridge uses a two-addition bound that prevents the mean number of allowable pairs from dropping abruptly, together with the locally Lipschitz fixed-edge large-deviation rate. The co-owned review above has checked this argument. The separate `posets-triangle-dense-bridge.md` closes the near-central left range with a fixed-density relative error. Taken together with §§1–3 and the old central-window proof, they prove strict unimodality on the nonzero support for all sufficiently large n, with unique mode floor(n²/8). The all-n quantifier still remains open.
