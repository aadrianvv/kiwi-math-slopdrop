> **ID:** `Wave 49.4` · **Category:** Partial Theorem
> **Field:** Analysis, probability and optimization · **Source Year:** 2025
> **Target / Source:** [MathOverflow 499542](https://mathoverflow.net/q/499542)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-pair-labelled-edge-bounds.py`](checks/check-pair-labelled-edge-bounds.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-49-4.md)

---

# Pair-labelled graphs with small local nonedge matchings

**49.04, substantial partial towards [Fabius Wiesner's question](https://mathoverflow.net/questions/499542/minimum-number-of-edges-in-a-certain-graph) (2025).** The graph has vertices the two-subsets of $`[n]`$. Put $`m=\lfloor(n-1)/2\rfloor`$. For any pair of distinct anchors $`a,b`$, the nonedges between $`\{ac:c\notin\{a,b\}\}`$ and $`\{bd:d\notin\{a,b\}\}`$ may not contain a matching of size $`m`$. Let $`f(n)`$ be the minimum graph size satisfying all these restrictions. Then

```math
\frac{17}{264}-O(n^{-1})\ \le\ \frac{f(n)}{n^4}\
\le\ \frac9{128}+O(n^{-1}).
```

The two constants are approximately 0.06439 and 0.07031, improving both of Ravsky's leading constants 0.06250 and 0.09375 from the original thread. We do not claim that either new constant is optimal or that the limit exists.

## Upper bound: all edges inside one clique

Take the auxiliary simple graph $`H`$ on the original labels to be $`d`$-regular with $`d`$ the largest even integer at most $`\lfloor(m-1)/2\rfloor`$. For example take the circulant with neighbors at displacements $`\pm1,\ldots,\pm d/2`$. Make the graph on pair labels a clique on the $`\binom n2-nd/2`$ nonedges of $`H`$, and isolate the other pair labels. Between the two stars at $`a,b`$, every nonedge of the constructed graph touches a member of $`H`$ in one of the stars; these members form a cover of size at most $`2d\le m-1`$. This verifies all matching constraints. Since $`d=n/4+O(1)`$, the clique has $`3n^2/8+O(n)`$ vertices and $`9n^4/128+O(n^3)`$ edges. The clique here is on the complement of a **low-degree** auxiliary graph; compare Ravsky's prior construction, making pair labels corresponding to edges of a **high-degree** auxiliary graph universal.

## Lower bound: orientations of nearly optimal local covers

Fix a valid graph, let $`N=n-2`$, and use $`X(ac,bd)=1`$ for nonadjacency. By Kőnig's theorem choose for each unordered anchor pair a cover of its nonedge bipartite graph of size at most $`m-1`$. Write $`s=s_{ab}\ge t=t_{ab}`$ for the fractions of the two star sides covered and direct $`a\to b`$ if the larger side is anchored at $`a`$, breaking ties arbitrarily. Set $`z=\tfrac12-s-t\ge0`$. For uniform ordered distinct $`c,d`$ outside $`a,b`$, define $`R_{ab}(c,d)`$ to be the indicator that the member at the winning anchor is covered. For example, if $`a\to b`$, $`R_{ab}(c,d)=1`$ if $`ac`$ is covered. It has mean $`s`$. Define

```math
\delta_{ab}=\tfrac12-\mathbb E[X(ac,bd)\mid a,b],
\qquad D_{ab}=\Pr[X(ac,bd)\ne R_{ab}(c,d)\mid a,b].
```

Both quantities are symmetric in the two anchors. Uniformly in the anchors and graph,

```math
\delta_{ab}\ge z+st-O(1/n),\qquad
D_{ab}\le\delta_{ab}-z+t-2st+O(1/n).
```

Indeed $`X`$ is bounded by the union of the two cover indicators. With independent $`c,d`$ that union has measure $`s+t-st`$; conditioning on $`c\ne d`$ costs $`O(1/n)`$. Likewise the contribution to $`X`$ outside the winning cover is at most $`t(1-s)+O(1/n)`$. Apply the identity $`D_{ab}=s-\mathbb E X+2\mathbb E[X(1-R_{ab})]`$. In particular $`\delta_{ab}\ge-O(1/n)`$. Since $`t\le1/4`$ and $`s=\tfrac12-t-z`$, we have $`z+st\ge t/4`$ and

```math
3z+4st-t=t(1-4t)+(3-4t)z\ge0.
```

It follows that $`t\le4\delta_{ab}+O(1/n)`$ and $`D_{ab}\le3\delta_{ab}+O(1/n)`$.

Let $`\bar\delta`$ be the mean over ordered distinct anchor pairs. Draw a uniformly ordered quadruple of **distinct** labels $`a,b,c,d`$ and let $`T`$ denote the event that $`a\to b\to c`$ in the cover tournament. Every three-vertex tournament contains at least one ordering with that directed path, so $`\Pr(T)\ge1/6`$. On $`T`$, the winning indicator in the $`(a,b)`$ comparison depends only on $`a,b,c`$. In the $`(c,b)`$ comparison it is the indicator that $`bd`$ is covered on the larger side for the pair $`b,c`$. Given $`a,b,c`$, its probability is within $`O(1/n)`$ of $`s_{bc}`$ (we also exclude $`a`$ from the choices for $`d`$). Since $`s_{bc}\le1/2`$, the two indicators disagree with conditional probability at least $`s_{bc}-O(1/n)`$, whatever the first indicator's value. Yet the same random variable $`X(ac,bd)=X(ca,bd)`$ is compared to both indicators. The union bound, dropping the restrictions on the other orientation in each term but retaining the corresponding winning orientation, yields

```math
\mathbb{E}[1_T s_{bc}]\ \le\
\mathbb E[1_{a\to b}D_{ab}]+\mathbb E[1_{b\to c}D_{bc}]+O(1/n)
=\mathbb E[D_{ab}]+O(1/n).
```

Also $`s_{bc}\ge\tfrac12-\delta_{bc}-t_{bc}-O(1/n)`$, since the mean of $`X`$ is at most $`s+t+O(1/n)`$. By symmetry of $`\delta_{bc}+t_{bc}`$ and its uniform lower bound $`-O(1/n)`$, dropping $`a\to b`$ gives

```math
\tfrac12\Pr(T)\le\mathbb E[D_{ab}]+\tfrac12\mathbb E[\delta_{ab}+t_{ab}]
+O(1/n)\le\tfrac{11}{2}\bar\delta+O(1/n).
```

Consequently $`\bar\delta\ge1/66-O(1/n)`$. A uniformly sampled ordered distinct quadruple produces a uniformly sampled disjoint pair of pair-vertices. There are $`3\binom n4`$ such potential graph edges, of which a fraction $`1/2+\bar\delta`$ are present. This yields the lower bound $`(1/2+1/66)\cdot(1/8)n^4-O(n^3)= (17/264)n^4-O(n^3)`$. Intersecting-pair edges can only increase the total.

## Prior work and what is new

The problem, the ILP values $`3,15,32,83,138`$ ($`n=3,\dots,7`$) and the union-closed motivation are F. Wiesner's ([MathOverflow 499542](https://mathoverflow.net/q/499542), August 2025). A. Ravsky's answer ([499653](https://mathoverflow.net/a/499653)) gives the Kőnig vertex-cover reformulation of each local constraint, used here. It also proves $`f(n)\ge(n-m-1)(n-1)n(n+1)/8\sim n^4/16`$ and, by making the pair labels of the edges of a high-degree auxiliary graph universal, $`f(n)\le(n^2e-ne-e^2-e)/2\sim3n^4/32`$. The asker's follow-up [MathOverflow 499794](https://mathoverflow.net/q/499794) studies the complementary cluster-graph version and does not contain these bounds. **New here:** the lower constant $`17/264`$, from the orientation/tournament incompatibility of the local covers, and the upper constant $`9/128`$, from a clique on the nonedges of a low-degree circulant. No other work giving either constant was found (MathOverflow thread and linked questions, arXiv, Zenodo API; December 2026). This is a negative search result, not a priority claim. The exact constant is open. No union-closed conjecture claim is made.

## Reproducibility

The proof is analytic. The bundled script is a **sanity check** (role: sanity-only). For $`3\le n\le100`$ it checks that the circulant construction's star covers have size $`\le m-1`$ for every anchor pair, and for $`n\le12`$ it computes the local maximum nonedge matchings directly. It also checks the scalar inequalities $`t\le4\delta`$ and $`\delta-z+t-2st\le3\delta`$ on a rational grid, the three-vertex tournament path fact, and the order of the constants.

```
cd partials/wave-49-4-pair-labelled-graph-edge-bounds
python3 checks/check-pair-labelled-edge-bounds.py   # standard library only; about 3 s
```

Expected output: `166,649 star covers; 285 exact local matchings; scalar inequalities and all three-vertex tournaments verified.`
