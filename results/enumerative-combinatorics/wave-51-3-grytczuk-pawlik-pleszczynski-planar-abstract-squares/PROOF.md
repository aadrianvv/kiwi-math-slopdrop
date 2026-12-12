> **ID:** `Wave 51.3` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2023
> **Target / Source:** [Grytczuk–Pawlik–Pleszczyński §4](https://doi.org/10.3390/sym15111982)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-planar-abstract-squares.py`](checks/check-planar-abstract-squares.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Fixed sufficient alphabet for planar constraints only; arbitrary prescribed-alphabet claim excluded.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-51-3.md)

---

# Avoiding abstract squares with planar constraint graphs

**Theorem.** Let A be a finite alphabet and G an undirected constraint graph on its finite words, as in Grytczuk, Pawlik and Pleszczyński, [More Variations on Shuffle Squares (2023), §4](https://doi.org/10.3390/sym15111982). Loops are allowed, and edges between words of unequal lengths do not matter. If the underlying simple graph of every same-length level is planar, then:

* for |A| ≥ 31 there is an infinite word containing no ordinary G-square as a factor;
* for |A| ≥ 37 there is an infinite word containing no shuffle G-square as a factor.

**Source and definitions.** In Grytczuk–Pawlik–Pleszczyński, *More Variations on Shuffle Squares*, Symmetry 15 (2023) 1982, §2, $`G`$ is any undirected graph (loops allowed) on the set of all finite words; a word $`U`$ is a *$`G`$-square* if $`U=XY`$ with $`|X|=|Y|`$ and $`X,Y`$ adjacent in $`G`$ (a loop allows $`X=Y`$), and a *shuffle $`G`$-square* if its positions split into two subwords of equal length that are adjacent in $`G`$. Their §4 (Final Comments, p. 10) asks: *"For which classes of graphs are the corresponding abstract squares avoidable? Is it true, for instance, that $`G`$-squares are avoidable for any planar graph $`G`$?"* If $`G`$ itself is planar, every same-length level is planar, so the theorem covers that reading. The first assertion answers the planar question in the paper in its alphabet-sufficiency sense; the second extends it to their stronger notion. For alphabets of size 31 and 37 respectively, there are at least 17^N and 23^N avoiding words of every length N. These thresholds are sufficient, not claimed optimal. In the literal sense “on every prescribed alphabet” the planar statement is false, even on six letters.

## Proof

Write k=|A|. It suffices to prove the assertions at k=31,37 because restricting to a subalphabet preserves planarity, and avoidance over that subalphabet tests exactly the same pairs of words there.

Let f_{2r} count forbidden words of length 2r and h_n count avoiding words of length n (with h_0=1). Appending any one of the k letters to a good length-(n−1) word gives k h_{n−1} distinct words. A bad extension must end in some forbidden length-2r suffix. Its preceding length-(n−2r) prefix is still good, so there are at most f_{2r} h_{n−2r} such extensions. Consequently, if a real x≥1 satisfies

```math
x+\sum_{r\ge1} f_{2r}/x^{2r-1} \le k,
```

induction gives h_n≥x h_{n−1} for all n≥1: the smaller indices yield h_{n−2r}≤h_{n−1}/x^{2r−1}. The avoiding-prefix tree is finitely branching and nonempty at every depth, so König's lemma supplies an infinite avoiding word. This argument uses the number of forbidden factors, not any bound on the number of partners of a specific word.

The length-r level has v=k^r≥3 vertices, at most 3v−6 nonloop edges and at most v loops. Thus it has at most 7v−12 ordered adjacent pairs, counting a loop only once. For ordinary G-squares, f_{2r} is exactly the number of such ordered pairs. At (k,x)=(31,17), the left side above is at most

```math
17+\frac{7\cdot 17\cdot31}{17^2-31}
-\frac{12\cdot17}{17^2-1}<31 .
```

For a shuffle G-square, start from an unordered partition of its 2r positions into two size-r sets, and distinguish one set canonically (say by containing the first position). Each ordered adjacent pair gives at most one word for that partition. Hence

```math
f_{2r}\le \tfrac12\binom{2r}{r}(7k^r-12).
```

Summing the central-binomial generating series at k/x² and at 1/x² gives the required bound

```math
x+\frac{7x}{2}\big((1-4k/x^2)^{-1/2}-1\big)
-6x\big((1-4/x^2)^{-1/2}-1\big) .
```

At (k,x)=(37,23) this is strictly less than 37: use 23/√381 < 1473/1250 and 23/√525 > 1003/1000, checked by squaring positive quantities. The resulting upper bound is 23+(161/2)(223/1250)−138(3/1000)=36.9472.

## Scope, other sparse levels, and small alphabets

The same scalar criterion applies to any family of constraint graphs: if the length-r levels have at most C B^r k^r ordered adjacent pairs, with C,B independent of k and r, then for a sufficiently large alphabet (depending on C,B) it avoids even shuffle G-squares. To see this, use x=k/2 and the same central-binomial sum as above, now with argument 4B/k; the correction is O(CB) while k−x=k/2. Uniformly bounded average degree, not maximum degree, is enough. In particular a same-length level may contain a star with degree k^r−1, which makes the degree hypothesis of the paper's Theorem 2 unavailable for any base α<k.

On six letters, let the length-one constraint graph be K_{2,2,2} with a loop at each vertex (an octahedron with loops); at length two put a loop on every word and no other edge. Use isolated vertices at all other lengths. An avoiding word must have consecutive letters distinct and in the same part, so it must alternate between the two letters of a single part. Its first four letters then form an ordinary G-square. This clarifies why an alphabet bound is necessary; it is not the scope in which the source establishes its other avoidability theorems.

## Prior work and checks

**Credit (verification campaign, 2026-12).** The counting step is the Rosenfeld counting argument that the source itself uses for its Theorem 4 (M. Rosenfeld, *Another approach to non-repetitive colorings of graphs of bounded degree*, Electron. J. Combin. 27(3) (2020) P3.43, arXiv:2006.09094), in the form that charges each bad extension to a whole forbidden suffix, i.e. the power-series/Golod-type method for pattern avoidance (J. P. Bell and T. L. Goh, Inform. and Comput. 205 (2007); N. Rampersad, *Further applications of a power series method for pattern avoidance*, Electron. J. Combin. 18 (2011) P134, arXiv:0907.4667). The planar edge bound $`3v-6`$ is Euler's formula. **What is new:** replacing the source's maximum-degree hypothesis ($`\le\alpha^n`$ neighbours per word, Theorems 2 and 4) by an aggregate bound on adjacent pairs per level, which covers planar levels (where a single word can have $`k^r-1`$ neighbours), giving the explicit alphabet sizes 31 and 37, and the six-letter obstruction. The bundled script is `SANITY-ONLY`: it rechecks the two rational inequalities and the six-letter obstruction, which the text proves by hand. Replay: `python3 checks/check-planar-abstract-squares.py` (standard library, < 1 s), output `Both exact alphabet bounds verified; all six length-four continuations violate a loop.`



The paper's Theorem 2 bounds event probabilities by maximum degree and applies the local lemma; its Theorem 4 uses a Rosenfeld extension count under a maximum-degree bound. The present proof uses a standard forbidden-factor counting argument, with the full bad-suffix length deducted so that an aggregate bound on pairs suffices. It does not claim novelty for the counting lemma, König's lemma or the planar edge bound. A theorem restricted to planar graphs being nonrepetitively vertex-colorable is a different question (here the graph's vertices are words). Searches by the exact paper, §4 wording, “constraint graph”, “abstract squares”, DOI and planar shuffle terms in literature and public proof repositories did not locate an earlier answer to this statement. The related dihedral shuffle and permutation-cover solutions do not answer it. The attached check verifies the rational inequalities and the six-letter obstruction; the unbounded conclusion is mathematical, not experimental.
