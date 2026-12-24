> **ID:** `Wave 32.1` · **Category:** Self-Posed Follow-Up
> **Field:** Permutations, words and enumeration · **Source Year:** —
> **Target / Source:** [Self-posed](https://arxiv.org/abs/2602.16355)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/composition_enumerator_classification.py`](checks/composition_enumerator_classification.py), [`checks/composition_rank_screen.py`](checks/composition_rank_screen.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Credits Vatter v4 (Conjecture 2.6), Zhang–Zhang arXiv:2611.28619 (Nov 2026: the maximum-split identity (2.2) for arbitrary arms, and one-descent/bitonic unimodality) and Yonezu (Zenodo 23954556, 4 Nov 2026: unimodality for $`(a,b)^m`$, which contains the binary hosts $`(2,1)^m`$); retained scope is the refined signature classification, the binary ordinary-rank equality classification, and unimodality for binary hosts with at most one run of ones of length at least three.
> **Epistemic Status:** Proposed AI-assisted proof, pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-32-1.md)

---

# Which composition ideals have the same subword enumerator?

**Scope:** Complete self-posed theorem motivated by Vatter (2026), [Conjecture 2.6](https://arxiv.org/html/2602.16355v4). This does **not** answer rank-unimodality. It classifies equality of refined enumerators in arbitrary alphabets and of the ordinary rank polynomials for all hosts with parts at most two. The last section proves rank-unimodality for an unbounded binary subclass.

## Theorems

Let $`w`$ be a composition with entries at most $`m`$. Let $`F_w(z_1,\ldots,z_m)`$ count its distinct generalized subwords (including the empty subword), with letter $`a`$ weighted by $`z_a`$. A generalized subword embeds in $`w`$ by an increasing index sequence, with its letters at most the host entries they use.

1. For arbitrary compositions, the refined polynomials $`F_w`$ and $`F_v`$ coincide if and only if their following recursive signatures coincide. The empty signature is distinguished. At a nonempty host, record its maximum entry $`m`$ and the unordered multiset of signatures of the blocks obtained by splitting at **all** entries equal to $`m`$, including empty blocks. This gives a complete, readily computable equality test without enumerating subwords or factoring any polynomial.
2. Suppose $`w,v`$ have entries in $`\{1,2\}`$. Write $`c_r(w)`$ for the number of length-$`r`$ runs of ones between consecutive twos and at the two ends, including empty runs. Their ordinary rank polynomials $`F_w(x,x^2)`$ and $`F_v(x,x^2)`$ agree if and only if

```math
c_r(w)=c_r(v)\quad(r\notin\{0,2\}),\qquad
c_0(w)+2c_2(w)=c_0(v)+2c_2(v).
```

   In particular the only mechanisms are permuting the runs and replacing two empty runs by one length-two run (or the reverse). There are exactly as many distinct ordinary rank polynomials at total host weight $`n`$ as partitions of $`n+2`$ into parts in $`\{2,3,5,6,\ldots\}`$.

## Proof of the factorization

Over an alphabet $`[m]`$, admit the first letter at its earliest permissible index and iterate. This succeeds exactly for generalized subwords: moving any chosen index to the earliest feasible one leaves the remaining chosen indices feasible. Let $`B_m(w)`$ enumerate words whose proper prefix obtained by removing their final letter embeds but which do not themselves embed. Appending one letter to all successful words produces each nonempty successful word and each first failing word exactly once. Hence

```math
B_m(w)=1-\bigl(1-\sum_{a=1}^m z_a\bigr)F_w.
```

If $`u`$ has all entries less than $`m`$, then $`B_m(umv)=B_m(u)B_m(v)`$. In fact, a first failing word for $`umv`$ has a unique shortest prefix failing in $`u`$. Its final letter, of size at most $`m`$, is consumed at the displayed splitter $`m`$; the remaining suffix must be a first failing word for $`v`$. Conversely concatenating words with these two failure properties gives a word failing for the first time at its last letter. The decomposition is bijective, including $`u`$ or $`v`$ empty. For the blocks $`u_i`$ split at all maxima,

```math
B_m(w)=\prod_i B_m(u_i),\qquad
B_m(u_i)=1-\bigl(1-\sum_{a<m}z_a\bigr)F_{u_i}+z_m F_{u_i}.
```

## Refined converse

The displayed factor for each block is primitive as a polynomial in $`z_m`$ over $`\mathbb Z[z_1,\ldots,z_{m-1}]`$: any common divisor of its coefficient and constant term divides 1. It is linear over the fraction field, hence irreducible by Gauss's lemma. Each such factor has positive coefficient of $`z_m`$ and is identified by that coefficient. Unique factorization thus recovers the unordered multiset of block enumerators, with multiplicity. Distinct maxima cannot give identical refined enumerators (the one-letter subword of that maximum is present exactly on the appropriate side). Induction on the maximum proves the signature criterion, with the empty host contributing $`F=1`$. Arbitrary permutations of reordered blocks can be made because the separators are uniformly the largest part.

The equivalence classes can also be counted without inspecting host words. If $`H_m(x)=\sum_{n\ge0} h_{m,n}x^n`$ counts the refined classes of hosts with maximum at most $`m`$ by weight, $`H_0(x)=1`$ and

```math
H_m(x)=x^{-m}\left(\prod_{n\ge0}(1-x^{n+m})^{-h_{m-1,n}}-1\right).
```

Choose a nonempty multiset of blocks, initially charge $`m`$ for each block and then return one $`m`$ because there is one fewer separator than blocks. Singletons give precisely the old classes (no separator); the empty host is the singleton with empty block. The independent single-letter counts also keep the exact host weight, since each host is the unique subword of its full weight.

## Ordinary rank specialization for binary hosts

Writing $`F_w(x)=F_w(x,x^2)`$, the block $`1^r`$ gives the factor

```math
\phi_r=x^{r+1}+x^2(1+x+\cdots+x^r),\qquad
F_w(x)=\frac{1-\prod_r\phi_r^{c_r(w)}}{1-x-x^2}.
```

In particular $`\phi_0=x(1+x)`$ and $`\phi_2=x^2(1+x)^2=\phi_0^2`$. For $`r\ge1`$ put $`g_r=\phi_r/x^2`$. Then

```math
(1-x)g_r(x)=1+x^{r-1}(1-x-x^2).
```

Suppose $`r\ne s`$ and a complex number $`\zeta`$ is a root of both $`g_r`$ and $`g_s`$. It is neither zero nor one. Subtracting the identities gives $`\zeta^{r-s}=1`$, and hence $`|1-\zeta-\zeta^2|=1`$. On the unit circle this modulus equals $`\left|\bar\zeta-1-\zeta\right|=\sqrt{1+4(\Im\zeta)^2}`$. Thus the only possible common root is $`-1`$. For $`r=1`$, $`g_1=2+x`$ has another root. For $`r\ge3`$, $`g_r`$ is monic of degree $`r`$ with coefficient 1 at $`x`$, so cannot equal $`(1+x)^r`$; again it has a root different from $`-1`$. Comparing multiplicities of such private roots of each $`g_r`$ in the two products recovers $`c_r`$ for every $`r\notin\{0,2\}`$. Cancellation leaves the claimed exponent of $`x(1+x)`$. Conversely equality of this exponent and of all the other counts gives identical products directly. The canonical run multiset $`c_2=0`$ corresponds to a partition of $`n+2`$: a run $`r`$ costs $`r+2`$ when the virtual final splitter is included. Conversely every such partition constructs a host of weight $`n`$.

## Limits and prior work

- Vatter [Conjecture 2.6](https://arxiv.org/html/2602.16355v4) asks **unimodality**, not equality. The equivalence classifications here are self-posed and do not enter the published-question solve column.
- Y. Zhang and Z. Zhang [arXiv:2611.28619](https://arxiv.org/abs/2611.28619) (v1 21 Nov 2026, v2 27 Nov 2026) prove unimodality for one-descent and bitonic hosts. Their Lemma 2.1, eq. (2.2), states $`F_{XMY}=A+B+(S_M-1)AB`$ for **arbitrary** arms $`X,Y`$ with $`M\ge\max X,\max Y`$; this is equivalent to the ordinary-rank (one-variable) case of $`B_M(XMY)=B_M(X)B_M(Y)`$ above, and their proof is the same longest-prefix argument. Iterating it over all copies of the maximum and refining by letters is immediate, so the factorization is not new. They cite Chen's [SSRN 7385218](https://doi.org/10.2139/ssrn.7385218) for unimodality of every host with at most six parts and for log-concavity results on bitonic hosts (not opened in review). Neither paper states the refined equality converse or the binary equality test above.
- R. Yonezu, [Zenodo 23954556](https://zenodo.org/records/23954556) (created 4 Nov 2026), proves unimodality for every alternating host $`(a,b)^m`$ with $`a>b\ge1`$, via the earliest-embedding recurrence $`F_m=P+QF_{m-1}`$ and a computer-assisted log-concavity certificate. Its binary instances $`(2,1)^m`$ (runs $`0,1,\ldots,1`$) are special cases of the application below; it has no equality classification.
- Exact-term searches including GitHub, AIRR, IsItSolved, and Davis' register did not locate either equality classification. This is a limited prior-art claim, not external priority certification.
- Unimodality holds in the replay for the screened binary representatives and in 10,000 seeded general hosts. This is not a proof, even for the binary case. The ordinary (unrefined) equality classification for parts at least three has not been determined.

## Application: an unbounded class in Vatter's conjecture

Every binary composition with **at most one run of ones of length at least three** has a unimodal rank polynomial. This allows unboundedly many alternating changes between 1 and 2, beyond the one-descent/bitonic cases. It is still only partial progress on the published conjecture, not a second slot.

A nonnegative polynomial is called unimodal when its successive coefficients, extended by zeros outside its support, first weakly increase and then weakly decrease. The factors $`\phi_0,\phi_1,\phi_2`$ above are log-concave with interval support. For $`r\ge3`$, $`\phi_r`$ is unimodal (a row of ones with a 2 at the next-to-last location). The product of any submultiset of these run factors is therefore unimodal if at most one $`r\ge3`$ occurs. Here we use ordinary strong unimodality of a nonnegative log-concave sequence with interval support: its convolution preserves the plus-then-minus sign pattern of the first differences of a unimodal sequence. For completeness, if $`c`$ is such a convolution kernel and $`v_i\ge0`$ for $`i\le j_0`$, $`v_i\le0`$ thereafter, then once $`\sum_i c_{j-i}v_i<0`$, all later values are nonpositive. Indeed for $`j<j'`$ and $`i\le j_0<k`$, log-concavity gives $`c_{j'-i}c_{j-k}\le c_{j-i}c_{j'-k}`$. Summing with $`v_i(-v_k)`$ compares the positive and negative sums at $`j,j'`$. The negative sum at $`j`$ is positive, so this forces strict negativity at $`j'`$ if its negative sum is positive, or zero otherwise. This also covers support boundaries.

We show more generally that rank unimodality follows whenever every partial product in a chosen ordering of the virtual run factors is unimodal. At one stage let $`G`$ be the preceding rank polynomial, $`g_i=[x^i]G`$, and $`B=1-(1-x-x^2)G`$ with coefficients $`b_i`$. Take all indices outside support as zero. Assume both $`B`$ and $`G`$ are unimodal. If $`m`$ is the first mode of $`G`$, then $`B`$ is weakly increasing through index $`m+1`$. If $`m=0`$ this follows from $`b_0=0`$ and $`b_1\ge0`$. Otherwise $`d_m=g_m-g_{m-1}>0`$, $`d_{m-1}\ge0`$. If $`B`$ had a first strict decrease at an index $`t\le m+1`$, unimodality implies $`\Delta b_j\le0`$ for every $`j\ge m+1`$. The identity

```math
d_j=d_{j-1}+d_{j-2}-(b_j-b_{j-1})\qquad(j\ge1)
```

would propagate strict positivity from $`j=m+1`$ on, contradicting finite support.

When inserting a run of length $`r`$, the new rank polynomial is

```math
F=(1+x+\cdots+x^r)(1+x^2G)+x^{r+1}G,
```

by multiplying $`B`$ by $`\phi_r`$ in the numerator formula. For $`r=0`$ this is $`1+(x+x^2)G`$, unimodal by uniform convolution and $`f_0=f_1=1`$. For $`r\ge1`$ the rank difference at $`j\ge1`$ is $`g_{j-2}-b_{j-r-1}`$. Put $`i=j-r-1`$; the larger argument is $`i+r-1=j-2`$. Negative $`i`$ gives a nonnegative difference because $`b_i=0`$. For $`i=0`$ it also holds as $`b_0=0`$. When $`i\ge1`$ and $`i+r-1\le m`$, we have $`b_i=g_{i-2}-(g_i-g_{i-1})\le g_{i-2}\le g_{i+r-1}`$. When $`i\ge m+2`$, the inequalities reverse: $`b_i\ge g_{i-2}\ge g_{i+r-1}`$. In the remaining consecutive interval ($`i+r-1\ge m`$, $`i\le m+1`$), the first term $`g_{i+r-1}`$ is nonincreasing and the second $`b_i`$ is nondecreasing. Thus all differences are plus-then-minus as claimed.

The first run alone corresponds to a string of ones, so its $`F`$ is the uniform interval polynomial. The induction then adds each remaining run using the preceding product's unimodality. In particular it applies for at most one long run. The unrestricted binary problem would follow if all products of $`\phi_r`$ were unimodal; no proof of that product statement is claimed.

## Prior work and what is new

Not new: the question (Vatter, arXiv:2602.16355v4, Conjecture 2.6), the formula $`F=(1-B)/(1-\sum z_a)`$ by first-failing words (a standard automaton count), the split at a maximum (Zhang–Zhang, arXiv:2611.28619, Lemma 2.1, eq. (2.2), stated for the ordinary rank polynomial and arbitrary arms), strong unimodality of log-concave kernels (Ibragimov; Keilson–Gerber), and unimodality for one-descent and bitonic hosts (Zhang–Zhang) and for $`(a,b)^m`$ (Yonezu, Zenodo 23954556, 4 Nov 2026), the latter including the binary hosts $`(2,1)^m`$.

What this writeup adds (no earlier match found in the review's searches): the converse direction for refined enumerators (irreducibility of the block factors and the recursive signature test, with the class-count recursion for $`H_m`$); the complete classification of equal ordinary rank polynomials for hosts with parts at most two, with the partition count; and unimodality for every binary host with at most one run of ones of length at least three, an unbounded class not contained in the one-descent, bitonic or $`(a,b)^m`$ families.

## Reproducibility

The proofs do not rely on computation; the bundled scripts are sanity checks (`SANITY-ONLY`). From this directory, with Python 3 and no extra packages:

- `python3 checks/composition_enumerator_classification.py` — checks the signature criterion in both directions for all 3280 hosts over $`\{1,2,3\}`$ with at most 7 parts (443 classes), and the binary classification, the factor identity and the partition count for all 28656 binary hosts of weight at most 20 (independent brute force through weight 13). About 3 s.
- `python3 checks/composition_rank_screen.py` — cross-checks the dynamic program against brute force on 5461 hosts, finds no valley in 33149 binary hosts of length at most 15 (up to reversal) or in 10000 seeded random hosts. About 20 s.
