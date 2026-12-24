> **ID:** `Wave 11.G` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Permutations, words and enumeration · **Source Year:** 2018
> **Target / Source:** [Baril–Kirgizov–Vajnovszki, Descent Distribution on Catalan Words, §4](https://kirgizov.link/publications/bkv.pdf#page=15)
> **Verification Status:** ⚙️ Pure proof; sanity check bundled · Lean 4 not started
> **Scope & Prior-Work Credit:** The three length/descent equidistributions are Baril–Kirgizov–Vajnovszki's (Discrete Math. 341 (2018), Theorems 4, 7, 8); the contribution is the explicit bijections they ask for in §4. The 001/012 and 101/120 maps follow the source's own first-return decompositions; the 102/201 map needs a rearrangement.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-11-g.md)

---

# Three explicit descent-preserving bijections for Catalan words

Target: [Baril, Kirgizov and Vajnovszki (2018), §4](https://kirgizov.link/publications/bkv.pdf#page=15),
which asks for explicit bijections, preserving size and number of
descents, between the avoidance classes in the pairs
$`001,012`$; $`102,201`$; and $`101,120`$. Enumerative equality
and the first-return recurrences below are prior. The new
claim is a direct reversible construction for each pair.

**Statement.** A Catalan word is $`w_1\cdots w_n`$ with $`w_1=0`$ and $`0\le w_{i+1}\le w_i+1`$; $`w`$ contains a pattern $`p`$ (here of length three, letters $`0,1,2`$) if some subsequence $`w_{i_1}w_{i_2}w_{i_3}`$ satisfies $`w_{i_r}<w_{i_s}`$, $`=`$, $`>`$ exactly when $`p_r<p_s`$, $`=`$, $`>`$; $`\mathrm{des}(w)=\#\{i:w_i>w_{i+1}\}`$. Source question ([Baril–Kirgizov–Vajnovszki, *Descent distribution on Catalan words avoiding a pattern of length at most three*, Discrete Math. 341 (2018) 2608–2615, arXiv:1803.06706](https://arxiv.org/abs/1803.06706), §4 "Final remarks"): by their Theorems 4, 7 and 8, for each $`n`$ and $`k`$ the Catalan words of length $`n`$ with $`k`$ descents avoiding $`p`$ and those avoiding $`q`$ are equinumerous for $`(p,q)=(001,012),(102,201),(101,120)`$, and "a natural question that arises is to find a constructive bijection between the two sets". **Claim:** the maps below ($`001\to012`$, $`\Phi:101\to120`$, $`\Psi:102\to201`$) are bijections $`C_n(p)\to C_n(q)`$ preserving the number of descents, for every $`n\ge0`$.

Use zero-based Catalan words, and write $`u^+=u+1`$
(letterwise), so every nonempty word has the unique first-return
factorization $`0u^+v`$, with either child allowed empty.
If both are nonempty the descent count equals the sum of the
two child descent counts plus one; otherwise it is the one
nonempty child's descent count. Every map fixes the empty word,
and 'zero/constant' below means an all-zero Catalan word.

## 001 to 012: successive level counts

A 001-avoider cannot revisit height $`i`$ before a later value
above $`i`$. Thus by first return, once the second zero occurs
the word must be all zero thereafter. Applying this inductively
to the raised child gives precisely the words

```math
0\,1\cdots h\,h^{a_h}(h-1)^{a_{h-1}}\cdots 0^{a_0},
\qquad a_i\ge0.
```

Conversely this shape avoids 001, by the same no-later-higher
property. Send it to the binary word
$`01^{a_0}01^{a_1}\cdots01^{a_h}`$, which avoids 012.
Binary 012-avoidance follows from the required unit ascents.
Recover the $`a_i`$'s by cutting before each zero. Both words
have a descent for each $`i<h`$ with $`a_i>0`$ and no others.

## 101 to 120: swap the children at every branch

The first-return grammar for 101 allows an arbitrary raised
101-avoider and a constant right child when both are nonempty.
Indeed, a positive entry in the right child would create 101
with the first raised 1 and the intervening zero. The first-return
grammar for 120 allows a constant inner child and an arbitrary
120-avoiding right child whenever both are nonempty: a raised
ascent followed by the intervening zero would create 120;
a crossing using a sole raised value 1 and a later larger value
followed by 0 already has an occurrence inside the tail, since
there must be a tail 1 before the larger value. These are the
grammars of Theorem 8 in the source.

Keep unary children on the same side and recurse on them.
At a branch $`0u^+0^q`$, with $`u\ne\epsilon,\ q>0`$,
output $`0\,1^q\,\Phi(u)`$. In reverse take a branch
$`0\,1^q\,v`$ to $`0\,\Phi^{-1}(v)^+0^q`$.
Both maps preserve length and exactly one descent at each branch.

## 102 to 201: recycle the first binary rise

From Theorem 7, a 102 branch $`0u^+v`$ takes arbitrary nonempty
102-avoiding $`u`$ and a nonempty binary $`v`$.
A 201 branch $`0u^+v`$ takes either constant $`u`$ and arbitrary
201-avoiding $`v`$, or nonconstant $`u`$ and constant $`v`$.
For the former grammar, a value 2 in $`v`$ makes a forbidden
102 with the initial raised 1 and the intervening 0; a binary
$`v`$ cannot create a crossing occurrence. For the latter grammar,
a raised value at least 2 and a nonconstant tail create 201
with the tail's initial 0 and its first 1; if neither is
available no crossing occurrence is possible.

Again keep unary children on their original sides, recursively.
For a branch with $`v=0^q`$, use $`0\,1^q\,\Psi(u)`$.
Otherwise $`v=0^p1^q b`$, where $`p,q\ge1`$ and $`b`$ is the
remaining binary suffix (empty or starting at the first next 0).
Define

```math
\Psi(0u^+0^p1^q b)=0\,\Psi(0^p u^+ b)^+\,0^q .
```

The inner word $`w'=0^p u^+ b`$ is a nonconstant 102-avoider
by the same grammar after its extra leading zeros. It is shorter
than the input. The recursive map preserves all-zero status
by induction, so the resulting branch is legal on the 201 side.

For inversion, a target branch with constant inner child $`0^q`$
uses the inverse of the right child as $`u`$, and returns $`0u^+0^q`$.
For a target branch with nonconstant inner child and constant tail
$`0^q`$, invert the inner child to obtain $`w'`$. Its initial zero
run, first positive excursion, and remaining tail uniquely recover
$`p,u,b`$. Then return $`0u^+0^p1^q b`$. Each recursion is on a
shorter word, and the two rules are inverses by inspection.
The nonconstant binary case has precisely
$`\mathrm{des}(u)+1+\mathrm{des}(b)+[b\ne\epsilon]`$
descents on both sides.

## Prior work and what is new

The 2018 article proves equality of the bivariate series by first-return
functional equations (its Theorems 4, 7, 8, whose grammars are used above),
not by these maps. [Baril–González–Ramírez, *Last symbol distribution in pattern avoiding Catalan words*, Math. Comput. Sci. 18 (2024), art. 1, §4.2](https://jl.baril.u-bourgogne.fr/BGR.pdf#page=6)
gives a composition bijection for 001-avoiders by **last letter**;
it does not assert these three size/descent maps. [Baril–Ramírez, *Descent distribution on Catalan words avoiding ordered pairs of relations*, Adv. Appl. Math. 149 (2023) 102551](https://doi.org/10.1016/j.aam.2023.102551)
gives descent-preserving maps on other, mostly multiple-pattern, classes, not the three
single-pattern equivalences of §4 of the 2018 article. Baril–Mansour–Ramírez–Shattuck,
*Catalan words avoiding a pattern of length four*, Contrib. Discrete Math. 21(2) (2026) 19–56
([doi:10.55016/g3gszf44](https://doi.org/10.55016/g3gszf44)), §2, define as an auxiliary step a
recursive bijection between Catalan words with no two equal adjacent letters avoiding 213
and 312 (1-based, i.e. 102 and 201 here); it is not stated to preserve descents and is a
different map from $`\Psi`$. No earlier explicit descent-preserving bijection for any of the
three pairs was found (searches in the [review report](../../review/reports/wave-11-g.md)).
What this writeup adds: the three explicit maps. The $`001\to012`$ and $`101\to120`$ maps are
the bijections induced by the source's own first-return decompositions (for 101/120 the
two grammars differ only by exchanging the children); the $`102\to201`$ map $`\Psi`$, where the
grammars differ, is the substantive construction.

## Reproducibility

The proofs above are self-contained. A sanity check,
[`checks/check_bijections.py`](checks/check_bijections.py) (standard library only), enumerates
all Catalan words of length $`n\le N`$, implements the three maps exactly as defined above
(and $`\Phi^{-1}`$), and checks that each map sends $`C_n(p)`$ into $`C_n(q)`$, preserves
descents, is injective, and has image of size $`|C_n(q)|`$:

```
python3 checks/check_bijections.py      # n <= 11, ~2 s
python3 checks/check_bijections.py 13   # n <= 13, ~20 s
```

Every line ends in `bijective, des-preserving`; the class sizes are $`2^{n-1}`$,
$`F_{2n-1}`$ and $`(3^{n-1}+1)/2`$ as in the source. Role: SANITY-ONLY.
