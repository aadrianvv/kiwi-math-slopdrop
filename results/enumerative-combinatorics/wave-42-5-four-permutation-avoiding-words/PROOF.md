> **ID:** `Wave 42.5` · **Category:** Result on Externally Posed Problem
> **Field:** Permutations, words and enumeration · **Source Year:** 2022
> **Target / Source:** [MathOverflow 429605](https://mathoverflow.net/q/429605)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_four_permutation_avoiding.py`](checks/replay_four_permutation_avoiding.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** k=4 exact lower bound and optimal-word rigidity only (arbitrary k unclaimed).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-42-5.md)

---

# The exact shortest length of a 4-permutation-avoiding word

**Theorem.** For the projection-and-run-contraction avoidance notion of [Bogdan, MO429605 (2022)](https://mathoverflow.net/questions/429605/what-is-the-minimum-length-of-a-k-permutation-avoiding-word-on-n-letters),

```math
\mu(n,4)=2^{n-2}+1\qquad(n\ge2).
```

Here, as in the post, for a word $`w`$ over $`[n]`$ and $`S\subseteq[n]`$, $`w_S`$ deletes all letters outside $`S`$ and then contracts each run of equal consecutive letters to one letter; $`w`$ is $`k`$-permutation-avoiding if for no $`k`$-set $`S`$ does $`w_S`$ contain a factor of length $`k`$ with all letters distinct; $`\mu(n,k)`$ is the minimum length of such a word in which all $`n`$ letters occur. The post (Bogdan, 2022-09-01, unanswered) asks for "the asymptotics of $`\mu(n,k)`$", states that $`\mu(n,3)=\infty`$ for $`n\ge3`$ and that $`\mu(n,4)`$ "is exponential in $`n`$", with the example $`16564656365646562`$ (length $`17=2^4+1`$, $`n=6`$), and reports a superpolynomial lower bound for fixed $`k`$. For $`n=1`$ the minimum is 1. This answers exactly the published $`k=4`$ case; the questioner's post already knew exponential order and gave an example of the upper-bound construction. We give the exact lower bound matching it. We do not settle the general fixed-$`k`$ exponential-growth question.

## A point covered by every interior letter

Avoidance is inherited by contiguous factors: projecting the factor and contracting runs yields a contiguous factor of the run-contracted projection of the whole word, possibly with the first and last runs truncated before contraction. In a shortest word $`w`$ containing all $`n`$ symbols, the first and last symbols $`a,b`$ occur exactly once, since otherwise the corresponding end could be deleted. In particular they are distinct when $`n\ge2`$.

For each of the $`n-2`$ other letters $`x`$ put $`I_x=[\text{first}(x),\text{last}(x)]`$, an interval of positions. For distinct $`x,y`$ these intervals must intersect: if disjoint, the projection onto $`\{a,b,x,y\}`$ contracts to exactly $`a x y b`$ or $`a y x b`$. That is a forbidden permutation. Hence the intervals $`I_x`$ have a common integer position $`p`$ (their latest left endpoint is at most their earliest right endpoint). The prefix ending at $`p`$ and the suffix starting at $`p`$ each contain all $`n-2`$ interior symbols, and respectively $`a`$ and $`b`$. They are 4-avoiding, so their lengths are each at least $`\mu(n-1,4)`$. Accounting for the single shared position gives

```math
\mu(n,4)\ge 2\mu(n-1,4)-1.
```

This applies at every $`n\ge4`$. Since $`\mu(3,4)=3`$, it gives the claimed lower bound. The same argument shows that **every** shortest word for $`n\ge4`$ has a unique common position, exactly its midpoint; if there were two consecutive common positions, a disjoint split at the intervening gap would give the stronger lower bound $`2\mu(n-1,4)`$, contradicting attainment. Both overlapping halves are themselves shortest on their alphabets.

## The matching recursive word

Use $`a W_m b`$, $`m=n-2`$, where $`W_1=x_1`$ and $`W_j=W_{j-1}x_j W_{j-1}`$, with new distinct letters $`x_j`$. Its length is $`2^m+1`$. The word in the post for $`n=6`$ is of this form up to relabeling.

In the projection of $`W_m`$ onto any nonempty set $`T`$ of its letters, after contracting runs the least-indexed chosen letter $`x_i`$ begins and ends the projected word, and separates every two consecutive other letters. To see it via positions, at position $`p`$ in $`W_m`$ the index is $`1+\nu_2(p)`$. Every higher-indexed letter is at a multiple of $`2^i`$, and positions between consecutive multiples of $`2^i`$ contain the letter $`x_i`$; the first and last occurrences of $`x_i`$ also precede and follow all higher-indexed letters. Lower-indexed letters are deleted. The separation survives contraction.

Now take any projection onto four letters. If neither endpoint belongs to the selected set, every four-consecutive-letter factor repeats $`x_i`$. If exactly one endpoint is selected, a four-letter factor using it would need the first or last three letters of the interior projection, which either do not exist or have repeating $`x_i`$. If both endpoints are selected, the interior projection over the other two chosen letters has length at least three, as it begins and ends in $`x_i`$ with the other letter between. No length-four factor can use both endpoints; one using just one endpoint is also ruled out by the first/last three repeated-letter property. Thus the word is 4-avoiding. The $`n=2,3`$ cases hold by inspection.

**Prior and verification.** The original author states exponential growth and gives the recursive example, so neither counts as new. Exact-title, problem-ID, exact-formula and public proof-repository searches did not locate the matching lower bound or the midpoint property; the short argument should not be mistaken for external priority certification. The exhaustive witness search normalizes alphabet relabeling and stores the longest distinct suffix of every contracted projection; it confirms the exact minimum through seven symbols. A separate direct scan checks the construction through twelve symbols. The proof itself does not depend on these checks.

## Companion: a faster-growing alphabet for general $`k`$

As an upper bound only, the ruler argument gives for each fixed $`k\ge4`$, with $`b=k-3`$ and $`n-2=bq+r`$ ($`0\le r<b`$),

```math
\mu(n,k)\ \le\ 2+(b-r)(2^q-1)+r(2^{q+1}-1)\qquad(n\ge k-1).
```

In particular this is $`O_k(2^{n/(k-3)})`$, rather than just borrowing the $`k=4`$ upper bound.

Use two distinct singleton end letters around $`b`$ concatenated ruler blocks with disjoint alphabets of sizes $`q`$ and $`q+1`$. In any projection, call a block nontrivial if it has at least two selected letters. Such a whole projected block cannot be inside a factor of distinct letters, and each of its distinct-letter prefixes and suffixes has length at most two. A factor contained in one block has at most three distinct consecutive letters. Otherwise, when exactly $`e`$ nontrivial blocks are met, $`e`$ is 0, 1, or 2. If $`e=2`$, they are the end blocks of the factor, neither outer singleton is within the factor, and its length is at most $`4+(b-2)=b+2`$. If $`e=1`$, the nontrivial block is one end of the factor, so only one outer singleton can be included and the length is at most $`2+(b-1)+1=b+2`$. If $`e=0`$, there are at most $`b+2`$ one-letter blocks including the outer ends. Thus no factor consists of $`k=b+3`$ distinct letters. The bound is a companion to the exact $`k=4`$ theorem, not an extra answer or matching lower bound when $`k\ge5`$.

## Prior work and what is new

The notion, the exponential order of $`\mu(n,4)`$, the upper-bound construction (the post's example) and the general-$`k`$ superpolynomial lower bound are the questioner's (MO 429605). The word $`W_m`$ is the Zimin word (sesquipower) $`Z_m`$ (Bean–Ehrenfeucht–McNulty 1979; Zimin 1982), whose "ruler" structure ($`x_{1+\nu_2(p)}`$ at position $`p`$) is classical. The interval argument uses only the one-dimensional Helly property. What this writeup adds is the matching lower bound $`\mu(n,4)\ge2\mu(n-1,4)-1`$, hence the exact value $`2^{n-2}+1`$, and the midpoint rigidity of optimal words; the verification campaign (2026-12) found no earlier statement of either. The general-$`k`$ companion is an upper bound only.

## Reproducibility

The proof uses no computation (`computation_role: SANITY-ONLY`). From the repository root (Python 3 standard library, about 0.6 s):

```
python3 results/enumerative-combinatorics/wave-42-5-four-permutation-avoiding-words/checks/replay_four_permutation_avoiding.py
```

Expected output: the lines `n=2: exact minimum 2; …` through `n=7: exact minimum 33; explored 38088 automaton states` (a breadth-first search over words with symbols introduced in first-appearance order, storing for each 4-set the longest all-distinct suffix of the contracted projection, so the first word reaching all $`n`$ symbols is a shortest one), then `checked the recursive construction directly in all projections through n=12` and `verified the general concatenated construction for 4 <= k <= 7 and n <= 11`.
