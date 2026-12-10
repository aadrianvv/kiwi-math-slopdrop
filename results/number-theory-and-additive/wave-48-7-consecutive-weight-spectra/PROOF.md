> **ID:** `Wave 48.7` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2018
> **Target / Source:** [MathOverflow 316143](https://mathoverflow.net/q/316143)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. A rational counterexample and exceptional one-hole family are checked; other multiplicities are not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.

---

# Consecutive weights on an arithmetic progression: the one-hole classification

**Full negative answer to [Zhi-Wei Sun, MathOverflow 316143 (2018)](https://mathoverflow.net/questions/316143/on-the-set-sum-k-1n-lambda-ka-k-a-1-ldots-a-k-textare-distinct-ele), with an exact spectrum theorem.** Let $`w_1\le\cdots\le w_N`$ be integers with consecutive differences $`0`$ or $`1`$. As $`\pi`$ runs through all permutations of $`\{1,\ldots,N\}`$, the values $`\sum_i w_i\pi(i)`$ fill their entire integer range, **except** when there are exactly three distinct weights and each extreme occurs once. In that case the range has exactly one hole, at its midpoint.

For Sun's restricted assignment from an arithmetic progression of length $`N\ge n`$, pad the weight vector with $`N-n`$ zeros. If $`\lambda_1=1`$, the padded vector is still consecutive, so the theorem applies. Over the rationals, a nonzero step just dilates the result and a translation just moves it. There are exactly two exceptional patterns with $`\lambda_1=1`$: $`N=n\ge4`$ with weights $`(1,2,\ldots,2,3)`$, or $`N=n+1`$ with weights $`(1,\ldots,1,2)`$. In each, Sun's proposed lower bound over $`\mathbb Q`$ is precisely the interval length including the missing point, so it fails by one. For example $`n=3`$, $`A=\{1,2,3,4\}`$ and weights $`(1,1,2)`$ attain $`7,8,9,11,12,13`$, not the seven values predicted. This is not the earlier $`n=2`$ obstruction for the separate weights-$`1,\ldots,n`$ conjecture.

## Width and endpoint overlaps

Write $`W=\sum_{i<j}(w_j-w_i)`$, the difference between largest and smallest scores by the rearrangement inequality. Translating all the weights leaves the question unchanged, so put $`w_1=0`$ and $`w_N=H`$. Reversing the assigned values sends scores to their reflections about the midpoint. Complementing the weights $`w\mapsto H-w`$ swaps the extreme weights and preserves the spectrum up to reflection.

Fix one copy of the largest weight and assign it either $`1`$ or $`N`$. After removing it, the two remaining assignment sets are $`[2,N]`$ and $`[1,N-1]`$. Thus if the smaller weight vector has an interval spectrum, these produce two intervals of the same width $`W-L`$, with lower endpoints differing by

```math
L=L_{\max}=\sum_i(H-w_i).
```

They include the original two endpoints and they meet or touch as integer intervals whenever $`W\ge 2L_{\max}-1`$. The same fact holds for removing the smallest weight with $`L_{\min}=\sum_i w_i`$. In particular, if either deletion gives an interval and its $`L`$ is the smaller one, $`W\ge NH-1`$ is enough since $`L_{\min}+L_{\max}=NH`$.

If the $`H`$ cut positions between weight levels are $`c_1,\ldots,c_H`$, then $`W=\sum_{j=1}^H c_j(N-c_j)`$. Each term is at least $`N-1`$, and each cut not at $`1`$ or $`N-1`$ contributes another at least $`N-3`$. Hence

```math
W\ge (N-1)H+(H-2)(N-3)\quad(H\ge2).
```

## Induction

The cases $`H=0`$ and $`H=1`$ follow directly. For $`H=1`$ the varying part is the sum of a fixed number of distinct members of $`[N]`$: start with the smallest subset and increment its ordered coordinates one at a time until reaching the largest, increasing total by one. For $`H=2`$ with both endpoints singletons the score is a constant plus $`x-y`$ for distinct $`x,y\in[N]`$, giving exactly the one missing center.

In all other cases, use induction on $`N`$ and the endpoint-removal argument.

- If $`H\ge4`$, removal of either extreme still leaves at least four distinct weight levels, so neither deletion is exceptional. The width bound gives $`W\ge NH-1`$ because $`N\ge H+1`$ and $`(H-2)(N-3)\ge H-1`$.
- If $`H=3`$ and $`N\ge5`$, the same width inequality holds. If a deletion is exceptional, by reflection assume deletion of the minimum is exceptional. The multiplicities of levels $`0,1,2,3`$ must be $`(1,1,N-3,1)`$. Deleting the maximum leaves a nonexceptional vector. For this deletion $`L_{\max}=N+2`$ and $`W=4N-6\ge2L_{\max}-1`$. If neither is exceptional, use the smaller $`L`$.
- If $`H=2`$ and the original is nonexceptional, at least one of the two cuts is internal, so $`W\ge3N-5\ge2N-1`$ for $`N\ge4`$. If an extreme deletion is exceptional, up to reflection the multiplicities are $`(2,N-3,1)`$, with the deletion of the minimum creating the exception. Instead delete the maximum. This gives a two-level vector and $`L_{\max}=N+1`$, $`W=3N-5`$, so the overlap works for $`N\ge6`$. Otherwise both deletions give intervals and the smaller $`L`$ works.

The three small base patterns needed above are shown below, listing assigned values for every score through the midpoint; reflection supplies the remainder.

| Weights | Scores in order | Assigned value tuples |
|---|---|---|
| (0,1,2,3) | 10 through 15 | 4321, 4312, 3412, 4213, 4123, 3142 |
| (0,0,1,2) | 4 through 7 | 4321, 4312, 3241, 4213 |
| (0,0,1,1,2) | 7 through 12 | 54321, 54312, 54213, 43512, 53214, 52314 |

This completes the proof for all $`N`$. The range length for the padded assignment is Sun's proposed bound before the $`p(F)`$ truncation, by rearrangement; thus removing the midpoint gives the two infinite counterexample families as claimed.

**Complements and prior scope.** Even on rational progressions, if $`\lambda_1>1`$ and $`N>n`$, the padded weights have an initial gap and the classification does not apply; the literal conjecture also permits arbitrarily large common shifts of the positive weights when their consecutive differences include one, which can make its proposed bound in characteristic zero exceed the finite number of assignments. The substantive result above instead uses normalized weights and identifies every exceptional normalized pattern on progressions. The weights $`1,\ldots,n`$ on $`[n]`$ are a classical studied spectrum (including the old $`n=3`$ hole); this entry concerns arbitrary consecutive weight multiplicities and the exact exceptional form. [Distinct permutation dot products](https://arxiv.org/abs/2601.12445) concerns lower bounds for distinct real sets rather than the exact multiplicity spectrum of this theorem. No exact matching prior classification or public proof located; the nearby MO316142 counterexample is different and not scored here.
