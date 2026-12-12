> **ID:** `Wave 12.2` · **Category:** Partial Theorem
> **Field:** Permutations, words and enumeration · **Source Year:** 2024
> **Target / Source:** [Archer–Laudone (2024 preprint/2025 journal), Question 6](https://arxiv.org/pdf/2407.06338#page=20)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Two atoms at lengths 12 and 13 are checked; a hybrid checks strictness at 12, not the infinite extension. [Lean scope and replay](../../formalization/SCOPES.md).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-12-2.md)

---

# A period-two atom of length twelve (in fact, a pair)

**Source:** [Archer–Laudone, 2024 preprint, §6, Question 6.1 and
Proposition 6.2](https://arxiv.org/pdf/2407.06338#page=20), published 2025
as Question 33 and Proposition 34 of K. Archer and R. Laudone, *Pattern avoidance and the
fundamental bijection*, Electron. J. Combin. 32(4) (2025) #P4.19,
[doi:10.37236/13748](https://doi.org/10.37236/13748).
Their map $`\theta`$ erases the parentheses in cycle form with each
cycle starting at its largest value and the cycles sorted by increasing
maximum. Let $`f_n=\#\{\pi\in S_n:\theta^2(\pi)=\pi\}`$.
They give $`f_n\ge f_{n-1}+f_{n-2}+2f_{n-4}+2f_{n-9}`$
and raise the possibility that this is sharp.

**The proposed sharpness is false**: in one-line notation, take

```math
a=(3,6,11,9,7,10,4,12,8,5,2,1),\qquad
b=(12,1,3,11,2,6,10,5,7,4,9,8).
```

The standard cycle form of $`a`$ is the single cycle with entries
$`b`$ in order, hence $`\theta(a)=b`$. The standard cycle form of
$`b`$ is $`(3)(6)(11,9,7,10,4)(12,8,5,2,1)`$, so
$`\theta(b)=a`$. Neither has a nonempty proper prefix whose entries
are the first integers: for $`b`$ the first entry is 12; for $`a`$
the prefix maxima are $`3,6,11,11,11,11,11,12,12,12,12`$.
Thus both are direct-sum indecomposable.

As in the source, $`\theta`$ preserves the unique direct-sum
atom decomposition and acts independently on the atoms. The new
possible final atoms have size 12, disjoint from all four sizes
in the original lower bound. Consequently for every $`n\ge12`$,

```math
f_n\ge f_{n-1}+f_{n-2}+2f_{n-4}+2f_{n-9}+2f_{n-12}.
```

In particular the old bound is strict at every $`n\ge12`$, not just
where the first counterexample was found. The two displayed
permutations certify this without a computer.

The exact finite screen through length 12 reproduces all shorter
atoms in the source and finds just the two displayed atoms at 12.
The exact count is $`f_{12}=937`$ versus $`935`$ from equality in
the original recurrence. In the search, writing
$`b=\theta^{-1}(a)`$, the last letter of $`b=\theta(a)`$ is
$`a^{-1}(n)`$; the successor of $`n`$ in the word $`a`$ is $`b(n)`$
when $`n`$ is not last. Therefore if $`a_i=n`$, necessarily
$`a_{i+1}=i`$. The symmetrical check after recovering $`b`$
is equally necessary. Reject a proper prefix closed on its alphabet,
then check the exact inverse twice. There is also a separate short
forward replay for the displayed cycles.

This settles the suggested exact recurrence negatively, not the
whole enumeration in Question 6.1. The source's proposition (the
inequality) remains true. A related research registry entry concerns
pattern-restricted iterates in §5, not this unrestricted problem.
Searches for the exact witness and any follow-up to §6 did not
find prior publication of this pair. That is not certified priority.

## Second atom pair at length 13

An exact continuation found the two permutations
`(9,3,10,12,7,13,6,4,11,5,8,2,1)` and
`(13,1,9,11,8,4,12,2,3,10,5,7,6)`. The first has a single
cycle with entries of the second in order. The second has cycles
`(9,3)(10)(12,7)(13,6,4,11,5,8,2,1)`. The first permutation's
prefix maxima are strictly above the corresponding proper prefix
lengths; the other starts with 13. Thus this adds a further
term $`2f_{n-13}`$ for $`n\ge13`$. The exact replay finds
just this pair of atoms at 13, so $`f_{13}=1747`$.

## Prior work and what is new

The lower bound, the reduction to direct-sum atoms (θ acts atom by atom and preserves
indecomposability, the source's Lemma 2.1), the atoms of sizes 1, 2, 4, 9 and the values
$`f_n`$ for $`n\le11`$ are Archer–Laudone's; they write that the inequality may be sharp and
that this would follow if no atoms of size $`\ge10`$ existed. This writeup adds the two atom
pairs of sizes 12 and 13, hence the strengthened inequality and strictness for every
$`n\ge12`$, and the exact values $`f_{12}=937`$, $`f_{13}=1747`$. No earlier record of these atoms
or values was found (arXiv, OEIS: no sequence with the source's values, Zenodo). Z. He's Zenodo
note [10.5281/zenodo.25033302](https://doi.org/10.5281/zenodo.25033302) (created 10 Dec 2026)
gives a general coefficient-extraction formula for $`\#\{\theta^k(w)=w\}`$ but no values,
atoms or statement about sharpness; it is a different result. The exact enumeration asked in
Question 6.1 is not solved here.

## Reproducibility

Exhaustive replay: [`checks/count_theta2_fixed.cpp`](checks/count_theta2_fixed.cpp), commands and
expected output in [`checks/REPLAY.md`](checks/REPLAY.md) (added in the verification campaign). The
headline needs only the two displayed atoms (checked by hand above and in Lean); the exact values
and the uniqueness of the atom pairs at 12 and 13 rest on that computation.
