# R400: bounded cyclic-word certificate

This file accompanies [the Goldberg proof, §1](../../../results/analysis-probability-and-optimization/r400-goldberg-holomorphic-constant/PROOF.md#1-statement-and-reduction-to-two-words).
It formalizes the finite **word census** only. The hypotheses of
`classifyCyclicWords` are already that the word has length at most seven,
is cyclically reduced, has positive exponent sums with the \(A\)-sum
strictly larger, and has integer matrix trace of absolute value at most
14. The theorem supplies a cyclic rotation in the following table, with
the stated **signed** trace:

| Word | Signed trace | Exponent sums |
| --- | ---: | --- |
| \(AAB\) | \(-6\) | \((2,1)\) |
| \(AAAB\) | \(-10\) | \((3,1)\) |
| \(AAAAB\) | \(-14\) | \((4,1)\) |
| \(AABAB\) | \(10\) | \((3,2)\) |
| \(AABABAB\) | \(-14\) | \((4,3)\) |

## What connects the computation to the proof?

The entrywise update is right multiplication by
\(A=\begin{pmatrix}1&2\\0&1\end{pmatrix}\),
\(B=\begin{pmatrix}1&0\\-2&1\end{pmatrix}\), or their inverses.
`integerTrace_eq_matrixTrace` verifies this link for an arbitrary word,
and `trace_rotate` verifies preservation of the signed trace.
The word generator discards a prefix branch as soon as it would introduce
adjacent inverse letters. Its completeness lemma proves that it retains
every word without such a pair; the final filter additionally checks the
last-to-first pair. The lexicographic comparison uses the same order as
the Python script: \(A < B < A^{-1} < B^{-1}\). No primitivity assumption
is used.

`computedCensus_eq` is proved by kernel reduction of finite equalities by
length. Unlike merely replaying a list equality, the exported
classification theorem transfers that computation to any word satisfying
the stated mathematical hypotheses.

The Schwarz–Pick bound, the external word-length reduction, winding,
Fourier and majorant estimates, and the final holomorphic inequality and
extremizers are **not** Lean results here. The original Python replay also
checks other numerical assertions; those checks are independent of this
Lean chapter.

## Replay

From the repository root:

~~~sh
(cd formalization && lake env lean --error=hasSorry -DwarningAsError=true KiwiLean/R400/WordCertificate.lean)
python3 results/analysis-probability-and-optimization/r400-goldberg-holomorphic-constant/checks/general.py
~~~

Do not run the Python script with `-O`, which would disable assertions.
