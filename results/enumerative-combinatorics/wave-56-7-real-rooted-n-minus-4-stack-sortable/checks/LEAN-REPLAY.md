# Lean replay for the West diagonal

From the repository root, run

```sh
bash formalization/replays/check-wave56-7.sh
python3 results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/checks/west-n-minus-4-verify.py
```

The entry point replays the finite premise `WestFiniteCheck` by comparing the exact dyadics embedded in Lean with the published certificate and checking the integer recurrence, ordering, palindromicity and signs. Lean proves that this predicate gives the full root count for every size 6 through 129. It then builds the dependencies, rechecks each Wave 56.7 source with warnings as errors, and audits the axiom reports. The Python verifier independently checks the 4,092 dyadic evaluations in the 124 certificate rows. Its Eulerian coefficients use an explicit sum; the Lean coefficients come from the largest-letter insertion recurrence.

`westDescentPoly n t` enumerates the permutations sorted after `t` passes and counts their descents. The base cases use this definition directly. At size four the polynomial is one. At size five it is `X⁴+10X³+20X²+10X+1`, with four distinct negative roots.

The theorem `west_diagonal` concerns precisely the `t=n−4` diagonal. Its `DistinctNegativeRoots` conclusion includes the degree, the real root multiset cardinality, its lack of repetitions and strict negativity of every root. The method above the finite cutoff applies for `m=n−2≥128`, hence begins at `n=130`.

`ZhangKitaevFormula` is the coefficient identity from Theorem 2 for actual West stack-sortable permutations and the ordinary permutation descent polynomials, valid for all `n≥6`. The Lean development treats the published enumeration theorem as an explicit premise. [Zhang–Kitaev, Theorem 2](https://arxiv.org/html/2503.22067v3#Thmtheorem2)

Real-rootedness of the neighboring `n−3` diagonal is prior work. [Earlier diagonal and Eulerian interlacing](https://arxiv.org/html/2611.37621v1#S4)

Lean derives both consecutive and positive two-step Eulerian interlacing from the recurrence. The final analytic theorem has no interlacing hypothesis.
