# Lean replay for the West diagonal

From the repository root, run

```sh
bash formalization/replays/check-wave56-7.sh
python3 results/enumerative-combinatorics/wave-56-7-real-rooted-n-minus-4-stack-sortable/checks/west-n-minus-4-verify.py
```

The entry point checks agreement between the bundled dyadics and the Lean data, builds the headline, and audits the axiom reports. Lean proves `westFiniteCheck_verified` for all 124 certificate rows and 4,092 test points. The coefficient generator proposes integer lists; the kernel checks each list against the Eulerian recurrence and the six shifted terms and verifies the exact signs by integer arithmetic. The certificate enables warnings as errors in its source, so the script imports it after the build to avoid a second expensive verification. All remaining sources are checked separately with warnings as errors.

The Python verifier independently reconstructs the Eulerian coefficients using an explicit sum. It is an additional replay. The Lean theorem needs no external numerical premise.

`westDescentPoly n t` enumerates the permutations sorted after `t` passes and counts their descents. The base cases use this definition directly. At size four the polynomial is one. At size five it is `X⁴+10X³+20X²+10X+1`, with four distinct negative roots.

The unconditional theorem `west6_formula_diagonal` proves the result for the explicit six-scaled coefficient polynomial at every size ≥6. The theorem `west_diagonal` concerns precisely the `t=n−4` diagonal. Its `DistinctNegativeRoots` conclusion includes the degree, the real root multiset cardinality, its lack of repetitions and strict negativity of every root. The method above the finite cutoff applies for `m=n−2≥128`, hence begins at `n=130`.

`ZhangKitaevFormula` is the coefficient identity from Theorem 2 for actual West stack-sortable permutations and the ordinary permutation descent polynomials, valid for all `n≥6`. The Lean development treats the published enumeration theorem as an explicit premise. [Zhang–Kitaev, Theorem 2](https://arxiv.org/html/2503.22067v3#Thmtheorem2)

Real-rootedness of the neighboring `n−3` diagonal is prior work. [Earlier diagonal and Eulerian interlacing](https://arxiv.org/html/2611.37621v1#S4)

Lean derives both consecutive and positive two-step Eulerian interlacing from the recurrence. The final analytic theorem has no interlacing hypothesis.
