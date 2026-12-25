# Audit C3 Lean replay

Run from the repository root:

```sh
bash formalization/replays/check-audit-c3-cold.sh
```

The final statement is `KiwiLean.AuditC3.sharp_ratio_kernel` in
[`AuditC3KernelChecked.lean`](../../../formalization/KiwiLean/AuditC3KernelChecked.lean).
It establishes the sharp ratio and the stated equality classification for all
finite connected graphs of order at least two.

The medium certificate uses four logarithm terms per check, with an explicit
geometric-tail bound. The packed integer implementation is proved equal to
the finite exact margin. All 744 reference profiles are checked with
`decide +kernel`. For the low certificate, the verified search prunes entire
families of sorted profiles when a monotone upper bound beats a lower bound
on their budgets. It checks the only equality profile separately.

The existing Python checker is an independent replay with the older tail
bound. It is not an input to Lean. The strict shell replay checks all 127
source hashes and rebuilds every module, including all 93 medium batches,
from an empty local olean directory with warnings as errors and
`--error=hasSorry`. All 79 axiom reports use only `propext`,
`Classical.choice`, and `Quot.sound`; the whole-closure scan rejects
`sorry`, `admit`, `native_decide`, and custom axioms. See the
[full ranked scope](../../../formalization/AUDIT-C3-SCOPE.md).
