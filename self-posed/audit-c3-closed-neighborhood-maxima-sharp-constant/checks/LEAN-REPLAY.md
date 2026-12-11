# Audit C3 Lean replay

Run from the repository root:

```sh
bash formalization/replays/check-audit-c3-kernel.sh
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
bound. It is not an input to Lean. The shell replay builds the medium proof
files in small groups to limit peak memory.
