# Degree 43 numerical residual audit

The checked strip, route and rectangle catalogues reduce the finite positive split-multiplicity target to a superset of 10,638 residual partitions. Exact weighted arithmetic checks all of them: 10,121 using the universal tail/Parseval envelope, 517 using exact signed character sums. The smallest fallback multiplicity is 540. The omitted HasTransfer filter can only reduce the required residual set. The native Lean degree is not complete; these arithmetic diagnostics are evidence for the certificate route, not a proof status upgrade.

Reproduce from the repository root:

```sh
python formalization/optional/s0047-finite-work/diagnostic-selective-finite-residual.py 43 formalization degree43.json
``
The accompanying JSON preserves the exact source and target result digests.
