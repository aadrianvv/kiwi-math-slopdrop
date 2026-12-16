# R199: the parity phase certificate

This is a partial formalization of [the equal-products density and stability theorem](../results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md).

[The phase certificate](KiwiLean/R199/PhaseCertificate.lean) checks an independent proof of the first mathematical reduction. Assume all equal subset products have the same size parity. Then for each fixed power of the logarithm and each positive exceptional density, all sufficiently large N admit unit-circle prime labels whose completely multiplicative phase is within the specified inverse logarithmic power of −1 on all but that exceptional density of the input set. The size threshold is uniform in the set. This uses finite abelian Fourier inversion, a prime-coordinate restriction, and a large-prime cutoff.

The descent to real signs, sharp density, and stability are not asserted by this source. No full ranked badge is assigned.

```sh
lake build +KiwiLean.R199.PhaseCertificate:olean
```

## Control of the active primes

[The bounded-phase theorem](KiwiLean/R199/BoundedPhase.lean) adds
a dimension-free bound on the reciprocal mass of primes whose
unit-circle labels differ from 1 by more than (log N)⁻⁴. It applies
to sets of density at least 0.825 with equal subset-product parity
and at the same time gives approximation to −1 on all but εN
members for an arbitrary positive ε.

The proof uses first and second divisor moments, synchronized prime
windows, and a chain of overlapping rotated populations. It does
not assume the Halász estimate used by the manuscript. The passage
to real signs and the exact density and stability conclusions are
still open here.

Replay with `lake build +KiwiLean.R199.BoundedPhase:olean`.
