# R199: the parity phase certificate

This is a partial formalization of [the equal-products density and stability theorem](../results/number-theory-and-additive/r199-erdos-786-finite-product-density/PROOF.md).

[The phase certificate](KiwiLean/R199/PhaseCertificate.lean) checks an independent proof of the first mathematical reduction. Assume all equal subset products have the same size parity. Then for each fixed power of the logarithm and each positive exceptional density, all sufficiently large N admit unit-circle prime labels whose completely multiplicative phase is within the specified inverse logarithmic power of −1 on all but that exceptional density of the input set. The size threshold is uniform in the set. This uses finite abelian Fourier inversion, a prime-coordinate restriction, and a large-prime cutoff.

The active-prime control, descent to real signs, sharp density, and stability are not asserted by this source. No full ranked badge is assigned.

```sh
lake build +KiwiLean.R199.PhaseCertificate:olean
```
