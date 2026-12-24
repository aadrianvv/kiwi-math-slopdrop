# R193: exact product test and all moderate volumes

Source: [R193 §1, (3) and the easy thresholds](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fbd11aa70792ef21f83c97d8dd8155b7314b6ed3/results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md#L42-L52) and [§2, the hard moderate-volume branch](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fbd11aa70792ef21f83c97d8dd8155b7314b6ed3/results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md#L63-L96).

`KiwiLean.R193EasyProduct.product_test_lattice_slice` proves the exact inequality `G(K) ≤ 2^(n−j) · 3^j · P · G(K∩H)`, where `P` is the product of the first `j` polar minima. The common kernel `H` has dimension `n−j` and is spanned by standard lattice vectors.

At each step choose the next independent normal at a witnessed radius strictly below `⌊aᵢ⌋+1`. Its pairing with a lattice point is an integer, so it still takes at most `2⌊aᵢ⌋+1` values. This proves the exact label bound without assuming that the infimum defining `aᵢ` is attained. Points with equal joint labels differ by the lattice in `H`. There are at most `2^(n−j)` parity classes per fiber; within one class, subtracting a fixed point and halving injects into `K∩H∩ℤⁿ`.

`moderate_volume_standard_lattice_slice` combines both easy branches with the existing hard collision argument. For every `1≤j<n` and `T = n · vol(K)^(1/n) ≤ 16^n`, it gives the source's `(6 · 2^16 · T)^j` factor. It assumes the reverse volume-product inequality on the actual body and its polar, not a supplied minima product, sample estimate, or product-case hypothesis.

Scope: this module proves neither the reverse volume-product theorem, the large-volume case, nor the transfer to arbitrary full lattices. The counts on both sides range over the entire indicated lattice sets.
