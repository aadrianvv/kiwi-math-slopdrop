# R193: crosspolytope lower bound only

The [Lean file](KiwiLean/R193DiscreteSlicingLower.lean) checks the lower
example in [R193](../results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md).
It does not check the general upper bound, the minima reduction, or either
volume-range argument.

The proof uses the actual \(\ell_1\) unit ball in \(\mathbb R^n\). It
identifies this ball with the convex hull of the signed coordinate axes,
proves convexity, symmetry, compactness and nonempty interior, and checks
that its lattice points span the space. The actual standard grid is the
integer span of the coordinate axes; the proof identifies its points with
cast integer tuples, proves the cast is injective, and computes covolume one.

For a real linear section \(H\), the actual finite set
\(K\cap H\cap\mathbb Z^n\) has \(1+2\#\{i:e_i\in H\}\) points. These
included axes are independent, so a \(d\)-dimensional section has at
most \(2d+1\) lattice points. A coordinate section, spanned by lattice
vectors, attains the count. The actual closed ball has product Lebesgue
volume \(2^n/n!\), from the \(p=1\) case of the pinned finite
\(\ell_p\)-ball volume theorem.

Writing \(v=(\operatorname{vol}(K)/\operatorname{covol}(\mathbb Z^n))^{1/n}\),
the exact best factor for this body among \(d\)-dimensional sections at
exponent \(j\) is
\[
  \frac{2n+1}{v^j(2d+1)}.
\]
At \(d=n-j\) the displayed \((n/(2e))^j\) lower obstruction follows.
This is not a statement about the best upper constant for arbitrary
bodies.

Run the standalone file with the pinned Lean and Mathlib:


```sh
lake env lean -DwarningAsError=true --error=hasSorry KiwiLean/R193DiscreteSlicingLower.lean
```
