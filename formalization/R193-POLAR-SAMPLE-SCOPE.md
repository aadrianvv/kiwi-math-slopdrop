# R193: the polar sample-size lower bound

This module proves the actual lattice-counting average in [R193 §2, lines 69–73](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fbd11aa70792ef21f83c97d8dd8155b7314b6ed3/results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md#L69-L73) and uses it in the moderate-volume hard-case proof.

Let \(A=(R/2)K^\circ\). In the standard lattice, the fundamental region is the product of \([0,1)\) in each coordinate and has actual Lebesgue volume one. At a fixed real point \(x\), a lattice index \(z\) contributes if \(x-z\in A\). If at least one index \(z_0\) contributes, the other indices inject into the difference sample by \(z\mapsto z_0-z\). Convexity and symmetry give \(A-A\subseteq RK^\circ\), and the previous exact lattice enumeration identifies the full finite sample in this dilate. Integrating the finite count over the fundamental region yields
\[
(R/2)^n\operatorname{vol}(K^\circ)\le\#(RK^\circ\cap\mathbb Z^n).
\]
The proof does not need to choose a translate achieving the average.

For \(R=DT\), the explicit source input \(\operatorname{vol}(K^\circ)\ge(2/T)^n\) gives \(\#(RK^\circ\cap\mathbb Z^n)\ge D^n\). The theorem `moderate_volume_actual_slice_of_total_product_and_polar_volume` feeds the sample-size result into the earlier low-rank covering and collision proofs. It counts the complete real lattice sets, with a central section of dimension \(n-j\) in the moderate-volume hard product branch.

The proof does not derive the cited reverse volume-product lower bound or the aggregate polar minima product bound. It also does not prove integer generators for the final central section, arbitrary-lattice normalization, the separate product branch, §3, or the full R193 upper theorem.
