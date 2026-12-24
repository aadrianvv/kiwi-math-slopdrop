# R193: the total-minima endpoint without Minkowski II

This module proves the final upper bound in [(2), lines 37–41](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fbd11aa70792ef21f83c97d8dd8155b7314b6ed3/results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md#L37-L41), not the sharper Minkowski II intermediate inequality. It then supplies both geometric inputs for the [moderate-volume hard product branch](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/fbd11aa70792ef21f83c97d8dd8155b7314b6ed3/results/discrete-geometry-and-tilings/r193-sharp-discrete-slicing/PROOF.md#L63-L96) in the actual standard lattice.

Write \(C=K^\circ\), \(V=\operatorname{vol}(K)\), \(U=\operatorname{vol}(C)\), and \(P=\prod_i a_i\), with the previously defined genuine successive minima. Fix \(0<c<1\). At sufficiently large \(t\), the unit cell lies in \((1-c)tC\). Taking coordinate floors sends every point of \(ctC\) into \(tC\cap\mathbb Z^n\); subtracting the floor leaves a fractional point in the unit cell. Thus the unit-volume cells at those lattice points cover \(ctC\), and
\[
(ct)^n U\le \#(tC\cap\mathbb Z^n)\le (4t)^n/P.
\]
The second inequality is the first, dyadic inequality of (5), applied in the full-dimensional space with every minimum below \(4t\). That earlier theorem is independent of the total-minima estimate and of (4), so the argument is not circular. No lattice-point asymptotic or compactness limit is used.

Take \(c=3/\pi\). The external reverse-volume inequality \(VU\ge\pi^n/n!\) gives \(P\le(4/3)^n n!V\). Pairing the factors \(i+1\) and \(n-i\) gives \(n!\le((n+1)/2)^n\), hence \(P\le n^nV=T^n\) for \(n\ge2\). The same external inequality gives \(U\ge(2/T)^n\), which feeds the previously proved sample-size bound. Here \(T=nV^{1/n}\) is defined from the actual volume, not supplied as a free scale.

`moderate_volume_lattice_slice_of_reverse_volume_product` returns a lattice-generated section of dimension \(n-j\) with the exact \((6\cdot2^{16}T)^j\) bound in the moderate-volume hard product branch, assuming the actual reverse-volume inequality. This file does not prove that external reverse-volume theorem, the separate product branch, §3, or the arbitrary-lattice normalization.
