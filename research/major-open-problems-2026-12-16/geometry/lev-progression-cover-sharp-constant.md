# Lev's shortest progression-cover conjecture over a prime field

For an integer \(n\ge2\), let \(L_n(p)\) be the smallest length that always suffices to cover an \(n\)-element subset of the prime field \(\mathbb F_p\) by a single arithmetic progression with nonzero common difference. Length counts positions. For every fixed \(n\ge3\), with \(d=n-1\),
\[
L_n(p)\sim 2 n^{-1/d}p^{\,1-1/d}\qquad(p\to\infty,\ p\ {\rm prime}).
\tag{1}
\]
For \(n=2\) the exact length is \(L_2(p)=2\) (span one); in the span convention formula (1) holds also in this trivial case. For \(n\ge4\) one can also put an \(O_n(p^{-1/(4d^2)})\) relative error on (1), using a published quantitative form of Hecke equidistribution. In addition, the shortest covering span of a uniformly random \(n\)-set, divided by \(p^{1-1/d}\), converges in distribution to the first minimum of the range ball defined below on a Haar-random unimodular lattice (for \(n=2\) the deterministic law is immediate).

This answers V. F. Lev's conjecture from [Simultaneous Approximations and Covering by Arithmetic Progressions in \(\mathbb F_p\), JCTA 2000](https://doi.org/10.1006/jcta.1999.3034), as stated with the displayed exact normalization in [Croot–Lev, Open Problems in Additive Combinatorics, §7.8, p. 24](https://ecroot.math.gatech.edu/E2S-01-11.pdf#page=24). The Lev journal abstract identifies the equivalent centered-radius and covering-length formulations and credits the original affine-diameter question to Straus. Croot–Lev include \(n=2\) as trivial; since length versus span is an additive one and the scale diverges only for \(n\ge3\), that endpoint must be stated separately in the length convention. Lev's asymptotic upper bound in (1) and his sharp \(n=3\) asymptotic are prior; the new asymptotic lower bound concerns every fixed \(n\ge4\).

## 1. A progression window is a shortest lattice vector

The case \(n=2\) gives \(L_2(p)=2\), so suppose \(d\ge2\). Translate an \(n\)-set to \(\{0,a_1,\ldots,a_d\}\), with \(a=(a_1,\ldots,a_d)\) pairwise distinct and nonzero in every coordinate. Let \(W=\mathbb F_p a\) and
\[
\Gamma_W=\{x\in\mathbb Z^d:x\bmod p\in W\}=p\mathbb Z^d+\mathbb Z a,
\qquad
\|x\|_{\mathcal R}=\max(0,x_1,\ldots,x_d)-\min(0,x_1,\ldots,x_d).
\tag{2}
\]
Any integral lift of \(a\) can be used on the right. Let \(B=\{x:\|x\|_{\mathcal R}\le1\}\) and define \(\lambda_B(\Lambda)=\min_{0\ne v\in\Lambda}\|v\|_{\mathcal R}\). The shortest covering length of this set is exactly \(1+\lambda_B(\Gamma_W)\).

Indeed, a cover of length at most \(p\) and step \(h\ne0\), after multiplication by \(h^{-1}\), makes all the residues lie in one consecutive interval of that length modulo \(p\). Lift them into the interval and subtract from all the lifts the multiple of \(p\) that was the lift of the zero residue. The resulting vector is congruent to \(h^{-1}a\) and has range at most the length minus one. Conversely any lift congruent to a **nonzero** multiple of \(a\) gives such an interval, which after inversion of the multiplier is a progression cover of length range plus one. The shortest vector in \(\Gamma_W\) never belongs to \(p\mathbb Z^d\setminus\{0\}\), all of whose vectors have range at least \(p\): already choosing the representatives of \(a_i\) in \([0,p-1]\) gives a nonzero vector of range at most \(p-1\). This justifies the exact equality, not just an asymptotic equivalence.

## 2. The sharp lattice constant

The range is a norm, and the volume of its centrally symmetric unit ball \(B\) is \(d+1=n\). In the region where zero is the smallest entry of \((0,x_1,\ldots,x_d)\), the condition is simply \(x\in[0,1]^d\). In the region where \(x_i\) is the smallest entry, parameterize it by \(-x_i\in[0,1]\) and \(x_j-x_i\in[0,1]\), \(j\ne i\); this is another unit cube of volume one. The overlaps have zero volume. The lattice in (2) has determinant \(p^{d-1}\), so Minkowski's convex-body theorem gives
\[
\lambda_B(\Gamma_W)\le C_d p^{\,1-1/d},\qquad C_d=2(d+1)^{-1/d}. \tag{3}
\]
For unimodular lattices the maximum of \(\lambda_B\) is exactly \(C_d\). In fact
\[
\Lambda_*=(d+1)^{-1/d}\{z\in\mathbb Z^d:\textstyle\sum_{i=1}^d z_i=0\bmod (d+1)\}
\]
has determinant one and attains (3): an integral vector of nonzero range less than two has entries from \(\{0,1\}\) or \(\{-1,0\}\), so its sum cannot be a multiple of \(d+1\); the integral vector \(e_1-e_2\) shows the range two is attained before scaling. This proves the critical determinant of \(B\) is \(|B|/2^d\).

## 3. The prime-index points approach the critical lattice

As \(W\) ranges over all lines of \(\mathbb F_p^d\), the lattices
\[
\Lambda_W=p^{-(d-1)/d}\Gamma_W
\]
are exactly the normalized Hecke neighbors of \(\mathbb Z^d\) of elementary divisor type \((1,p,\ldots,p)\). For the equality of the two families, reduction modulo \(p\) gives the one-dimensional image \(W\), and conversely a lattice of this Smith type contains \(p\mathbb Z^d\) and has that one-dimensional image. Equivalently the dual lattices are precisely \(p^{-1/d}\{b\in\mathbb Z^d:a\cdot b=0\bmod p\}\), the normalized sublattices of index \(p\). These two equivalent descriptions avoid any conditioning on a particular affine window or any restriction to special primes.

The normalized counting measures on these Hecke sets tend weakly to Haar probability on the space of unimodular lattices. An exact reference with the Smith type and normalization stated expressly is Einsiedler–Mozes–Shah–Shapira, [Equidistribution of primitive rational points on expanding horospheres, §5, Theorem 5.3](https://arxiv.org/pdf/1305.2678#page=23). The ratio of the largest and smallest divisors here is \(p\to\infty\), and their theorem applies along the entire prime sequence (it uses the earlier Hecke-point equidistribution of Clozel–Oh–Ullmo and Eskin–Oh).

The inadmissible lines are those lying in one of the finitely many hyperplanes \(a_i=0\) or \(a_i=a_j\). They form \(O_n(p^{d-2})\) of the \(1+p+\cdots+p^{d-1}\) lines, hence a proportion \(O_n(1/p)\). Every open neighborhood of \(\Lambda_*\) has positive Haar measure and meets the **admissible** Hecke sets for every sufficiently large prime. The map \(\lambda_B\) is continuous: locally write lattices as \(g\Lambda_0\) with \(g\) close to the identity, then \((1-\epsilon)\|v\|_{\mathcal R}\le\|gv\|_{\mathcal R}\le(1+\epsilon)\|v\|_{\mathcal R}\) uniformly in \(v\). So the largest admissible first minimum tends to \(C_d\), proving (1). For the random-set assertion, a uniform ordering and translation by the first element makes \(a\) uniform over the vectors with distinct nonzero coordinates. Each admissible projective line contributes its same \(p-1\) vectors, and the same weak convergence and continuity give the claimed law.

## 4. A power-saving error for \(n\ge4\)

Use the coordinate convention of El-Baz–Lee–Strömbergsson, [Effective equidistribution of primitive rational points on expanding horospheres, §4, (4.1), (4.5), Proposition 4.2](https://arxiv.org/pdf/2212.07408#page=11), with their block parameter equal to \(d-1\). Their quotient uses row lattices; transposing converts it to the preceding convention, with the same normalized Haar measure. At the identity, the Hecke operator for \(D_p=p^{-(d-1)/d}\operatorname{diag}(1,p,\ldots,p)\) is precisely the preceding normalized counting average. Thus for each fixed \(\varepsilon>0\) it differs from Haar integration by \(O_{d,\varepsilon}(p^{-1/2+\varepsilon}S_{2,D/2+\varepsilon}(f))\), where \(D=d^2-1\) and the Sobolev norm is (1.9)–(1.11) of their paper. This is used only for \(d\ge3\).

Take a nonnegative smooth bump of height at most one supported in a radius \(r\) coordinate ball at \(\Lambda_*\), by dilating one fixed nonzero bump in a fixed smooth local chart. Its Haar integral is \(\asymp_d r^D\), and its order-\(k\) \(L^2\) Sobolev norm is \(O_d(r^{D/2-k})\); boundedness of the coordinate coefficients of the invariant derivatives on the fixed chart suffices. For \(\varepsilon=1/16\) this gives the safe bound \(S_{2,D/2+\varepsilon}(f)=O_d(r^{-1})\) by the interpolation definition, or by rounding the order up. With \(r=p^{-1/(4d^2)}\), the Hecke error is \(o(r^D)\), since its ratio to \(r^D\) is bounded by \(O_d(p^{-1/2+1/16}r^{-(D+1)})=O_d(p^{-3/16})\). The mass of inadmissible points is also \(o(r^D)\); hence the radius \(r\) ball contains an admissible Hecke point for all sufficiently large primes. Norm comparison for \(g=I+O(r)\) gives \(\lambda_B(\Lambda_W)\ge C_d-O_d(r)\). Together with (3) and the additive one in the length convention this proves the stated error.

**Priority checkpoint.** Lev already proved the order of magnitude and the sharp upper constant, and the \(n=3\) asymptotic. Rødseth is an earlier contributor to the affine-image covering length formulation (as distinct from counting span). [Robert Kadlec, Shortest Progression Windows for Three Residues, Hexagon 2611.01310](https://hexagonmath.org/pdf/2611.01310v2) uses a two-dimensional hexagonal norm and studies composite moduli, where noninvertible steps and primitive visibility matter; it credits the sharp three-residue prime constant to Lev and does not establish (1) for \(n\ge4\). The Hecke equidistribution itself is a published input; the new application is to the exact all-\(n\) critical-range constant and associated covering law. Targeted searches for the conjecture, Straus–Rødseth–Lev affine diameter, Hecke arguments for covering by progressions and the indexed Kiwi/Cinna/EulerSolve/Hexagon collections revealed no prior derivation of the fixed-\(n\ge4\) asymptotic. No claim is made for growing \(n\) or for general composite moduli.