# Shared-axis interpolation from a lattice multitile

The [one-period cyclic argument](riesz-cyclic.md) extends to arbitrary finite multiplicity. In place of the incidence matrix of a run of intervals, the relevant columns are the elementary relations when a basis of \(m\) character vectors exchanges one member. The construction combines the periodization method for [lattice multitiles](https://arxiv.org/abs/1305.2632) with the small spectral perturbation and triangular interpolation of [Debernardi–Lev](https://arxiv.org/pdf/1907.04561#page=7).

## 1. Statement

Let \(A\subset\mathbb R^p_x\times\mathbb R_t\) and \(Q\subset\mathbb R^q_y\times\mathbb R_t\) be bounded measurable domains with interval fibres
\[
 A=\{(x,t):x\in X,\ \alpha(x)\le t\le\beta(x)\},\quad
 Q=\{(y,t):y\in D,\ \ell(y)\le t\le r(y)\}
\]
over bounded measurable sets X and D, with bounded measurable endpoints and positive lengths almost everywhere. Assume:

* A multitiles at a positive integer level m by a full-rank lattice with a nonzero vertical vector;
* X, D, and Q admit exponential Riesz bases, with frequency sets \(\Gamma_X,\Gamma_D,\Sigma_Q\).

Then an exponential Riesz basis exists on
\[
 K=\{(x,y,t):x\in X,\ y\in D,\ \alpha(x)+\ell(y)\le t\le \beta(x)+r(y)\}.
\]
For convex bodies this is Minkowski addition with the vertical axis shared, all other coordinates independent. There is no upper bound on the multiplicity or on the ratio of the fibre lengths to a primitive vertical period. A Riesz basis on X is an assumption, not an inference from multitiling of A.

Extend a primitive vertical lattice vector of length T to a lattice basis and change x coordinates linearly to put the lattice in the form
\[
 L=\{(h,T(\zeta\cdot h-k)):h\in\mathbb Z^p,\ k\in\mathbb Z\}
\]
for some \(\zeta\in\mathbb R^p\). Such a primitive vector exists by discreteness, and projections of the other basis vectors form a real basis. Frequency coordinates are transformed by the inverse transpose.

Choose \((\theta,\omega)\in\mathbb R^p\times\mathbb R\) such that its character separates all points of L; avoid the countably many hyperplanes on which its pairing with any nonzero member of L is an integer. Let \((\theta_j,\omega_j)=j(\theta,\omega)\), \(0\le j<m\). Move each last coordinate of \(\Sigma_Q\) by at most \(\epsilon>0\) to distance at least \(\epsilon\) from
\[
 \mathcal Z=\bigcup_{j=0}^{m-1}(\omega_j+T^{-1}\mathbb Z).
\]
This is possible for \(\epsilon\) sufficiently small: the m residues are distinct by separation on the vertical lattice. The perturbed set \(\Sigma'\) still gives a Riesz basis for Q. Indeed if \(|t|\le R\) there and S is the original synthesis isomorphism, expanding the perturbing phases into their power series gives
\(\|S'-S\|\le\|S\|(e^{2\pi R\epsilon}-1)\), made smaller than \(\|S^{-1}\|^{-1}\).

Our frequency set is the disjoint union of
\[
 \begin{split}
 \Lambda_0={}&\{(a-n\zeta+\theta_j,\gamma,n/T+\omega_j):
    a\in\mathbb Z^p,\ n\in\mathbb Z,\ \gamma\in\Gamma_D,\ 0\le j<m\},\\
 \Lambda_1={}&\{(\kappa,\eta,\lambda):
    \kappa\in\Gamma_X,\ (\eta,\lambda)\in\Sigma'\}.
 \end{split}                                                         \tag{1}
\]
All Fourier analyses use the negative exponential sign. A bounded analysis isomorphism proves the desired result by taking adjoints. Analysis on K at \(\Lambda_1\) is bounded: Riesz frequency sets on bounded domains are uniformly separated by testing the lower synthesis bound on coefficients \(1,-1\). Their product is therefore separated, and the standard Bessel estimate on bounded sets follows by majorizing the indicator by a nonnegative smooth compactly supported function, using rapid Fourier decay and packing to bound absolute Gram row sums.

## 2. Fibres and elementary exchanges

Fix almost every \(s\in C=[0,1)^p\). Write \(\mathcal H=\{h\in\mathbb Z^p:s+h\in X\}\), a subset of a fixed finite list, and write \(\alpha_h=\alpha(s+h)\), \(\beta_h=\beta(s+h)\). A slot \(i=(h,k)\in\mathcal H\times\mathbb Z\) has shift
\[
 \Delta_i=T(k-\zeta\cdot h),\quad
 A_i=\alpha_h+\Delta_i,\qquad B_i=\beta_h+\Delta_i .
\]
The intervals \([A_i,B_i]\) cover the line with multiplicity m almost everywhere by the lattice hypothesis and Fubini. Slot i has a character column
\[
 b_i=\left(e^{-2\pi i(\theta_j\cdot h-\omega_j\Delta_i)}\right)_{0\le j<m}.
\]
Any m distinct slots give a basis of \(\mathbb C^m\), by the Vandermonde determinant and the choice of character. Incrementing every k by one multiplies each column by the same invertible diagonal matrix
\(U=\operatorname{diag}(e^{2\pi i\omega_j T})\).
All active bases, including those below during an exchange, have uniformly bounded inverses. Indeed all their intervals contain a common point; shifting this point to \([0,T)\) leaves only a finite list of possible slots by the uniform endpoint bounds, and the common matrix power of U is unitary.

At every endpoint there are equally many starts and ends since the multiplicity on both sides is m. Order the starts and the ends separately by a fixed ordering of h, and pair them in that order. At a common endpoint perform the exchanges sequentially in the given order, each removing one ending slot and inserting one starting slot. No ambiguity arises from a start and end with the same h: slots include k, and the lengths are positive. The convention commutes with period shift. The active set immediately before any elementary exchange has m elements; at a simultaneous endpoint such an intermediate set need not occur on an open interval.

Index exchanges by their incoming slots i, so their positions are \(A_i\). Define the finitely supported relation vector \(R_i\) on slots by
\[
 R_i(i)=1,\qquad \sum_l R_i(l)b_l=0,
\]
with its remaining support contained in the m slots active immediately before the exchange. This is well-defined by the preceding basis property. All entries are uniformly bounded, the possible coefficients belong to a finite list, and \(R_{i+1}(l+1)=R_i(l)\) where \(+1\) means increment k only. The last assertion follows since the column relations are unchanged under simultaneous multiplication by U. All choices depend measurably on s: on any bounded coordinate interval only finitely many slots can occur, and all comparisons are measurable.

## 3. The periodization map and its kernel

For \(s\in C,\ y\in D,\ u\in[0,T)\), write \(f_i=f(s+h,y,u-\Delta_i)\), extending f by zero off K. The occupied slots are the intervals with
\[
 u\in[A_i+\ell(y),B_i+r(y)].
\]
Up to null endpoint exceptions, these are exactly the initial m active slots at \(u-r(y)\), together with the incoming slots of all exchanges between \(u-r(y)\) and \(u-\ell(y)\). This is just the list of original intervals meeting that window. It holds without an ordering assumption on right endpoints; even an interval entering and leaving within the window is listed once. The number of occupied slots has a uniform bound N. Integration of the squared slot coordinates over \(C\times D\times[0,T)\) gives exactly \(\|f\|^2\) by translation of the t variable for each h. Conversely this folding is a unitary identification with square-integrable vectors on the occupied slots.

Put \(Pf=\sum_i b_i f_i\) there. It maps boundedly onto \(L^2(C\times D\times[0,T);\mathbb C^m)\); a bounded right inverse R assigns the prescribed vector by the inverse character matrix on the initial m slots alone. Fourier analysis at \(\Lambda_0\) equals \(B_0 P\) with \(B_0\) a bounded isomorphism. Indeed in the j-th coordinate the phase of the character factors out by
\[
 (a-n\zeta+\theta_j)\cdot(s+h)+(n/T+\omega_j)(u-\Delta_i)
 \equiv (a-n\zeta+\theta_j)\cdot s+(n/T+\omega_j)u
             +\theta_j\cdot h-\omega_j\Delta_i\pmod1.
\]
Multiply first by the unimodular carrier in \(u,s\), take Fourier series in u, remove the n-dependent shear by a unimodular factor in s, then apply Fourier series in s and Riesz analysis on D.

At a fixed \((s,y,u)\), each exchange in the window contributes a relation \(R_i\) supported on occupied slots. They form a basis for the kernel of the column matrix: each introduces a distinct new slot with coefficient one and otherwise uses only earlier slots, and their count is the number of occupied slots minus m. Their synthesis and inverse on the kernel have uniform bounds by triangular elimination over at most N rows with uniformly bounded coefficients.

Thus define \(J:L^2(X\times Q)\to\ker P\) by assigning the coefficient
\[
 H(s+h,y,u-A_i)
\]
to \(R_i\) for each exchange \(i=(h,k)\) in the window. These are precisely independent edge coordinates: for fixed \(s,h,y\) and \(v\in[\ell(y),r(y)]\), exactly one choice of k has \(u=A_{(h,k)}+v\in[0,T)\). Hence the integral of the squared coefficients is \(\|H\|^2\), and this correspondence is onto the square-integrable coefficient fields by the same change of variables. The uniform finite-dimensional bounds show that J is a bounded isomorphism onto the kernel.

## 4. The twisted exchange matrix

For \((\eta,\lambda)\in\Sigma'\) perform Fourier analysis of \(H(s+h,\cdot,\cdot)\) in \(y,t\) on Q, giving components \(\widehat H_h\). The corresponding \(y,t\)-coefficients of \(JH\), grouped by transverse rows \(s+h\), are
\[
 \sum_{a\in\mathcal H}\sum_{k\in\mathbb Z}
 R_{(a,k)}((h,0))
 e^{-2\pi i\lambda(A_{(a,k)}-\Delta_{(h,0)})}\widehat H_a.               \tag{2}
\]
To see this, the physical row at \(s+h,t\) can be read from the slot \((h,0)\) at unwrapped coordinate \(u=t+\Delta_{(h,0)}\): translating u and all indices by a common period preserves the construction. An exchange affecting this slot has its position between \(A_{(h,0)}\) and \(B_{(h,0)}\), so only a uniformly bounded finite list of k occurs. Its coefficient is the translation of H in t by \(A_{(a,k)}-\Delta_{(h,0)}\). Zero extension outside Q implements the window condition exactly. This proves (2).

Up to unitary row and column diagonals the matrix in (2) is
\[
 B(z)_{h,a}=\sum_k R_{(a,k)}((h,0))z^{-k}
           =\sum_l R_{(a,0)}((h,l))z^{l},\qquad z=e^{2\pi i\lambda T}.
\]
We claim that it is invertible whenever \(z\notin\operatorname{spec} U\). If \(B(z)^\top v=0\), assign the scalar \(v_{(h,l)}=z^l v_h\) to each slot. The displayed formula and periodicity say
\(\sum_l R_i(l)v_l=0\) for every exchange i, where the last l now ranges over slots. On any active set, there is a unique complex linear functional \(\phi\) on \(\mathbb C^m\) taking \(b_i\) to \(v_i\) on that set. The dependence relation forces \(\phi\) to take the correct value on the incoming column, so this functional is unchanged under each exchange. Since all active sets are bases it is the same functional in both directions along the whole ordered sequence, and every slot occurs. Thus \(\phi U=z\phi\) by period shift, impossible for nonzero \(\phi\). Hence v vanishes.

Only finitely many Laurent polynomial matrices \(B\) can occur, by the bounded list in (2) and the finite list of relation coefficients. Our perturbation keeps z in a compact subset of the unit circle disjoint from \(\operatorname{spec}U\). The inverses are consequently uniformly bounded and measurable. Grouping and ungrouping the rows preserves the norm because
\(\int_X |v(x)|^2dx=\int_C\sum_{h\in\mathcal H}|v(s+h)|^2ds\).
It follows that analysis of \(JH\) at \(\Lambda_1\) is a bounded isomorphism onto the entire corresponding sequence space: analyze H in Q at \(\Sigma'\), apply the invertible matrix (2) fibrewise, then analyze each resulting function on X at \(\Gamma_X\).

Finally every \(f\) is uniquely \(Rg+JH\) with bounded coordinates. In these coordinates the total analysis is
\[
 (g,H)\longmapsto (B_0g,\ B_1 Rg+B_1 JH),
\]
where \(B_1\) is analysis at \(\Lambda_1\). Both diagonal blocks are bounded isomorphisms and the off-diagonal is bounded by the Bessel estimate. This proves the theorem. \(\square\)
