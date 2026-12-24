# R007: a unimodular reserve for two exact partition sizes

**Status.** Finite paper proof and an application of an existing one-dimensional lattice local limit. This removes a conditioning obstacle in the two-partition comparison. It is not a proof of the persistence asymptotic or a new ranked entry.

Fix the two Durfee sides of independent Boltzmann partitions at the same tilt \(0<q<1\). Their four wings consist of independent geometric counts with \(\Pr(X_j=m)=(1-q^j)q^{jm}\). Fix \(c\ge1\) and a block of consecutive positive integers \(I\) with all \(ci\) valid row indices on the left and all \((c+1)i\) valid row indices on the right. Independently choose consecutive positive indices \(J\) valid in both **column** wings. The blocks need not be disjoint across the different wings.

For \(i\in I\) pair the two row letters at indices \(ci,(c+1)i\); for \(j\in J\) pair the two column letters at index \(j\). In each pair encode the two letters by their signed difference and minimum. Let \(\mathcal R\) contain all signed differences and all unpaired letters, not the hidden minima. Let \(A_0,B_0\) be the two partition sizes obtained by setting these minima to zero (the sides and square contributions stay unchanged).

## The exact product price

Write the two types of minima as \(L_i,M_j\). They are all independent of \(\mathcal R\) and of one another, with geometric decays \(q^{(2c+1)i}\) and \(q^{2j}\). Indeed, for a pair of independent geometric letters of decays \(r,s\), their inverse code is \((m+t_+,m+t_-)\), of mass
\[
 [(1-r)(1-s)r^{t_+}s^{t_-}/(1-rs)]\,[(1-rs)(rs)^m].
\]
The product proves the independence including when the rates differ. Put
\[
 U=\sum_{i\in I}iL_i,\qquad V=\sum_{j\in J}jM_j .
\]
Then the physical areas satisfy
\[
 A=A_0+cU+V,\qquad B=B_0+(c+1)U+V.
\]
Let \(p_I(u)\) and \(p_J(v)\) denote the separate mass functions, set to zero on all negative integers. For every integer \(n\),
\[
 \Pr(A=B=n\mid\mathcal R)
   =p_I(A_0-B_0)\,p_J(n-A_0-c(A_0-B_0)).
\]
This follows by solving two linear equations with determinant \(-1\). In particular there is no parity correction in these coordinates. For different target sizes \(a,b\), the same formula uses \(u=b-a+A_0-B_0,\ v=a-A_0-cu\). Tracking the two-wing area/imbalance instead has a covolume-two lattice; these normalizations must not be interchanged.

## Which cuts can the two reserves change?

The diagonal column reserve contributes zero to every signed column cut. For a row cut of order \(k\) the skew reserve contributes
\[
 D(k)=\sum_{i\in I}[\min(k,ci)-\min(k,(c+1)i)]L_i .
\]
It is zero below \(c\min I\), and equals the constant \(-U\) above \((c+1)\max I\). In particular both reserves are invisible to the **entire early dominance event**, not merely to any fixed finite sublist. For a finite list of macro cuts above or below the skew band, once the target areas have pinned \(U\), all tested inequalities become functions of \(\mathcal R\). For any test \(\Psi(\mathcal R,u)\) depending on the marked prefix and only such cuts we have the exact expectation
\[
 \mathbb E[\Psi(\mathcal R,U)\mathbf1_{\{A=B=n\}}]
  =\mathbb E[\Psi(\mathcal R,A_0-B_0)p_I(A_0-B_0)
       p_J(n-A_0-c(A_0-B_0))].
\]
Among the row cuts *inside* the skew band the hidden minima genuinely change relative heights. The identity should not be applied directly to an event observing the entire path there.

## Local-limit and tightness consequences

In the central side window at \(q=e^{-1/M}\), take the block endpoints and lengths proportional to \(M\), staying inside both wings, with \(c\) fixed. The two reserves are exactly the consecutive-weight laws for scales \(M/(2c+1)\) and \(M/2\) of [FullBoltzmannLocal.lean](KiwiLean/R007/FullBoltzmannLocal.lean). Their standard deviations are of order \(M^{3/2}\); the Fourier concentration bound gives each a uniform maximal atom \(O(M^{-3/2})\). Thus any residual-measurable rare event \(E\) obeys \(\Pr(E,A=B=n)\le C M^{-3}\Pr(E)\), at the natural two-charge scale. The displayed product gives the two Gaussian local densities on compact centered charge windows; no bivariate lattice local limit is required. No claim of a positive lower bound at arbitrary residual charges is made.

For **any fixed open gap** \((\alpha,\beta)\) in the rescaled common side with \(0<\alpha<\beta\), choose \(c\) large enough that \(\alpha/c<\beta/(c+1)\). A strictly interior interval of positive width for \(i/M\) then places the whole skew band inside the gap. This works between any fixed collection of sampled cut times; the constants can depend on that collection. Do not send the gap width to zero while keeping those constants uniform.

For functional tightness reserve a *fixed* band disjoint from the target compact subinterval: the skew shift on that subinterval is constant and thus disappears from its **unnormalized increments** (use the continuous deterministic normalization only afterwards). Consequently any modulus-of-continuity event for these increments, even intersected with an early cut event below the band, satisfies the same \(O(M^{-3})\) transfer. Cover a fixed macro interval by two or more closed subintervals, choosing a different fixed reserve band for each; this costs finitely many constants, not a factor growing with mesh refinement. This transfers an unconditioned *relative* tightness estimate, if proved; a merely unconditional \(o(1)\) does not by itself control a polynomially rare persistence probability.

**Still open for R007 in Lean:** the profiled early-survival limit jointly with all macroscopic residual marks; uniformity in the central random Durfee sides; endpoint nondegeneracy and integration. The identity above does not establish these by assumption. A companion [marked convolution](R007-MARKED-CONVOLUTION.md) supplies a different independent check on the finite two-partition event.
