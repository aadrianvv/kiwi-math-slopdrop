# Classification throughout the binary-shadow phase of the first Hilbert drop

**Same-package companion, 19 December 2026**, to [first-drop equality rigidity](stanley-ahn-shin-first-hilbert-drop-equality-rigidity.md). [R401 on main, equation (12)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) already determines the least codimension for each prescribed first drop. Here we classify the algebras and all their Hilbert vectors through the entire range in which the extremizing colex shadow lies on two variables.

**Theorem.** Let \(d\ge4\), let \(k\) have characteristic zero or prime characteristic \(>d\), and prescribe a drop \(1\le\delta\le d-3\) from \(h_1\) to \(h_2\). Write \(q=\delta+3,\ D=d-1,\ N=qd-\binom q2\). At the numerical threshold \(r=N+3\) from R401, a standard graded Artinian Gorenstein \(k\)-algebra of socle degree \(d\) has \(h_1-h_2\ge\delta\) if and only if its inverse generator has the following form up to \(k\)-linear coordinates:
\[
    F=\sum_{\alpha=1}^{N} X_\alpha G_\alpha(u_1,u_2,u_3)+R(u_1,u_2,u_3).
\]
If \(4\le q\le D\), the \(G_\alpha\)'s are a basis of the degree-\(D\) ternary space \(\Omega_g\) killed by a single nonzero degree-\(q\) differentiator \(g\), and \(R\) is arbitrary of degree \(d\). If \(q=d=D+1\), the coefficient space is the full ternary degree-\(D\) space and the residual is removable: this is full Perazzo with three base variables, including the \(d=4\) Stanley form. In each case the actual drop is exactly \(\delta\). The field and range are part of the assertion; in particular this is not a classification of larger prescribed drops or higher codimensions with the same drop.

## 1. Saturation and the ternary coefficient space

Use the specialized pencil described in §1 of the first-drop note. For generic \(P\), write \(W_P=\ker(P:A_1\to A_2)\), \(s=\dim W_P\), and retain the actual combined derivative dimensions \(c_l\) of \(\partial_{W_P}F\) and its single-direction profile \(x_l\). The inequalities are
\[
  h_1-h_2\le s-c_2,\qquad
  r\ge\sum_{l=2}^D c_l+2(x_0+x_1),\qquad
  c_l\ge x_l,\quad x_D=s .
\]
For \(s<q\) the first \(s\) degree-\(D\) colex monomials lie on two variables and have degree-two shadow \(\min(s,3)\), so \(s-c_2\le s-\min(s,3)<q-3\). Thus \(s\ge q\). The first \(q\) monomials have lower shadow counts \(\min(l+1,q)\), whose sum is \(N\) and whose cost, including \(x_0+x_1\), is \(N+3=r\). Again all costs saturate: \(s=q\), \(x_l=\min(l+1,q)\) and \(c_l=x_l\) for \(l\ge2\). In particular \(c_2=3,\ c_3=4\), and the actual drop is \(q-3\). The Gotzmann argument of the first-drop note gives an essential binary plane \(U_P\subset P^\perp\) for this \(q\)-dimensional coefficient system.

For distinct \(U_P,U_Q\), a mixed derivative lies in the degree-\((D-1)\) forms on their intersection, of dimension at most one. But contraction in any nonzero binary direction on a \(q\)-dimensional system has rank at least \(q-1\ge3\), since the entire binary kernel has dimension one. As in the first-drop proof this forces \(W_Q\) to annihilate \(U_P\), and it extends by density to the coincident-plane case. Consequently \(W'=\operatorname{span}_P W_P\) annihilates \(U=\operatorname{span}_P U_P\). For \(\Omega=\partial_{W'}F\) its generic directional kernel has dimension \(q\): it is the image of \(W_Y\) for a general direction \(Y\). The inverse-system \(K_l\) argument in §1 of the first-drop note then gives \(\dim\Omega\ge\sum_{l=0}^D\min(l+1,q)=N\). Since \(\dim U\ge3\) by \(U_P\subset P^\perp\) for all generic \(P\), we have exactly \(\dim U=3,\ \dim\Omega=N,\ W'=U^\perp\). The same rational-kernel descent gives these spaces over \(k\), with the resulting displayed linear-in-\(X\) form.

## 2. Identification of the plane equation

In the ternary operator ring \(S=\operatorname{Sym}(U^*)\), \(I=\operatorname{Ann}_S(\Omega)\) has no quadrics: a common quadratic would cap its degree-\(D\) quotient dimension at \(2D+1\), whereas
\[
 N\ \ge\ 4D-2\ >\ 2D+1
\]
for \(D\ge3\). Hence the six quadratic base directions have independent mixed components in the second derivative space, unaffected by the pure residual \(R\). It follows from \(h_2=r-(q-3)\) that
\[
      \dim(S/I)_{D-1}=N-q,\qquad \dim(S/I)_D=N.                       \tag{1}
\]
If \(q=d=D+1\), \(N=\binom{D+2}{2}\), so \(\Omega\) is the full ternary coefficient space and \(U\cdot\Omega=\operatorname{Sym}^d U\) removes all of \(R\). If \(q=D\), the annihilator line in degree \(D\) gives the single equation \(g\) directly. These cover the small adjacent cases without using a persistence assertion beyond its range.

For \(q<D\), put \(n=D-1\ge q\). The number \(N-q=qn-\binom q2+q\) has the degree-\(n\) Macaulay expansion
\[
    \sum_{a=0}^{q-1}\binom{n+1-a}{n-a} ,
\]
with distinct decreasing top indices and positive bottom indices. Its maximal next value is \(N\). Thus \(J=(I_{\le D-1})\) has maximal growth at those degrees by (1), and Gotzmann gives the polynomial \(q(l+1)-\binom q2\). The greatest common divisor \(g\) of \(J^{\rm sat}\) has degree \(q\) (the codimension-one multiplicities are the corresponding DVR valuations), so the inclusion \(J^{\rm sat}\subseteq(g)\) and their equal Hilbert polynomials give equality by saturation. In degree \(D-1\) the two ideals have the same dimension, whence \(gS_{D-q}\subseteq I_D\). Comparing dimensions establishes \(\Omega=\Omega_g\), with \(g\) unique up to nonzero scalar over \(k\).

Conversely, for any nonzero degree-\(q\) form \(g\) when \(q\le D\), the simultaneous annihilator of \(\Omega_g\) equals \((g)\) in degrees through \(D\): in degree \(l\), the condition is \(bS_{D-l}\subset(g)\), and a linear form coprime to \(g\) after scalar extension tests it. Thus the same two counts (1) hold. The arbitrary residual does not alter concise degree one or the degree-two count, by the independent mixed base maps. It follows that every form in the stated normal form realizes the precise first drop.

## 3. Residual and full Hilbert tails

For \(q\le D\), shears change \(R\) by \(U\cdot\Omega_g\), whose quotient in \(\operatorname{Sym}^d U\) has dual \((g\,\operatorname{rad}g)_d\). The proof in §3 of the first-drop note works with a degree-\(q\) differentiator: each irreducible factor's multiplicity is \(<\operatorname{char} k\) in positive characteristic, and \(d\) is invertible for Euler's identity. The same intrinsic-base argument describes isomorphism as base change and overall scalar on that residual quotient, together with the induced projective transformation of \(g\).

Put \(B=S/(g)\) and \(Q=g^2\circ R\) of degree \(d-2q\), taking \(Q=0\) in negative degree. Exactly as in the first-drop case, for \(1\le j\le d-1\),
\[
   h_j(A)=h_j(B)+h_{d-j}(B)+h_{j-q}(A_Q),
\]
with zero correction for \(Q=0\) or an out-of-range index. Indeed the kernel of the order-\(j\) mixed base map is \(gS_{j-q}\); its pure contribution from \(R\), taken modulo the pure subspace already filled by one-\(X\) cuts, is identified by applying \(g\) with the order-\((j-q)\) derivatives of \(Q\). Nonzero multiplication by \(g^2\) is injective on the dual polynomial ring, so all ternary homogeneous \(Q\) of degree \(d-2q\) occur if that degree is nonnegative, along with zero. This supplies every Hilbert vector in the phase. The endpoint \(q=d\) has the ordinary full-Perazzo Hilbert vector. No new numerical threshold is claimed.
