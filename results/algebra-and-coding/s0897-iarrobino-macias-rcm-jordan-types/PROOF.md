# Generic Jordan types of relatively compressed local modifications

In [Iarrobino–Macias Marques, 2021, §2.8 Question 2.40](https://arxiv.org/html/2112.14664v1#S2.SS8), one asks for Jordan types after adding a lower-degree term to a local inverse system, and for an inequality in terms of the old type and the Hilbert-function change. We determine the maximum type, realized on one dense open set, by a single fixed apolar rectangle per power. A sharp dominance inequality in terms of the early Hilbert-function change follows. The generic type is not determined by the unfiltered old type and the Hilbert functions (separate examples); we do not enumerate all exceptional types.

**Prior and convention.** The original Emsalem–Iarrobino theorem, [1994 Theorem 3.3 as restated in Iarrobino–Macias Marques 1812.03586, Proposition 1.18, pp. 14–15](https://arxiv.org/pdf/1812.03586#page=15), maximizes the next symmetric row after a fixed prefix, and says that the rows after the new one vanish generically. This is the relatively compressed modification (RCM) convention used here. The 2021 Question 2.40 preprint defines its numerical correction using the *entire* old Hilbert function in equation (2.24) and Lemma 2.38; the correct previous result uses the *prefix*. They agree when the original has no rows at or after the new one, but not in general (see companion). The compressed Hilbert function and its rowwise construction are prior; the present formulas concern every multiplication power, its fixed rectangle, and the resulting Jordan comparisons.

## 1. Exact generic ranks

Let R=k[[x_1,...,x_r]], m=(x_1,...,x_r), and let D denote the divided-power dual, so derivative/contraction is coefficient shifting without a factorial. Put A_f=R/Ann(f) for a nonzero inverse polynomial f of degree j. Fix 0≤k_0<j and allow g∈D_{\le k_0}. Write r_i=dim(R_i)=binom(r+i−1,i), and C_r(K)=Σ_{i=0}^K min(r_i,r_{K−i}) for K≥0. For a fixed nonzero ℓ∈m, put s=ord(ℓ), K_q=k_0−sq, and define the fixed rectangular pairing
\[
B_q(u,v)=(\ell^q uv\circ f)_0,\qquad
\mathcal R_q(i,t)=\operatorname{rank} B_q|_{\mathfrak m^i\times\mathfrak m^t}.
\]
All ranks are finite since one can discard orders >j. For each q≥0 with K=K_q≥0 set I_K=ceil(K/2), J_K=floor(K/2)+1. Then
\[
\boxed{\quad \max_g \operatorname{rank}\bigl(\ell^q:A_{f+g}\to A_{f+g}\bigr)
   = C_r(K)+\mathcal R_q(I_K,J_K).\quad} \tag{1}
\]
Here maxima are geometric (over an infinite field or a field extension), simultaneously attained on a nonempty Zariski open set in the *homogeneous* component g_{k_0}, irrespective of every lower component. If K_q<0 the rank is always \(\mathcal R_q(0,0)\). For arbitrary coefficients over any field the right side is a universal upper bound. In particular (1) determines the dominant attainable Jordan partition through its successive rank differences.

The apolar scalar pairing for f+g has radical Ann(f+g) and descends perfectly, so the multiplication rank in (1) is the rank of the full paired matrix for \(\ell^q\circ(f+g)\). Since \(I_K+J_K=K+1\), the displayed rectangle is fixed; deleting the lower rows and columns loses at most \(\sum_{i<I_K}r_i+\sum_{t<J_K}r_t=C_r(K)\) rank. The degree-K part of \(\ell^q\circ g\) is \(\ell_s^q\circ g_{k_0}\). This map onto D_K is surjective: its dual is multiplication by a nonzero polynomial \(\ell_s^q\) on R_K. Thus to show simultaneous equality it suffices to show equality for one generic perturbation of degree K of each apolar form separately.

## 2. Attainment by the anti-diagonal

For any such scalar Hankel pairing B, use the decreasing order flags on rows and columns. Write R(i,t) for its restricted ranks, and
\[
c(i,t)=R(i,t)-R(i+1,t)-R(i,t+1)+R(i+1,t+1).
\]
These integers are symmetric and nonnegative. For example, \(R(i,t)-R(i+1,t)\) is the codimension in \(R_i=\mathfrak m^i/\mathfrak m^{i+1}\) of the leading terms that admit lifts orthogonal to \(\mathfrak m^t\); those subspaces increase with t. The full row sum is at most r_i and the sum over a tail rectangle is its rank. This argument also works for a degenerate scalar pairing.

The entries above total order K, and hence the numbers \(c(i,t)\) for i+t>K, are independent of the perturbation. For 0≤i≤K let
\[
p_i=\sum_{t>K-i}c(i,t)
   =R(i,K-i+1)-R(i+1,K-i+1).
\]
Let U_i⊂R_i be the leading homogeneous classes admitting a lift in \(\mathfrak m^i\) orthogonal to \(\mathfrak m^{K-i+1}\), so \(\dim U_i=r_i-p_i\). All U_i are fixed. Multiplying such a lift by a coordinate x sends it into \(\mathfrak m^{i+1}\) orthogonal to \(\mathfrak m^{K-i}\), since \(B(xu,v)=B(u,xv)\). Thus \(xU_i\subseteq U_{i+1}\) for i<K, and \(\dim U_i\) is nondecreasing.

Fix i+t=K. Split both order flags at i+1 and t+1. In the block matrix for R(i,t), only the \(R_i\times R_t\) corner changes, by the ordinary degree-K apolar pairing of the perturbation. First reduce the fixed \(\mathfrak m^{i+1}\times\mathfrak m^{t+1}\) block to its rank and remove its pivots. The remaining cross blocks have ranks p_i and p_t and a zero bottom-right. Removing their pivots leaves an affine corner on \(U_i\times U_t\): these spaces are the left and right kernels of the remaining cross blocks, equivalently the homogeneous classes whose pairings with the opposite high space can be canceled by a higher lift. Therefore \(c(i,t)\) is exactly the rank of that last affine corner. Its varying term is just the restriction of the degree-K apolar pairing to \(U_i\times U_t\).

For any two homogeneous polynomial subspaces U,V of complementary degrees, a generic degree-K apolar pairing has full smaller rank on \(U\times V\). Indeed, put d=min(dim U,dim V); choose d points where both evaluation maps to k^d are surjective. Each choice separately is a nonempty open condition because independent polynomials over an infinite field give independent functions; intersect the two opens. The sum of the corresponding d divided powers gives the product of those two evaluation maps with the identity between them, of rank d. Scaling that perturbation makes a d-minor of the affine corner nonzero, by its nonzero highest coefficient. Intersect the finitely many open conditions for i+t=K. For i≤K/2, \(c(i,K-i)=r_i-p_i\), and hence row i is full and its entries with i+t<K vanish. By symmetry all c(i,t) below total order K vanish. The rows i<I_K and columns t<J_K are full, and their overlap is below total order K. Summing them and the fixed upper rectangle proves (1).

This proof is characteristic-free. In fact for a fixed base and ℓ over a finite field, (1) is attained there if \(|k|>\sum_{K=0}^{k_0}C_r(K)\): use one minor for each of the above corners, pulled back by \(\ell_s^q\), and intersect via their nonzero product, of degree at most that bound. The generic statement always holds over the function field, with no cardinality assumption.

## 3. Symmetric rows and the exact older RCM

For an apolar algebra of socle degree j, the symmetric row H(a) has entries \(H(a)_i=c(i,j-a-i)\), with out-of-range entries zero. To check this directly, work modulo the radical; for the perfect pairing, \(L(i,t)=\mathfrak m^i A\cap(\mathfrak m^t A)^\perp\) has dimension \(\dim\mathfrak m^i A-R(i,t)\). The dimension in degree i of the a-th term of the symmetric-decomposition filtration is \(\dim L(i,j+1-a-i)-\dim L(i+1,j+1-a-i)\), by its defining annihilator-ideal formula. Subtract the term at a+1 to obtain c. Thus for q=0 the fixed prefix has widths p_i, the new center-k_0 row has entries \(r_{\min(i,k_0-i)}-p_{\min(i,k_0-i)}\) for 0≤i≤k_0, and later rows vanish. This recovers the earlier Emsalem–Iarrobino relatively compressed Hilbert-function theorem; the rank formula also applies after contraction even if the socle degree of the contracted base has dropped unexpectedly.

## 4. Dominance from the low half of the Hilbert-function change

Suppose ord(ℓ)=1; write H=H(A_f), H'=H(A_{f+g}) for generic g. The symmetric sequence D supported on [0,k_0] with \(D_i=(H'_i-H_i)=r_i-H_i\) for i≤k_0/2 is nondecreasing on its first half: \(r_i-H_i=\dim(\operatorname{in}_{\mathfrak m}\operatorname{Ann} f)_i\), and multiplication by any coordinate is injective on the polynomial ring. In particular, its conjugate partition \(D^\vee\) can be drawn as nested contiguous intervals symmetric in [0,k_0]. The generic Jordan type satisfies the dominance inequality
\[
P_{A_{f+g},\ell}\ \succeq\ P_{A_f,\ell}\sqcup D^\vee, \tag{2}
\]
with this size convention: if the total dimensions differ, pad the right by \(|H'|-|H|-|D|\) singleton blocks. When the old has no rows of center ≤k_0, \(D=H'-H\), so no padding is needed; in this situation the full-H correction in the 2021 formula can safely replace the prefix.

Indeed, for each q≤k_0 let K=k_0−q. The old pairing already factors through A_f, so
\[
\operatorname{rank}(\ell^q:A_f\to A_f)-\mathcal R_q(I_K,J_K)
\le \sum_{i<I_K}H_i+\sum_{i<J_K}H_i.
\]
Subtract this from (1). The gain is at least \(\sum_{i=0}^K(r_{\min(i,K-i)}-H_{\min(i,K-i)})\), exactly the q-th power rank of the centered interval partition \(D^\vee\): intersect each interval with its q-shift. For q>k_0 there is no contribution. The q=0 inequality justifies nonnegative padding. Equality holds throughout, for example, for \(f=X_1^{[j]}\) and \(\ell=x_1\): the fixed rectangle for q≤k_0 has rank j−k_0 and the old rank is j−q+1. Neither (1) nor (2) asserts that every nongeneric RCM has maximum type.
