module

public import KiwiLean.R401.ApolarAlgebra
public import KiwiLean.R402.HyperplaneSequence

@[expose] public section

/-!
# A first-half dip forces a nonzero two-hyperplane section

This instantiates the §1 minimal-socle argument on actual apolar
quotients. The lower-socle monotonicity premise is needed only strictly
before the middle; at the middle the two polar entries agree by raw
apolar duality.
-/

namespace KiwiLean.R402.MinimalDip

open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient
open ApolarPolar HyperplaneSequence

variable {K σ : Type*} [Field K] [Finite σ]

private theorem apolar_hilbert_symmetry {e : ℕ} (top : H σ K e →ₗ[K] K)
    {r : ℕ} (within : r ≤ e) :
    finrank K (quotientPiece (apolarIdeal top) (e-r)) =
      finrank K (quotientPiece (apolarIdeal top) r) := by
  simpa only [grade_finrank] using grade_symmetry top within

theorem second_cut_of_first_half_dip {e i : ℕ} (hi : 0 < i) (half : 2*i ≤ e)
    (top : H σ K e →ₗ[K] K) (L M : H σ K 1)
    (dip : finrank K (quotientPiece (apolarIdeal top) i) <
      finrank K (quotientPiece (apolarIdeal top) (i-1)))
    (smaller_socle : 2*i < e →
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) (i-1)) ≤
      finrank K (quotientPiece (apolarIdeal (polarTop top L)) i)) :
    0 < finrank K (quotientPiece (cut (cut (apolarIdeal top) L) M) (e-i+1)) := by
  let j := e-i
  let a := fun k => finrank K (quotientPiece (apolarIdeal top) k)
  let c := fun k => finrank K (quotientPiece (apolarIdeal (polarTop top L)) k)
  let b := fun k => finrank K (quotientPiece (cut (apolarIdeal top) L) k)
  have he : 0 < e := by omega
  have hj : 0 < j := by dsimp [j]; omega
  change a i < a (i-1) at dip
  have symA {r : ℕ} (within : r ≤ e) : a (e-r) = a r :=
    apolar_hilbert_symmetry top within
  have symC {r : ℕ} (within : r ≤ e-1) : c (e-1-r) = c r :=
    apolar_hilbert_symmetry (polarTop top L) within
  have a0 : a j = a i := symA (by omega)
  have a1 : a (j+1) = a (i-1) := by
    have eq : j+1 = e-(i-1) := by dsimp [j]; omega
    rw [eq]
    exact symA (by omega)
  have c0 : c (j-1) = c i := by
    have eq : j-1 = e-1-i := by dsimp [j]; omega
    rw [eq]
    exact symC (by omega)
  have c1 : c j = c (i-1) := by
    have eq : j = e-1-(i-1) := by dsimp [j]; omega
    rw [eq]
    exact symC (by omega)
  have nc : c (i-1) ≤ c i := by
    by_cases h : 2*i < e
    · exact smaller_socle h
    · have eq : e-1-i = i-1 := by omega
      exact (eq ▸ symC (by omega)).le
  have seq (r : ℕ) : a (r+1) = c r + b (r+1) :=
    apolar_hyperplane_hilbert he top L r
  have s0 : a j = c (j-1) + b j := by
    have s := seq (j-1)
    rwa [show j-1+1 = j by omega] at s
  have s1 := seq j
  have rise : b j < b (j+1) := by omega
  exact second_cut_positive (apolarIdeal_homogeneous top) L M j rise

end KiwiLean.R402.MinimalDip
