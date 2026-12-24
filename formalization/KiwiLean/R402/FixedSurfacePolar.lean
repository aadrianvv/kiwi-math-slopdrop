module

public import KiwiLean.R401.ApolarTrace
public import Mathlib.RingTheory.Ideal.Colon

@[expose] public section

/-!
# R402 §5: polar by an arbitrary homogeneous fixed-surface equation

Precomposing the top trace with P gives the apolar ideal I:P in the
correct lowered degree. Repeating the colon is exactly the apolar
quotient for the P²-polar, with socle degree e−2b when nonzero.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfacePolar

open Module MvPolynomial
open R401.ApolarTrace R401.InverseSystemQuotient

noncomputable section

variable {K σ : Type*} [Field K]

/-- Colon by the actual principal ideal of the homogeneous factor. -/
def colonBy {b : ℕ} (I : Ideal (MvPolynomial σ K)) (P : H σ K b) :
    Ideal (MvPolynomial σ K) :=
  I.colon (Ideal.span {(P : MvPolynomial σ K)})

theorem mem_colonBy {b : ℕ} (I : Ideal (MvPolynomial σ K)) (P : H σ K b) (f : MvPolynomial σ K) :
    f ∈ colonBy I P ↔ (P : MvPolynomial σ K) * f ∈ I := by
  rw [colonBy, Ideal.mem_colon_span_singleton, mul_comm f (P : MvPolynomial σ K)]

/-- Homogeneous polar on the actual complementary grade. -/
def polarTop {e b : ℕ} (top : H σ K e →ₗ[K] K) (P : H σ K b) : H σ K (e - b) →ₗ[K] K :=
  (extendTop top).comp ((LinearMap.mulLeft K (P : MvPolynomial σ K)).domRestrict (H σ K (e - b)))

theorem extendTop_polarTop {e b : ℕ} (top : H σ K e →ₗ[K] K) (P : H σ K b)
    (enough : b ≤ e) (f : MvPolynomial σ K) :
    extendTop (polarTop top P) f = extendTop top ((P : MvPolynomial σ K) * f) := by
  have h := topTrace_mul_homogeneous top P.property f
  rw [ite_eq_left enough] at h
  exact h.symm

theorem apolarIdeal_polarTop_eq_colon {e b : ℕ} (top : H σ K e →ₗ[K] K) (P : H σ K b)
    (enough : b ≤ e) :
    apolarIdeal (polarTop top P) = colonBy (apolarIdeal top) P := by
  ext f
  rw [mem_colonBy]
  change (∀ q, extendTop (polarTop top P) (f * q) = 0) ↔
    ∀ q, extendTop top (((P : MvPolynomial σ K) * f) * q) = 0
  simp only [extendTop_polarTop top P enough, mul_assoc]

theorem polarTop_ne_zero {e b : ℕ} (top : H σ K e →ₗ[K] K) (P : H σ K b)
    (notMem : (P : MvPolynomial σ K) ∉ apolarIdeal top) :
    polarTop top P ≠ 0 := by
  intro zero
  apply notMem
  apply (apolar_mem_iff_complement top P.property).mpr
  intro q
  exact DFunLike.congr_fun zero q

/-- The square lies in the stated grade 2b, not an ungraded square ideal proxy. -/
def squareForm {b : ℕ} (P : H σ K b) : H σ K (2 * b) :=
  ⟨(P : MvPolynomial σ K) * P, by
    rw [two_mul]
    exact (show (P : MvPolynomial σ K).IsHomogeneous b from P.property).mul P.property⟩

theorem colonBy_twice_eq_colonBy_square {b : ℕ} (I : Ideal (MvPolynomial σ K)) (P : H σ K b) :
    colonBy (colonBy I P) P = colonBy I (squareForm P) := by
  ext f
  rw [mem_colonBy, mem_colonBy, mem_colonBy]
  change (P : MvPolynomial σ K) * (P * f) ∈ I ↔ ((P : MvPolynomial σ K) * P) * f ∈ I
  rw [mul_assoc]

/-- The manuscript's A'' has exactly the polynomial-ring apolar ideal of the P²-polar. -/
theorem doubleColon_eq_apolarIdeal_squarePolar {e b : ℕ} (top : H σ K e →ₗ[K] K)
    (P : H σ K b) (enough : 2 * b ≤ e) :
    colonBy (colonBy (apolarIdeal top) P) P = apolarIdeal (polarTop top (squareForm P)) := by
  rw [colonBy_twice_eq_colonBy_square, apolarIdeal_polarTop_eq_colon top (squareForm P) enough]

/-- Nonzero double polar exactly in the nonvanishing case P² ∉ I used in §5. -/
theorem squarePolarTop_ne_zero {e b : ℕ} (top : H σ K e →ₗ[K] K) (P : H σ K b)
    (notMem : (P : MvPolynomial σ K) ^ 2 ∉ apolarIdeal top) :
    polarTop top (squareForm P) ≠ 0 :=
  polarTop_ne_zero top _ (by simpa only [squareForm, pow_two] using notMem)

/-- Transfer the smaller-socle first-half comparison to the actual double-colon Hilbert
function. The lower index l-b is zero in negative degrees as in the manuscript. -/
theorem doubleColon_lower_index_hilbert_le {e b l : ℕ} (top : H σ K e →ₗ[K] K) (P : H σ K b)
    (enough : 2 * b ≤ e) (half : 2 * l ≤ e - 2 * b)
    (smallerFirstHalf : ∀ i j, i ≤ j → 2 * j ≤ e - 2 * b →
      finrank K (quotientPiece (apolarIdeal (polarTop top (squareForm P))) i) ≤
        finrank K (quotientPiece (apolarIdeal (polarTop top (squareForm P))) j)) :
    (if b ≤ l then finrank K (quotientPiece (colonBy (colonBy (apolarIdeal top) P) P) (l - b)) else 0) ≤
      finrank K (quotientPiece (colonBy (colonBy (apolarIdeal top) P) P) l) := by
  rw [doubleColon_eq_apolarIdeal_squarePolar top P enough]
  by_cases h : b ≤ l
  · rw [ite_eq_left h]
    exact smallerFirstHalf (l - b) l (Nat.sub_le _ _) half
  · rw [ite_eq_right h]
    exact Nat.zero_le _

end

end KiwiLean.R402.FixedSurfacePolar
