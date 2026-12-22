import KiwiLean.S0001.CutHeatMatrix
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped BigOperators Matrix
open Matrix Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma orthLap_quadratic (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (f : V → ℝ) :
    dotProduct (orthVec w f) (orthLap w a *ᵥ orthVec w f) = bilinear a f f := by
  unfold dotProduct bilinear
  simp_rw [orthLap_action w a hw]
  exact Finset.sum_congr rfl fun x _ ↦ by
    unfold orthVec
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (hw x))]

omit [DecidableEq V] in
lemma orthProjection_quadratic (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (f : V → ℝ) :
    dotProduct (orthVec w f) (constantProjection w *ᵥ orthVec w f) = (∑ x, w x * f x)^2 := by
  have he (x : V) : (constantProjection w *ᵥ orthVec w f) x =
      Real.sqrt (w x) * ∑ z, w z * f z := by
    unfold Matrix.mulVec dotProduct constantProjection orthVec
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by
      calc
        _ = Real.sqrt (w x) * (Real.sqrt (w z))^2 * f z := by ring
        _ = _ := by rw [Real.sq_sqrt (hw z)]; ring
  unfold dotProduct
  simp_rw [he]
  have hh : (∑ x, orthVec w f x * (Real.sqrt (w x) * ∑ z, w z * f z)) =
      (∑ x, w x * f x) * (∑ z, w z * f z) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by
      unfold orthVec
      calc
        _ = ((Real.sqrt (w x))^2 * f x) * (∑ z, w z * f z) := by ring
        _ = _ := by rw [Real.sq_sqrt (hw x)]
  rw [hh]
  ring

/-- Adding the constant projection makes the symmetric Dirichlet matrix
    strictly positive definite. Poincaré handles the mean-zero part, and the
    rank-one projection handles the constant part. -/
theorem shifted_lap_posDef (w : V → ℝ) (a : V → V → ℝ) (h : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z)
    (hs : ∀ x z, a x z = a z x) (hsum : ∑ x, w x = 1)
    (H : ℝ) (h0 : ∀ y x, 0 ≤ h y x) (hH : ∀ y x, h y x ≤ H)
    (hd : ∀ y, dirichlet a w (h y) y) :
    (orthLap w a + constantProjection w).PosDef := by
  have hb : balanced a := fun x ↦ Finset.sum_congr rfl fun z _ ↦ hs x z
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · have hself : orthLap w (fun x z ↦ a z x) = orthLap w a := by
      congr 1
      funext x z
      exact hs z x
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add,
      orthLap_transpose w a hb, hself, constantProjection_transpose]
  · intro v hv
    let f : V → ℝ := fun x ↦ v x / Real.sqrt (w x)
    have hfv : orthVec w f = v := by
      funext x
      unfold orthVec f
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (hw x))]
    simp only [star_trivial]
    rw [← hfv, Matrix.add_mulVec, dotProduct_add,
      orthLap_quadratic w a hw f, orthProjection_quadratic w (fun x ↦ (hw x).le) f]
    have hn := bilinear_nonnegative a ha hs f
    by_contra! hnp
    have hm : ∑ x, w x * f x = 0 := by nlinarith [sq_nonneg (∑ x, w x * f x)]
    have he : bilinear a f f = 0 := by rw [hm] at hnp; simp at hnp; linarith
    have hh := green_poincare a w h ha hs (fun x ↦ (hw x).le) hsum H h0 hH hd f hm
    rw [he, mul_zero] at hh
    have hfz : f = 0 := by
      funext x
      by_contra hx
      have hpos : 0 < ∑ y, w y * (f y)^2 := by
        exact Finset.sum_pos' (fun y _ ↦ mul_nonneg (hw y).le (sq_nonneg _))
          ⟨x, mem_univ x, mul_pos (hw x) (sq_pos_of_ne_zero hx)⟩
      exact (not_le_of_gt hpos) hh
    apply hv
    rw [← hfv, hfz]
    funext x
    simp [orthVec]

/-- Supply the symmetric-part identity after the constant-mode shift. -/
lemma shifted_lap_symmPart (w : V → ℝ) (a : V → V → ℝ) (hb : balanced a) :
    (orthLap w a + constantProjection w) + (orthLap w a + constantProjection w)ᵀ =
      (orthLap w (symmetricPart a) + constantProjection w) +
      (orthLap w (symmetricPart a) + constantProjection w) := by
  rw [Matrix.transpose_add, constantProjection_transpose]
  have he := orthLap_symmPart w a hb
  calc
    _ = (orthLap w a + (orthLap w a)ᵀ) + (constantProjection w + constantProjection w) := by abel
    _ = _ := by rw [he]; abel

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.shifted_lap_posDef
#print axioms KiwiLean.S0001.Cut.shifted_lap_symmPart
