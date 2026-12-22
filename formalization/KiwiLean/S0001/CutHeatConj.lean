import KiwiLean.S0001.CutHeatPos
import KiwiLean.S0001.MeetingSemigroup
import KiwiLean.S0001.Uniformization

open scoped BigOperators Matrix Matrix.Norms.Operator
open Matrix NormedSpace Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def rateLap (w : V → ℝ) (a : V → V → ℝ) : Matrix V V ℝ := fun x z ↦
  ((if x = z then ∑ j, a x j else 0) - a x z) / w x

def massDiag (w : V → ℝ) : Matrix V V ℝ := Matrix.diagonal (fun x ↦ Real.sqrt (w x))

def massDiagInv (w : V → ℝ) : Matrix V V ℝ := Matrix.diagonal (fun x ↦ (Real.sqrt (w x))⁻¹)

lemma massDiag_mul_inv (w : V → ℝ) (hw : ∀ x, 0 < w x) :
    massDiag w * massDiagInv w = 1 := by
  unfold massDiag massDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  ext x z
  by_cases hx : x = z
  · subst z
    simp [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hw x)))]
  · simp [hx]

lemma massDiag_inverse (w : V → ℝ) (hw : ∀ x, 0 < w x) :
    (massDiag w)⁻¹ = massDiagInv w := Matrix.inv_eq_right_inv (massDiag_mul_inv w hw)

lemma massDiag_unit (w : V → ℝ) (hw : ∀ x, 0 < w x) : IsUnit (massDiag w) := by
  unfold massDiag
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun x _ ↦ ne_of_gt (Real.sqrt_pos.mpr (hw x)))

lemma orthConj_entry (w : V → ℝ) (M : Matrix V V ℝ) (hw : ∀ x, 0 < w x)
    (x z : V) :
    (massDiag w * M * (massDiag w)⁻¹) x z =
    Real.sqrt (w x) * M x z * (Real.sqrt (w z))⁻¹ := by
  rw [massDiag_inverse w hw, massDiag, massDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma orthLap_conj (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x) :
    orthLap w a = massDiag w * rateLap w a * (massDiag w)⁻¹ := by
  ext x z
  rw [orthConj_entry w _ hw]
  unfold orthLap rateLap
  have hn := ne_of_gt (Real.sqrt_pos.mpr (hw x))
  field_simp [hn, ne_of_gt (hw x), ne_of_gt (Real.sqrt_pos.mpr (hw z))]
  rw [Real.sq_sqrt (hw x).le]

lemma heat_massConj (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x) (t : ℝ) :
    heat (orthLap w a) t = massDiag w * heat (rateLap w a) t * (massDiag w)⁻¹ := by
  unfold heat
  rw [orthLap_conj w a hw]
  have he : t • (-(massDiag w * rateLap w a * (massDiag w)⁻¹)) =
      massDiag w * (t • (-rateLap w a)) * (massDiag w)⁻¹ := by
    simp
  rw [he, Matrix.exp_conj _ _ (massDiag_unit w hw)]

lemma heat_uniformized (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    heat (rateLap w a) t =
      NormedSpace.exp ((r*t) • (Matrix.of (Uniformization.transition a w r) - 1) : Matrix V V ℝ) := by
  unfold heat
  apply congrArg (NormedSpace.exp : Matrix V V ℝ → Matrix V V ℝ)
  ext x z
  have hn := ne_of_gt (hw x)
  have hnr := ne_of_gt hr
  by_cases hx : x = z
  · subst z
    simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul, rateLap,
      Uniformization.transition, Matrix.of_apply, ↓reduceIte, Matrix.one_apply_eq]
    field_simp [hn, hnr]
    ring
  · simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.sub_apply, smul_eq_mul, rateLap,
      Uniformization.transition, Matrix.of_apply, hx, ↓reduceIte, Matrix.one_apply_ne hx, add_zero, sub_zero, zero_sub]
    field_simp [hn, hnr]

lemma orthConj_sq (w : V → ℝ) (M : Matrix V V ℝ) (hw : ∀ x, 0 < w x)
    (x z : V) :
    ((massDiag w * M * (massDiag w)⁻¹) x z)^2 = w x * (M x z)^2 / w z := by
  rw [orthConj_entry w M hw]
  rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (hw x).le, Real.sq_sqrt (hw z).le]
  ring

lemma weighted_collision_orthGram (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (t : ℝ) :
    (∑ x, ∑ z, w x * (heat (rateLap w a) t x z)^2 / w z) =
      ∑ x, ∑ z, (heat (orthLap w a) t x z)^2 := by
  rw [heat_massConj w a hw]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦
    (orthConj_sq w (heat (rateLap w a) t) hw x z).symm


/-- The probability density of the point-start heat relative to stationary
    mass, expressed in unweighted coordinates. -/
def heatDensity (w : V → ℝ) (a : V → V → ℝ) (i : V) (t : ℝ) : V → ℝ :=
  fun z ↦ heat (rateLap w a) t i z / w z

lemma density_orth_row (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (i j : V) (t : ℝ) :
    heat (orthLap w a) t i j =
      Real.sqrt (w i) * orthVec w (heatDensity w a i t) j := by
  rw [heat_massConj w a hw, orthConj_entry w _ hw]
  unfold orthVec heatDensity
  have hn := ne_of_gt (Real.sqrt_pos.mpr (hw j))
  field_simp [hn, ne_of_gt (hw j)]
  rw [Real.sq_sqrt (hw j).le]

/-- Exact row-energy bridge from the weighted Dirichlet form to the actual
    matrix Gram derivative. -/
theorem density_row_energy (w : V → ℝ) (a c : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (i : V) (t : ℝ) :
    (heat (orthLap w a) t * orthLap w c * (heat (orthLap w a) t)ᵀ) i i =
      w i * bilinear c (heatDensity w a i t) (heatDensity w a i t) := by
  let P := heat (orthLap w a) t
  let F := orthVec w (heatDensity w a i t)
  let S := orthLap w c
  have hrow : ∀ j, P i j = Real.sqrt (w i) * F j := fun j ↦ density_orth_row w a hw i j t
  have hinner : ∀ j, (S * Pᵀ) j i = Real.sqrt (w i) * (S *ᵥ F) j := by
    intro j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    simp_rw [hrow]
    unfold Matrix.mulVec dotProduct
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ ↦ by ring
  change (P * S * Pᵀ) i i = w i * bilinear c _ _
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [hrow, hinner]
  rw [← orthLap_quadratic w c hw (heatDensity w a i t)]
  change (∑ j, Real.sqrt (w i) * F j * (Real.sqrt (w i) * (S *ᵥ F) j)) =
      w i * dotProduct F (S *ᵥ F)
  unfold dotProduct
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    calc
      _ = (Real.sqrt (w i))^2 * (F j * (S *ᵥ F) j) := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i).le]

theorem density_row_norm (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (i : V) (t : ℝ) :
    (heat (orthLap w a) t * (heat (orthLap w a) t)ᵀ) i i =
      w i * (∑ z, w z * (heatDensity w a i t z)^2) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  simp_rw [density_orth_row w a hw i _ t]
  unfold orthVec
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    calc
      _ = (Real.sqrt (w i))^2 * ((Real.sqrt (w z))^2 * (heatDensity w a i t z)^2) := by ring
      _ = _ := by rw [Real.sq_sqrt (hw i).le, Real.sq_sqrt (hw z).le]

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.heat_uniformized
#print axioms KiwiLean.S0001.Cut.weighted_collision_orthGram

#print axioms KiwiLean.S0001.Cut.density_row_energy
#print axioms KiwiLean.S0001.Cut.density_row_norm
