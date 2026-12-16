import KiwiLean.R191.PolarSupport
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # R191 §2: inscribed polar simplex and dual cross-polytope

This is the compact analogue of the finite replacement argument in
`KiwiLean.P9a.Geometry.maximal_frame`. The transpose calculation follows
the determinant conjugacy in R193, now for the true Euclidean pairing.
-/
set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal InnerProductSpace

noncomputable section
namespace KiwiLean.R191

variable {d : ℕ} {D : Set (Ambient d)}

/-- Maximizing over the whole polar controls *every* coordinate of
*every* point of the polar by one, without a symmetry hypothesis. -/
theorem maximal_polar_frame (hD : IsCompact D) (h0 : (0 : Ambient d) ∈ interior D) :
    ∃ b : Basis (Fin d) ℝ (Ambient d), (∀ i, b i ∈ polar D) ∧
      ∀ ξ ∈ polar D, ∀ i, |b.equivFun ξ i| ≤ 1 := by
  let e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let U := {v : Fin d → Ambient d | ∀ i, v i ∈ polar D}
  have hu : IsCompact U := isCompact_pi_infinite (s := fun _ : Fin d => polar D)
    (fun _ => isCompact_polar hD h0)
  obtain ⟨r, hr, hb⟩ := polar_contains_ball hD
  let w := fun i => r • e i
  have hw : w ∈ U := by
    intro i
    apply hb
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      show ‖e i‖ = 1 from (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one i, mul_one]
  have hc : Continuous (fun v => |e.det v|) := e.continuous_toMatrix.matrix_det.abs
  obtain ⟨v, hv, hmax⟩ := hu.exists_isMaxOn ⟨w, hw⟩ hc.continuousOn
  have hpos : 0 < |e.det v| := by
    refine lt_of_lt_of_le ?_ (hmax hw)
    change 0 < |e.det (fun i => r • e i)|
    rw [e.det.map_smul_univ (fun _ => r) e, e.det_self, smul_eq_mul, mul_one,
      Finset.prod_const]
    exact abs_pos.mpr (pow_ne_zero _ hr.ne')
  obtain ⟨hi, hs⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (abs_pos.mp hpos))
  let b := Basis.mk hi hs.ge
  refine ⟨b, ?_, ?_⟩
  · simpa only [b, Basis.coe_mk] using (show ∀ i, v i ∈ polar D from hv)
  intro ξ hξ i
  have hwξ : Function.update v i ξ ∈ U := by
    intro j
    by_cases h : j = i
    · simpa [h] using hξ
    simpa [h] using hv j
  have heq := congrArg (fun l : Ambient d →ₗ[ℝ] ℝ => l ξ)
    (e.det_smul_mk_coord_eq_det_update hi hs.ge i)
  change e.det v * b.equivFun ξ i = e.det (Function.update v i ξ) at heq
  have hm : |e.det (Function.update v i ξ)| ≤ |e.det v| := hmax hwξ
  rw [← heq, abs_mul] at hm
  exact (mul_le_mul_iff_right₀ hpos).mp (by rwa [mul_one])

private def riesz : Ambient d ≃ₗ[ℝ] Dual ℝ (Ambient d) :=
  LinearMap.BilinForm.toDual (innerₗ (Ambient d))
    ⟨fun x hx => (inner_self_eq_zero (𝕜 := ℝ)).mp (hx x),
     fun x hx => (inner_self_eq_zero (𝕜 := ℝ)).mp (hx x)⟩

def frameTranspose (e : Ambient d ≃ₗ[ℝ] Ambient d) : Ambient d ≃ₗ[ℝ] Ambient d :=
  (riesz.trans e.dualMap).trans riesz.symm

theorem inner_frameTranspose (e : Ambient d ≃ₗ[ℝ] Ambient d) (x y : Ambient d) :
    ⟪frameTranspose e x, y⟫_ℝ = ⟪x, e y⟫_ℝ := by
  change riesz (frameTranspose e x) y = riesz x (e y)
  simp only [frameTranspose, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply]

theorem det_frameTranspose (e : Ambient d ≃ₗ[ℝ] Ambient d) :
    (frameTranspose e).toLinearMap.det = e.toLinearMap.det := by
  have hc : LinearEquiv.det (frameTranspose e) = LinearEquiv.det e.dualMap :=
    LinearEquiv.det_conj e.dualMap riesz.symm
  rw [← LinearEquiv.coe_det, hc, LinearEquiv.coe_det]
  exact LinearMap.det_dualMap e.toLinearMap

/-- Apply the basis columns to the ordinary coordinates of a Euclidean vector. -/
def frameMap (b : Basis (Fin d) ℝ (Ambient d)) : Ambient d ≃ₗ[ℝ] Ambient d :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans b.equivFun.symm

def orthantSimplex (d : ℕ) : Set (Ambient d) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

def crossPolytope (d : ℕ) : Set (Ambient d) := {u | ∑ i, |u i| ≤ 1}

theorem simplex_image_subset (b : Basis (Fin d) ℝ (Ambient d)) (hb : ∀ i, b i ∈ polar D) :
    frameMap b '' orthantSimplex d ⊆ polar D := by
  rintro _ ⟨u, hu, rfl⟩ x hx
  change ⟪x, b.equivFun.symm u.ofLp⟫_ℝ ≤ 1
  rw [Basis.equivFun_symm_apply, inner_sum]
  refine le_trans (Finset.sum_le_sum ?_) hu.2
  intro i _
  rw [real_inner_smul_right]
  exact mul_le_of_le_one_right (hu.1 i) (hb i x hx)

private theorem inner_bound (u v : Ambient d) (hu : u ∈ crossPolytope d)
    (hv : ∀ i, |v i| ≤ 1) : |⟪u, v⟫_ℝ| ≤ 1 := by
  rw [PiLp.inner_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans hu)
  intro i _
  rw [Real.inner_apply, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hv i)

/-- The inverse transpose of the frame sends the full cross-polytope
into the centered Macbeath region. This is the dual basis step. -/
theorem cross_preimage_subset (hD : IsClosed D) (hc : Convex ℝ D) (h0 : (0 : Ambient d) ∈ D)
    (b : Basis (Fin d) ℝ (Ambient d)) (hb : ∀ ξ ∈ polar D, ∀ i, |b.equivFun ξ i| ≤ 1) :
    frameTranspose (frameMap b) ⁻¹' crossPolytope d ⊆ macbeath D 0 := by
  intro x hx
  have bound (ξ : Ambient d) (hξ : ξ ∈ polar D) : |⟪x, ξ⟫_ℝ| ≤ 1 := by
    have hh := inner_bound (frameTranspose (frameMap b) x) ((frameMap b).symm ξ) hx
      (hb ξ hξ)
    rwa [inner_frameTranspose, LinearEquiv.apply_symm_apply] at hh
  refine ⟨mem_of_forall_polar hD hc h0 (fun ξ hξ => (le_abs_self _).trans (bound ξ hξ)), ?_⟩
  apply mem_of_forall_polar hD hc h0
  intro ξ hξ
  rw [zero_add, zero_sub, inner_neg_left]
  exact (neg_le_abs _).trans (bound ξ hξ)

/-- Cancellation of the determinant and inverse determinant works
directly in extended Lebesgue volume. -/
theorem volume_dual_images (e : Ambient d ≃ₗ[ℝ] Ambient d) (S T : Set (Ambient d)) :
    volume (e '' S) * volume (frameTranspose e ⁻¹' T) = volume S * volume T := by
  let a := ENNReal.ofReal |e.toLinearMap.det|
  have hpos := abs_pos.mpr e.isUnit_det'.ne_zero
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have hb : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hS : volume (e '' S) = a * volume S := Measure.addHaar_image_linearMap volume e.toLinearMap S
  have hT : volume (frameTranspose e ⁻¹' T) = a⁻¹ * volume T := by
    rw [Measure.addHaar_preimage_linearEquiv volume, LinearEquiv.det_coe_symm,
      det_frameTranspose, abs_inv, ENNReal.ofReal_inv_of_pos hpos]
  rw [hS, hT, mul_mul_mul_comm, ENNReal.mul_inv_cancel ha hb, one_mul]

end KiwiLean.R191
end
