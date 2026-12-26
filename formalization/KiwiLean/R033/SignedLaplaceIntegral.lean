import KiwiLean.R033.SignedLaplaceKernel
import KiwiLean.R033.PhysicalRightFrequency

/-! The two bounded functionals for one endpoint integral. Each has
operator norm at most the uniform norm of the primitive, independent
of both the frequency and the scale. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Filter Real MeasureTheory
open scoped unitInterval Topology

def LaplaceRep (D : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : LaplaceDual, ‖a‖ ≤ D ∧ ‖b‖ ≤ D ∧ ∀ w, f w = laplaceRead a b w

def laplaceCut (R y : ℝ) : I := projIcc 0 1 zero_le_one (y/R)

theorem laplaceCut_cont (R : ℝ) : Continuous (laplaceCut R) :=
  (continuous_projIcc ..).comp (continuous_id.div_const R)

theorem laplaceCut_kernel {R y : ℝ} (rp : 0 < R) (yp : 0 ≤ y) (yr : y ≤ R) (w J : ℝ) :
    laplaceKernel w (laplaceCut R y) = rightWeight false w R J y := by
  have E : y/R ∈ I := ⟨div_nonneg yp rp.le,(div_le_one rp).mpr yr⟩
  rw [laplaceKernel_apply,laplaceCut,projIcc_of_mem _ E]
  simp only [rightWeight,rightSlope,rightOffset,Bool.false_eq_true,ite_false,zero_add]
  congr 1; ring

theorem laplace_integral {q r R H : ℝ} (qp : 0 ≤ q) (qr : q ≤ r) (rr : r ≤ R)
    (rp : 0 < R) {V : ℝ → ℝ} (cv : Continuous V) (bd : ∀ y ∈ Icc q r, |V y| ≤ H) (J : ℝ) :
    LaplaceRep H (fun w => endpointIntegral q r (rightWeight false w R J)
      (fun y => rightSlope false w R * rightWeight false w R J y) V) := by
  have hp := (abs_nonneg _).trans (bd r ⟨qr,le_rfl⟩)
  let A : LaplaceDual := V r • ContinuousMap.evalCLM ℝ (laplaceCut R r)
  have ba : ‖A‖ ≤ H := by
    refine A.opNorm_le_bound hp fun f => ?_
    change ‖V r * f (laplaceCut R r)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs (V r)]
    exact mul_le_mul (bd r ⟨qr,le_rfl⟩) (f.norm_coe_le_norm _) (norm_nonneg _) hp
  let g := fun f : C(I,ℝ) => fun y => f (laplaceCut R y) * V y
  have cg (f : C(I,ℝ)) : Continuous (g f) := (f.continuous.comp (laplaceCut_cont R)).mul cv
  let L : C(I,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (∫ y in q..r, g f y)/R
      map_add' := by
        intro f k
        have E : g (f+k) = fun y => g f y + g k y := by ext; simp [g,add_mul]
        rw [E,intervalIntegral.integral_add ((cg f).intervalIntegrable ..)
          ((cg k).intervalIntegrable ..),add_div]
      map_smul' := by
        intro c f
        have E : g (c • f) = fun y => c * g f y := by ext; simp [g,mul_assoc]
        rw [E,intervalIntegral.integral_const_mul,mul_div_assoc]
        rfl }
  have bl (f) : ‖L f‖ ≤ H * ‖f‖ := by
    change ‖(∫ y in q..r, g f y)/R‖ ≤ _
    rw [norm_div,Real.norm_eq_abs R,abs_of_pos rp]
    apply (div_le_iff₀ rp).mpr
    have le : |r-q| ≤ R := by rw [abs_of_nonneg (sub_nonneg.mpr qr)]; linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left le (mul_nonneg hp (norm_nonneg _)))
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le qr] at hy
    rw [show g f y = V y * f (laplaceCut R y) from mul_comm ..,norm_mul,Real.norm_eq_abs (V y)]
    exact mul_le_mul (bd y ⟨hy.1.le,hy.2⟩) (f.norm_coe_le_norm _) (norm_nonneg _) hp
  refine ⟨A,L.mkContinuous H bl,ba,L.mkContinuous_norm_le hp bl,?_⟩
  intro w
  have E : (∫ y in q..r, rightSlope false w R * rightWeight false w R J y * V y) =
      -(w/R) * ∫ y in q..r, g (laplaceKernel w) y := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le qr] at hy
    dsimp only [g]
    rw [laplaceCut_kernel rp (qp.trans hy.1) (hy.2.trans rr) w J]
    exact mul_assoc ..
  dsimp only
  rw [endpointIntegral,E]
  change _ = V r * laplaceKernel w (laplaceCut R r) + w * ((∫ y in q..r, g (laplaceKernel w) y)/R)
  rw [laplaceCut_kernel rp (qp.trans qr) rr w J]
  ring

#print axioms laplace_integral
end KiwiLean.R033
