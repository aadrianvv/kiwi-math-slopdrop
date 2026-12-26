import KiwiLean.R033.SignedLaplaceIntegral
import KiwiLean.R033.PhysicalCutPosterior

/-! Scale the primitive by the square root of the actual cutoff. The
result is bounded by the very same height as in the two-sign posterior. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem LaplaceRep.sum_div {ι : Type} [Fintype ι] {D : ι → ℝ} {f : ι → ℝ → ℝ}
    (law : ∀ i, LaplaceRep (D i) (f i)) {r : ℝ} (rp : 0 < r) :
    LaplaceRep ((∑ i, D i)/r) (fun w => (∑ i, f i w)/r) := by
  unfold LaplaceRep at law
  choose a b bound using law
  have B (g : ι → LaplaceDual) (bg : ∀ i, ‖g i‖ ≤ D i) :
      ‖r⁻¹ • ∑ i, g i‖ ≤ (∑ i, D i)/r := by
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (Finset.sum_nonneg
      (fun i _ => (g i).opNorm_nonneg.trans (bg i))) rp.le) ?_
    intro x
    rw [smul_apply,sum_apply,smul_eq_mul,norm_mul,Real.norm_eq_abs (r⁻¹),
      abs_of_pos (inv_pos.mpr rp),div_eq_inv_mul,mul_assoc,Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans ?_) (inv_nonneg.mpr rp.le)
    exact Finset.sum_le_sum fun i _ => ((g i).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (bg i) (norm_nonneg _))
  refine ⟨_,_,B a (fun i => (bound i).1),B b (fun i => (bound i).2.1),?_⟩
  intro w
  simp only [fun i => (bound i).2.2 w,laplaceRead,ContinuousMap.coe_mk,
    smul_apply,sum_apply,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem right_height_term (F : FBM (1/2)) {h i : ℕ} (hi : i < prefixCover h) (z : F.Ω) :
    ‖F.block (actualStart i) z‖ / sqrt ((h:ℝ)+2) ≤ sqrt 2 * blockHeight F (actualStart i) z *
      exp (-|cutClock i - cutClock (prefixCover h)|/2) := by
  let a := actualStart i
  let b := actualStart (prefixCover h)
  let R : ℝ := (h:ℝ)+2
  have ap : 0 < a := actualStart_pos i
  have rp : 0 < R := by unfold R; positivity
  have bp : 0 < b := actualStart_pos _
  have ra : R ≤ b := by
    unfold b
    rw [actualStart_eq]
    exact add_le_add (by exact_mod_cast prefixCover_large h) le_rfl
  have ab := (actualStart_cover_lt hi).le.trans ra
  have br : b ≤ 2*R := mul_le_mul_of_nonneg_left (prefixCover_size h) (by norm_num)
  have ex : exp (-|log a - log b|/2) = sqrt a / sqrt b := by
    rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log ap ab)),neg_neg,sub_div,exp_sub,
      exp_half,exp_half,exp_log ap,exp_log bp]
  change ‖F.block a z‖ / sqrt R ≤ sqrt 2 * (‖F.block a z‖ / sqrt a) * exp (-|log a-log b|/2)
  rw [ex]
  have lt := sqrt_le_sqrt br
  rw [sqrt_mul (by norm_num)] at lt
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left lt (norm_nonneg (F.block a z))]

theorem right_laplace_rep (F : FBM (1/2)) (h : ℕ) (z : DyadicWorld F) (sg : Bool) (J : ℝ) :
    LaplaceRep (physicalCutHeight F h (fun i => cutSign sg (z i).1) (cutClock (prefixCover h)))
      (fun w => rightReference F z h J sg false w / sqrt ((h:ℝ)+2)) := by
  let e := fun i : ℕ => cutSign sg (z i).1
  let R : ℝ := (h:ℝ)+2
  let D := fun i : Fin (prefixCover h) => ‖F.block (dyadOld h i) (e i.val)‖
  let f := fun (i : Fin (prefixCover h)) w =>
    rightBrown F (e i.val) false w R J (dyadOld h i) (dyadNew h i)
  have rp : 0 < R := by unfold R; positivity
  have law (i) : LaplaceRep (D i) (f i) := by
    have ap : 0 < dyadOld h i := actualStart_pos _
    apply laplace_integral ap.le (dyadOld_lt h i).le (min_le_left ..) rp
      ((F.paths (e i.val)).comp (continuous_id.sub continuous_const))
    intro y hy
    have hi : y ≤ 2*dyadOld h i := hy.2.trans (min_le_right ..)
    have H := (F.block (dyadOld h i) (e i.val)).norm_coe_le_norm
      (rescale (dyadOld h i) (y-dyadOld h i))
    rw [F.block_rescale ap (sub_nonneg.mpr hy.1) (by linarith only [hi]),Real.norm_eq_abs] at H
    exact H
  have height : (∑ i, D i)/sqrt R ≤ physicalCutHeight F h e (cutClock (prefixCover h)) := by
    rw [physicalCutHeight,cutHeight,← Fin.sum_univ_eq_sum_range,Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => right_height_term F i.isLt (e i.val)
  obtain ⟨a,b,ha,hb,eq⟩ := LaplaceRep.sum_div law (sqrt_pos.mpr rp)
  refine ⟨a,b,ha.trans height,hb.trans height,?_⟩
  intro w
  dsimp only
  rw [rightReference,←Fin.sum_univ_eq_sum_range]
  exact eq w

#print axioms right_laplace_rep
end KiwiLean.R033
