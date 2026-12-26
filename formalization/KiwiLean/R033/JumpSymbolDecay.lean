import KiwiLean.R033.JumpVariation
import KiwiLean.R033.JumpSymbol

/-! Summation by parts controls the symbol throughout the principal frequency interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem jumpSymbol_summable {h : ℝ} (hp : 0 < h) (s : ℝ) :
    Summable (fun i : ℤ => jumpWeight h i.natAbs * cos ((i:ℝ)*h*s)) := by
  refine Summable.of_norm_bounded (jumpWeight_sum hp).summable fun i => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (jumpWeight_pos hp _)]
  exact mul_le_of_le_one_right (jumpWeight_pos hp _).le (abs_cos_le_one _)

theorem jumpSymbol_parts {h : ℝ} (hp : 0 < h) (s : ℝ) :
    |2 * sin (h*s/2) * jumpSymbol h s| ≤ 2 * jumpWeight h 0 := by
  let w := fun i : ℤ => jumpWeight h i.natAbs
  let g := fun i : ℤ => sin (((i:ℝ)+1/2)*h*s)
  let f := fun i : ℤ => w i * g i
  let e := fun i : ℤ => w i * g (i-1)
  have summ (k : ℤ → ℤ) : Summable (fun i => w i * g (k i)) := by
    refine Summable.of_norm_bounded (jumpWeight_sum hp).summable fun i => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (jumpWeight_pos hp _)]
    exact mul_le_of_le_one_right (jumpWeight_pos hp _).le (abs_sin_le_one _)
  have sf : HasSum f (∑' i, f i) := (summ id).hasSum
  have se : HasSum e (∑' i, e i) := (summ (· - 1)).hasSum
  have sh : HasSum (fun i : ℤ => e (i+1)) (∑' i, e i) :=
    (Equiv.addRight (1:ℤ)).hasSum_iff.mpr se
  have trig (i : ℤ) : g i - g (i-1) = 2 * sin (h*s/2) * cos (i*h*s) := by
    unfold g
    rw [sin_sub_sin]
    push_cast
    ring_nf
  have H : HasSum (fun i => f i - e i) (2 * sin (h*s/2) * jumpSymbol h s) := by
    refine ((jumpSymbol_summable hp s).hasSum.mul_left (2 * sin (h*s/2))).congr_fun ?_
    intro i
    unfold f e w
    rw [←mul_sub,trig]
    ring
  rw [H.unique (sf.sub se)]
  have step (i : ℤ) : |f i - e (i+1)| ≤ |w i - w (i+1)| := by
    unfold f e
    rw [add_sub_cancel_right,←sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have V := jump_variation hp
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (step i)).1) V.neg (sf.sub sh),
    hasSum_le (fun i => (abs_le.mp (step i)).2) (sf.sub sh) V⟩

theorem jumpSymbol_decay {h s : ℝ} (hp : 0 < h) (sp : 0 < s) (band : h*s ≤ π) :
    |jumpSymbol h s| ≤ 1/(2*s) := by
  have ht := Real.mul_le_sin (by positivity : 0 ≤ h*s/2) (by linarith)
  have he : 0 < 2 / π * (h*s/2) := by positivity
  have hs := jumpSymbol_parts hp s
  rw [abs_mul,abs_of_pos (mul_pos (by norm_num) (he.trans_le ht))] at hs
  apply (mul_le_mul_iff_right₀ (mul_pos two_pos he)).mp
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
    (abs_nonneg _)).trans (hs.trans ?_)
  refine (mul_le_mul_of_nonneg_left (jumpWeight_max hp _) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp

#print axioms jumpSymbol_decay
end KiwiLean.R033
