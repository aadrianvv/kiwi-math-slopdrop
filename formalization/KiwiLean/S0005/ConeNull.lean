import KiwiLean.S0005.ConeRecords
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! # A Gaussian displacement almost surely separates two record sets -/
noncomputable section
namespace KiwiLean.S0005.Ends
open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal
set_option autoImplicit false

def differences (K d : ℝ) (p : PathSpace × PathSpace) (x : ℝ × ℝ) :=
  ((x.1-x.2)/√d,(ordinate K p.1 x.1 - ordinate K p.2 x.2)/√d)

variable {K d : ℝ} {p : PathSpace × PathSpace}

theorem difference_lipschitz (hk : 0 ≤ K) (hd : 0 < d) :
    LipschitzOnWith (⟨2*(K+1)/√d,by positivity⟩ : ℝ≥0) (differences K d p)
      (levels K p.1 ×ˢ levels K p.2) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have a : |x.1-y.1| ≤ dist x y := by rw [Prod.dist_eq,Real.dist_eq]; exact le_max_left ..
  have b : |x.2-y.2| ≤ dist x y := by rw [Prod.dist_eq,Real.dist_eq (x.2)]; exact le_max_right ..
  have e {l m n o : ℝ} (f : |l-n| ≤ (K+1)*dist x y) (g : |m-o| ≤ (K+1)*dist x y) :
      dist ((l-m)/√d) ((n-o)/√d) ≤ 2*(K+1)/√d * dist x y := by
    rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (sqrt_pos.mpr hd),div_mul_eq_mul_div,
      show l-m-(n-o) = (l-n)-(m-o) by ring]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (sqrt_nonneg _)
  rw [Prod.dist_eq]
  have z := mul_nonneg hk (dist_nonneg (x:=x) (y:=y))
  exact max_le (e (by linarith) (by linarith)) (e
    ((ordinate_diff hx.1 hy.1).trans (by nlinarith [dist_nonneg (x:=x) (y:=y)]))
    ((ordinate_diff hx.2 hy.2).trans (by nlinarith [dist_nonneg (x:=x) (y:=y)])))

theorem collision_null (hk : 0 ≤ K) (hd : 0 < d) (null : volume (levels K p.2) = 0) :
    planeNormal d {z | collision K p z} = 0 := by
  have ms : MeasurableSet {z | collision K p z} :=
    (measurable_const (a:=p) |>.prodMk measurable_id) (collision_closed K).measurableSet
  rw [planeNormal,Measure.map_apply (by unfold planeStep; fun_prop) ms]
  have h := gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero
  have ac : normalPair ≪ (volume : Measure (ℝ × ℝ)) := h.prod h
  apply ac
  have q := (difference_lipschitz (p:=p) hk hd).hausdorffMeasure_image_le
    (by norm_num : (0:ℝ) ≤ 2)
  rw [hausdorffMeasure_prod_real,Measure.volume_eq_prod,Measure.prod_prod,null,mul_zero,mul_zero] at q
  apply measure_mono_null _ (le_antisymm q zero_le)
  rintro x ⟨i,j,a,b,e⟩
  refine ⟨((p.1 i).re,(p.2 j).re),⟨⟨_,a,rfl⟩,⟨_,b,rfl⟩⟩,?_⟩
  have ne := (sqrt_pos.mpr hd).ne'
  simp only [differences,ordinate_at a,ordinate_at b,← Complex.sub_re,← Complex.sub_im,e]
  ext <;> simp [planeStep,mul_div_cancel_left₀ _ ne]

#print axioms collision_null
end KiwiLean.S0005.Ends
