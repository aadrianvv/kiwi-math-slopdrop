import KiwiLean.S0006.FixedRadial
import Mathlib.Topology.MetricSpace.Lipschitz

/-! The radial function of the fixed-dimensional counterexamples is Lipschitz
uniformly in the shallow parameter. The mixed-quotient identity below avoids
differentiating a cutoff near the axis. -/
namespace KiwiLean.S0006
open Set Metric

private lemma scaledSquare_diff (a b A B L : ℝ) (hA : 0 < A) (hB : 0 < B)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (h1 : |a-b| ≤ L) (h2 : |A-B| ≤ L) :
    |a^2/A-b^2/B| ≤ 3*L := by
  have ha' : |a/A| ≤ 1 := by rw [abs_div,abs_of_pos hA]; exact (div_le_one hA).mpr ha
  have hb' : |b/B| ≤ 1 := by rw [abs_div,abs_of_pos hB]; exact (div_le_one hB).mpr hb
  have hc : |a/A+b/B| ≤ 2 := (abs_add_le ..).trans (by linarith)
  have he : |(a/A)*(b/B)| ≤ 1 := calc
    _ = _ := abs_mul _ _
    _ ≤ 1*1 := mul_le_mul ha' hb' (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1
  have eqn : a^2/A-b^2/B = (a/A+b/B)*(a-b) + ((a/A)*(b/B))*(B-A) := by
    field_simp [hA.ne',hB.ne']
    ring
  rw [eqn]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  have hl := mul_le_mul hc h1 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  have hr := mul_le_mul he (show |B-A| ≤ L by rw [abs_sub_comm B A]; exact h2) (abs_nonneg _) zero_le_one
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma gauge_lip_on_sphere {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1/4) (e : E) (he : ‖e‖ = 1)
    (u v : sphere (0:E) 1) :
    |shallowScalarGauge s (axial e (u:E)) ‖transverse e u‖ -
      shallowScalarGauge s (axial e (v:E)) ‖transverse e v‖| ≤ 2*‖(u:E)-v‖ := by
  let a := axial e (u:E)
  let b := axial e (v:E)
  let r := ‖transverse e (u:E)‖
  let t := ‖transverse e (v:E)‖
  let L := ‖(u:E) - v‖
  let A := max |a| r
  let B := max |b| t
  have hL : 0 ≤ L := norm_nonneg _
  have hab : |a-b| ≤ L := by
    change |axial e (u:E) - axial e (v:E)| ≤ _
    rw [← map_sub]
    simpa only [axial_apply,he,one_mul] using abs_real_inner_le_norm e ((u:E)-v)
  have hab' : |(|a|) - (|b|)| ≤ L := (abs_abs_sub_abs_le a b).trans hab
  have hrt : |r-t| ≤ L := by
    apply (abs_norm_sub_norm_le (transverse e (u:E)) (transverse e (v:E))).trans
    rw [← map_sub]
    have hn := norm_decompose e he ((u:E)-v)
    change ‖transverse e ((u:E)-v)‖ ≤ ‖(u:E)-v‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [sq_nonneg (axial e ((u:E)-v))]
  have hAB : |A-B| ≤ L := (abs_max_sub_max_le_max _ _ _ _).trans (max_le hab' hrt)
  have hq := scaledSquare_diff a b A B L (shallow_denom_pos e he u) (shallow_denom_pos e he v)
    (le_max_left _ _) (le_max_left _ _) hab hAB
  have hrem : |(r - s*a^2/A) - (t - s*b^2/B)| ≤ 2*L := by
    have hh : (r-s*a^2/A)-(t-s*b^2/B) = (r-t) + -(s*(a^2/A-b^2/B)) := by ring
    rw [hh]
    apply (abs_add_le ..).trans
    rw [abs_neg,abs_mul,abs_of_nonneg hs]
    have hmul := mul_le_mul hs1 hq (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    linarith
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by linarith) hrem)

theorem shallow_radius_le_two {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1/4) (e : E) (he : ‖e‖=1)
    (u : sphere (0:E) 1) : shallowRadius s e u ≤ 2 := by
  have hh := (shallow_radial hs e he u _ (shallow_radius_pos s e he u).le).2 le_rfl
  have hr := shallow_subset_outer hs1 e he hh
  have hu : ‖(u:E)‖ = 1 := by simp
  simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (shallow_radius_pos s e he u),hu,mul_one] using hr

/-- An explicit absolute Lipschitz constant for every shallow radial function. -/
theorem shallow_radius_lipschitz {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1/4) (e : E) (he : ‖e‖=1) :
    LipschitzWith 8 (shallowRadius s e) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  let A := shallowScalarGauge s (axial e (u:E)) ‖transverse e u‖
  let B := shallowScalarGauge s (axial e (v:E)) ‖transverse e v‖
  let L := ‖(u:E)-v‖
  have hA : 0 < A := shallow_gauge_pos s e he u
  have hB : 0 < B := shallow_gauge_pos s e he v
  have hp : |A-B| ≤ 2*L := gauge_lip_on_sphere hs hs1 e he u v
  have ha : A⁻¹ ≤ 2 := shallow_radius_le_two hs hs1 e he u
  have hb : B⁻¹ ≤ 2 := shallow_radius_le_two hs hs1 e he v
  have hP : A⁻¹ * B⁻¹ ≤ 4 := (mul_le_mul ha hb (inv_nonneg.mpr hB.le) (by norm_num)).trans_eq (by norm_num)
  have hw : A⁻¹ - B⁻¹ = -(A-B)*(A⁻¹*B⁻¹) := by field_simp [hA.ne',hB.ne']; ring
  rw [Real.dist_eq]
  change |A⁻¹-B⁻¹| ≤ 8*dist (u:E) (v:E)
  rw [dist_eq_norm]
  change |A⁻¹-B⁻¹| ≤ 8*L
  rw [hw,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hA.le) (inv_nonneg.mpr hB.le))]
  have h := mul_le_mul hp hP (mul_nonneg (inv_nonneg.mpr hA.le) (inv_nonneg.mpr hB.le))
    (mul_nonneg (by norm_num) (norm_nonneg ((u:E)-v)))
  linarith

end KiwiLean.S0006
#print axioms KiwiLean.S0006.shallow_radius_lipschitz
