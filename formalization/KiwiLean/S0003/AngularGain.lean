import KiwiLean.S0003.BallProfile

/-! A dimension-dependent positive angular gain. A fixed cap
about a direction of displacement sees a radial increment at
least one quarter of that displacement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Polar
open Arrangement

variable {d : ℕ}

def gain (v θ : Direction d) := max 0 (⟪θ.val,v.val⟫ - 3/4)

lemma gain_cont : Continuous (Function.uncurry (gain (d := d))) := by
  unfold Function.uncurry gain
  fun_prop

instance direction_inhabited (d : ℕ) [NeZero d] : Nonempty (Direction d) :=
  ⟨⟨EuclideanSpace.single (0:Fin d) 1,by simp [EuclideanSpace.single,PiLp.norm_single]⟩⟩

theorem gain_uniform (d : ℕ) [NeZero d] :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Direction d, c ≤ ∫ θ, gain v θ ∂uniform d := by
  have K : Continuous (fun v => ∫ θ, gain v θ ∂uniform d) := by
    simpa only [Measure.restrict_univ] using!
      (continuous_parametric_integral_of_continuous (μ := uniform d) (f := gain)
        gain_cont isCompact_univ)
  obtain ⟨v,_,b⟩ := isCompact_univ.exists_isMinOn univ_nonempty K.continuousOn
  have V : Continuous (gain v) := gain_cont.comp (continuous_const.prodMk continuous_id)
  have H : gain v v ≠ 0 := by
    unfold gain
    rw [real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
    norm_num
  have G := V.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := uniform d) (HasCompactSupport.of_compactSpace _)
    (fun θ => le_max_left _ _) H
  exact ⟨_,G,fun w => b (mem_univ w)⟩

lemma rise_gain {s p : ℝ} (a : 0 ≤ s) (h : s ≤ 1) (k : p ≤ 1) :
    s * max 0 (p-3/4) ≤ max 0 (rise 1 s (s*p)) := by
  rcases le_total p (3/4) with r|r
  · rw [max_eq_left (sub_nonpos.mpr r),mul_zero]
    exact le_max_left _ _
  have B : 1 + s/4 ≤ 1 + rise 1 s (s*p) := by
    rw [←ray_iff a h (by positivity)]
    nlinarith [mul_nonneg a (sub_nonneg.mpr r),
      mul_nonneg (sq_nonneg s) (sub_nonneg.mpr r),mul_nonneg a (sub_nonneg.mpr h)]
  rw [max_eq_right (sub_nonneg.mpr r)]
  exact le_trans (by nlinarith : s * (p-3/4) ≤ s/4)
    ((by linarith : s/4 ≤ rise 1 s (s*p)).trans (le_max_right _ _))

end Polar
end KiwiLean.S0003
