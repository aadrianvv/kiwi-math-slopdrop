import KiwiLean.P4b.QuarterIncrements
import KiwiLean.P4b.QuarterContacts

/-! Integrating the velocity block on either side of a contact point
recovers precisely the tangent-subtracted area on that side. -/
namespace KiwiLean.P4b.FBM
open Set Real intervalIntegral
open scoped unitInterval
noncomputable section

variable (F : FBM (1/2)) {a T t : ℝ}

private lemma rescale_time {t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T) :
    T * (rescale T t : ℝ) = t := by
  have hm : t / T ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht hT.le, (div_le_one hT).2 ht'⟩
  rw [rescale,projIcc_of_mem _ hm]
  exact mul_div_cancel₀ _ hT.ne'

theorem areaCLM_past (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T) (ω : F.Ω) :
    areaCLM T t (F.past a T ω) =
      Quarter.back (fun s ↦ F.B s ω) (F.area ω) a t := by
  have hc : Continuous (fun u ↦ F.B (a-u) ω) :=
    (F.paths ω).comp (continuous_const.sub continuous_id)
  calc
    _ = ∫ u in (0:ℝ)..t, F.B a ω - F.B (a-u) ω := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht] at hu
      change F.B a ω - F.B (a-T*(rescale T u:ℝ)) ω = _
      rw [rescale_time hT hu.1 (hu.2.trans ht')]
    _ = _ := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,sub_zero,
        integral_comp_sub_left (fun u ↦ F.B u ω),sub_zero,Quarter.back,area,area]
      linarith only [integral_add_adjacent_intervals (μ := MeasureTheory.volume) ((F.paths ω).intervalIntegrable 0 (a-t))
        ((F.paths ω).intervalIntegrable _ a)]

theorem areaCLM_future (hT : 0 < T) (ht : 0 ≤ t) (ht' : t ≤ T) (ω : F.Ω) :
    areaCLM T t (F.future a T ω) =
      Quarter.forth (fun s ↦ F.B s ω) (F.area ω) a t := by
  have hc : Continuous (fun u ↦ F.B (a+u) ω) :=
    (F.paths ω).comp (continuous_const.add continuous_id)
  calc
    _ = ∫ u in (0:ℝ)..t, F.B (a+u) ω - F.B a ω := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht] at hu
      change F.B (a+T*(rescale T u:ℝ)) ω - F.B a ω = _
      rw [rescale_time hT hu.1 (hu.2.trans ht')]
    _ = _ := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,sub_zero,
        integral_comp_add_left (fun u ↦ F.B u ω),add_zero,Quarter.forth,area,area]
      linarith only [integral_add_adjacent_intervals (μ := MeasureTheory.volume) ((F.paths ω).intervalIntegrable 0 a)
        ((F.paths ω).intervalIntegrable _ (a+t))]

#print axioms areaCLM_past
#print axioms areaCLM_future
end
end KiwiLean.P4b.FBM
