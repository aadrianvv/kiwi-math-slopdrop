import KiwiLean.P5e.TubeEntrance
import KiwiLean.P5e.AnchorExit

namespace KiwiLean.P5e.Tube
open Metric Set KiwiLean.P5d Pieces MeasureTheory Restart
open scoped NNReal ENNReal
noncomputable section

def scaledPosition (x : Path) (s : ℝ≥0) (R : ℝ) : Plane :=
  ((x s 0 - 1)/R,(x s 1 - 1)/R)

theorem horizontal_on_shift {x : Path} {u r : ℝ≥0} {R L D : ℝ}
    (hu : (u:ℝ≥0∞) < entrance x) (hR : 0 < R) (hr : Real.sqrt (r:ℝ) = R)
    (hL : 0 ≤ L) (hD : 1 ≤ D) (hy : (scaledPosition x u R).2 ≤ -1)
    (hw : normWindow r (shift x u) ∈ follows (horizontal (scaledPosition x u R) L D) (1/2)) :
    entrance x ≠ ∞ ∧ L*R ≤ x (entrance x).toNNReal 0-1 := by
  obtain ⟨hend,hcross⟩ := horizontal_geometry hD hy hL hw
  refine Bonus.exit_on_shift hu hR hr ?_ ?_
  · intro c
    fin_cases c
    · exact hend.1
    · exact hend.2
  · exact hcross

/-- Transport the normalized elbow to the original path, including
the entire first steering window and the endpoint error. -/
theorem enter_on_shift {x : Path} {u r : ℝ≥0} {R a D e : ℝ}
    (hu : (u:ℝ≥0∞) < entrance x) (hR : 0 < R) (hr : Real.sqrt (r:ℝ) = R)
    (hD : a ≤ D) (he : e < a)
    (hz : min (scaledPosition x u R).1 (scaledPosition x u R).2 ≤ -a)
    (hw : normWindow r (shift x u) ∈ follows (enter (scaledPosition x u R) D) e) :
    ((u+r:ℝ≥0):ℝ≥0∞) < entrance x ∧
      |x (u+r) 0 - 1 - D*R| ≤ e*R ∧ |x (u+r) 1 - 1 + D*R| ≤ e*R := by
  obtain ⟨hend,hcross⟩ := enter_geometry hD he hz hw
  have hp : 0 < r := by
    have hh := Real.sqrt_pos.mp (show 0 < Real.sqrt (r:ℝ) by rwa [hr])
    exact_mod_cast hh
  refine ⟨?_,?_⟩
  · by_contra! hle
    obtain ⟨v,hv,hq⟩ := (hit_le_iff Q_closed x (u+r)).mp hle
    have hv' : u ≤ v := ENNReal.coe_le_coe.mp (hu.le.trans (hit_le hq))
    obtain ⟨t,ht⟩ := Bonus.window_time hp hv' hv
    have hh₀ : 0 ≤ (x u 0-1)/R + normWindow r (shift x u) t 0 := by
      rw [Bonus.normalized_coord x u hr,ht]
      exact div_nonneg (sub_nonneg.mpr (hq 0)) hR.le
    have hh₁ : 0 ≤ (x u 1-1)/R + normWindow r (shift x u) t 1 := by
      rw [Bonus.normalized_coord x u hr,ht]
      exact div_nonneg (sub_nonneg.mpr (hq 1)) hR.le
    exact (hcross t).not_ge (le_min hh₀ hh₁)
  · have hh : |(x u 0-1)/R + normWindow r (shift x u) 1 0 - D| ≤ e ∧
        |(x u 1-1)/R + normWindow r (shift x u) 1 1 - (-D)| ≤ e := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hend
      have h := max_le_iff.mp hend
      exact ⟨h.1,h.2⟩
    rw [Bonus.normalized_coord x u hr, Bonus.normalized_coord x u hr, time_one, mul_one] at hh
    constructor
    · obtain ⟨hl,hh'⟩ := abs_le.mp hh.1
      have hl' : -e+D ≤ (x (u+r) 0-1)/R := by linarith only [hl]
      have hh'' : (x (u+r) 0-1)/R ≤ e+D := by linarith only [hh']
      refine abs_le.mpr ⟨?_,?_⟩ <;>
        nlinarith only [(le_div_iff₀ hR).mp hl', (div_le_iff₀ hR).mp hh'']
    · obtain ⟨hl,hh'⟩ := abs_le.mp hh.2
      have hl' : -e-D ≤ (x (u+r) 1-1)/R := by linarith only [hl]
      have hh'' : (x (u+r) 1-1)/R ≤ e-D := by linarith only [hh']
      refine abs_le.mpr ⟨?_,?_⟩ <;>
        nlinarith only [(le_div_iff₀ hR).mp hl', (div_le_iff₀ hR).mp hh'']

#print axioms horizontal_on_shift
#print axioms enter_on_shift
end
end KiwiLean.P5e.Tube
