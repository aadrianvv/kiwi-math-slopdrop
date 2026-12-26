import KiwiLean.S0003.TestResidual
import KiwiLean.S0003.LabelTail
import KiwiLean.S0003.ProjectionWidth
import KiwiLean.S0003.ChartChance

/-! Compact-uniform approximation by finite tests, using a
summable bound that depends on the chart family and mesh pitch. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ}

lemma site_sum (i : Label d) {c : ℝ} (p : 0 < c) :
    c * (∑ k, |(i k : ℝ)|) ≤ d * ‖site c i‖ := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _k : Fin d, ‖site c i‖ := by
      apply Finset.sum_le_sum
      intro k _
      simpa only [site,Real.norm_eq_abs,abs_mul,abs_of_pos p] using
        norm_le_pi_norm (site c i) k
    _ = _ := by simp

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

variable (C : Continuous F)
    [Measure.IsOpenPosMeasure ν]
    (b : ∃ t : Fin d → Θ, jac (fun i => F (t i)) ≠ 0)
    {K : Set (Chart d)} (k : IsCompact K) (a : ∀ A ∈ K, 0 < jacobian A)
    {β c : ℝ} (bp : 0 < β) (cp : 0 < c) (dp : 0 < d)

include C b k a bp cp dp

omit [SecondCountableTopology Θ] in
lemma site_decay :
    ∃ r : ℝ, 0 < r ∧ ∀ A ∈ K, ∀ i : Label d,
      sameProbability ν (chartForms F A) β {site c i} ≤ weight r i := by
  obtain ⟨s,h,g⟩ := projected_lower ν F C b k a
  refine ⟨β/2*s*c/d,by positivity,fun A hA i => ?_⟩
  rw [sameProbability,projected_width,weight,Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g A hA (site c i)) (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have H := mul_le_mul_of_nonneg_left (site_sum i cp) (show 0 ≤ β/2*s by positivity)
  linarith

theorem finite_chart_approx {ε : ℝ} (ep : 0 < ε) :
    ∃ t : Finset (Label d), (∀ i ∈ t, i < 0) ∧ ∀ u : Finset (Label d),
      t ⊆ u → (∀ i ∈ u, i < 0) → ∀ A ∈ K,
        0 ≤ chartTest ν F β A (u.image (site c)) - chartChance ν F β c A ∧
        chartTest ν F β A (u.image (site c)) - chartChance ν F β c A ≤ ε := by
  obtain ⟨r,h,g⟩ := site_decay ν F C b k a bp cp dp
  obtain ⟨t,p,j⟩ := label_tail d h ep
  refine ⟨t,p,fun u e f A ha => ?_⟩
  have H : Continuous (chartForms F A) := C.clm_comp continuous_const
  have J : (↑(u.image (site c)) : Set (Coord d)) ⊆ earlier d c := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,f i hi,rfl⟩
  refine ⟨sub_nonneg.mpr (noHit_le ν _ (fun x => H.clm_apply continuous_const) bp.le J),?_⟩
  rw [sub_le_comm]
  apply test_error ν _ H bp.le
  intro v hv m
  exact (Finset.sum_le_sum fun i _ => g A ha i).trans (j v (Disjoint.mono_right e hv) m)

end Arrangement
end KiwiLean.S0003
