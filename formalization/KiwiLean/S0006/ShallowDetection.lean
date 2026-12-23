import KiwiLean.S0006.ShallowSection
import KiwiLean.S0006.ShallowBody
import KiwiLean.S0006.UniformCompare

/-! The exact failure event for shallow-waist bodies is contained in the
near-axis span event. This uses the orthogonal projection onto a single
vector, so it remains valid on degenerate sampled spans. -/
namespace KiwiLean.S0006
open scoped InnerProductSpace ENNReal
open Set MeasureTheory MeasureTheory.Measure Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma nearSpan_of_bad_weight {s : ℝ} (hs : 0 < s) (e x y z : E) (he : ‖e‖=1)
    (hz : z ∈ Submodule.span ℝ ({x,y}:Set E))
    (hbad : (1/2:ℝ)*‖transverse e z‖^2 < s*(axial e z)^2) :
    NearSpan (Real.sqrt (2*s)) e x y := by
  have hn : z ≠ 0 := by
    intro hz'; simp [hz'] at hbad
  have hn' := norm_pos_iff.mpr hn
  let c := axial e z / ‖z‖^2
  have hnorm : ‖e-c • z‖^2 = 1 - (axial e z)^2/‖z‖^2 := by
    rw [norm_sub_sq_real]
    simp only [norm_smul,Real.norm_eq_abs,he,one_pow,mul_pow,sq_abs,real_inner_smul_right]
    change 1 - 2*(c*axial e z) + c^2*‖z‖^2 = _
    dsimp [c]
    field_simp [hn'.ne']
    ring
  have hd := norm_decompose e he z
  have hax : (axial e z)^2 ≤ ‖z‖^2 := by
    nlinarith [sq_nonneg ‖transverse e z‖]
  have hprod := mul_le_mul_of_nonneg_left hax (show 0≤2*s by positivity)
  have hrel : ‖z‖^2-(axial e z)^2 < (2*s)*‖z‖^2 := by
    nlinarith
  have hquot : (‖z‖^2-(axial e z)^2)/‖z‖^2 < 2*s :=
    (div_lt_iff₀ (sq_pos_of_pos hn')).2 hrel
  have hres : ‖e-c • z‖^2 < 2*s := by
    rw [hnorm]
    have heq : 1 - (axial e z)^2/‖z‖^2 =
        (‖z‖^2-(axial e z)^2)/‖z‖^2 := by
      field_simp [hn'.ne']
    rw [heq]
    exact hquot
  have hdist : ‖e-c • z‖ < Real.sqrt (2*s) := by
    apply (sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (by positivity)]
  obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hz
  refine ⟨c*a,c*b,?_⟩
  rw [← smul_smul,← smul_smul,← smul_add,he,mul_one]
  exact hdist

theorem centralFailure_shallow_subset {s : ℝ} (hs : 0 < s) (e : E) (he : ‖e‖=1) :
    centralFailureFor (shallowBody s e) ⊆ nearPair (Real.sqrt (2*s)) e := by
  rintro ⟨x,y⟩ hbad
  by_contra hnear
  have hb : ∀ z ∈ Submodule.span ℝ ({x,y}:Set E), s*(axial e z)^2 ≤ (1/2:ℝ)*‖transverse e z‖^2 := by
    intro z hz
    by_contra! h
    exact hnear (nearSpan_of_bad_weight hs e x y z he hz h)
  exact hbad (convex_shallow_section_raw s hs e he _ hb)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem shallow_failure_probability {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) (e : E) (he : ‖e‖=1) :
    (uniformIn (shallowBody s e)).prod (uniformIn (shallowBody s e)) (centralFailureFor (shallowBody s e)) ≤
      ENNReal.ofReal ((2:ℝ)^(3*Module.finrank ℝ E)*(Real.sqrt (2*s))^(Module.finrank ℝ E-2)) := by
  calc
    _ ≤ (uniformIn (shallowBody s e)).prod (uniformIn (shallowBody s e)) (nearPair (Real.sqrt (2*s)) e) :=
      measure_mono (centralFailure_shallow_subset hs e he)
    _ ≤ _ := uniform_nearPair_compare (shallow_closed s e).measurableSet
      (shallow_ball_subset hs.le e he) (shallow_subset_outer hs' e he) _ (Real.sqrt_pos.mpr (by positivity)) 
      (Real.sqrt_le_one.mpr (by linarith)) e he

end KiwiLean.S0006
