import KiwiLean.P5d.MeshShadow
import KiwiLean.P5d.Polygonal

/-! A weak path limit from finite-dimensional mesh convergence and one
oscillation-tail estimate. This isolates what is needed from probability
theory; in particular this theorem does not postulate Donsker's theorem. -/
namespace KiwiLean.P5d
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {d : ℕ}

def meshLaw (m : ℕ) (μ : ProbabilityMeasure (WalkPath d)) :=
  μ.map (meshSample m)

def MeshConvergence (ν : ℕ → ProbabilityMeasure (WalkPath d))
    (μ : ProbabilityMeasure (WalkPath d)) : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, Tendsto (fun n ↦ meshLaw m (ν n)) atTop (𝓝 (meshLaw m μ))

def MeshTight (ν : ℕ → ProbabilityMeasure (WalkPath d)) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ m, ∀ᶠ n in atTop,
    (ν n : Measure (WalkPath d)).real (badMesh m δ) ≤ ε

theorem meshLaw_real (m : ℕ) (μ : ProbabilityMeasure (WalkPath d))
    {S : Set (Fin (m+2) → VectorD d)} (hs : MeasurableSet S) :
    (meshLaw m μ : Measure (Fin (m+2) → VectorD d)).real S =
    (μ : Measure (WalkPath d)).real (meshSample m ⁻¹' S) :=
  congrArg ENNReal.toReal (μ.map_apply' (meshSample_continuous m).measurable.aemeasurable hs)

private theorem enlargement (μ : ProbabilityMeasure (WalkPath d)) {F : Set (WalkPath d)}
    (hF : IsClosed F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ (μ : Measure (WalkPath d)).real (Metric.cthickening (3*δ) F) ≤
      (μ : Measure (WalkPath d)).real F + ε := by
  let P := (μ : Measure (WalkPath d))
  have h := tendsto_measure_cthickening_of_isClosed (μ := P) (s := F)
    ⟨1,zero_lt_one,measure_ne_top _ _⟩ hF
  have hr := (ENNReal.tendsto_toReal (measure_ne_top P F)).comp h
  have hs : Tendsto (fun n : ℕ ↦ P.real (Metric.cthickening (1/((n:ℝ)+1)) F))
      atTop (𝓝 (P.real F)) := hr.comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn⟩ := (hs.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  refine ⟨(1/((n:ℝ)+1))/3,by positivity,?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)]
  exact hn.le

variable {ν : ℕ → ProbabilityMeasure (WalkPath d)} {μ : ProbabilityMeasure (WalkPath d)}

theorem closed_bound_of_mesh (hc : MeshConvergence ν μ) (ht : MeshTight ν)
    {F : Set (WalkPath d)} (hF : IsClosed F) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (ν n : Measure (WalkPath d)).real F ≤
      (μ : Measure (WalkPath d)).real F + ε := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨δ,hδ,henl⟩ := enlargement μ hF he
  obtain ⟨m₀,hm₀⟩ := ht δ hδ _ he
  obtain ⟨m₁,hμ₁⟩ := eventually_atTop.mp ((badMesh_vanishes μ hδ).eventually_lt_const he)
  obtain ⟨m,hmm,hc₁⟩ := hc (max m₀ m₁)
  have hm := (le_max_left m₀ m₁).trans hmm
  have hμ := hμ₁ m ((le_max_right m₀ m₁).trans hmm)
  let S := shadow m δ F
  have hs : IsClosed S := isClosed_closure
  have hl := eventual_closed_bound hc₁ hs he
  filter_upwards [hm₀,hl] with n hn hlim
  rw [meshLaw_real _ _ hs.measurableSet,meshLaw_real _ _ hs.measurableSet] at hlim
  have h₁ : (ν n : Measure (WalkPath d)).real F ≤
      (ν n : Measure (WalkPath d)).real (meshSample m ⁻¹' S) +
      (ν n : Measure (WalkPath d)).real (badMesh m δ) :=
    (measureReal_mono (shadow_upper m δ F)).trans (measureReal_union_le _ _)
  have h₂ : (μ : Measure (WalkPath d)).real (meshSample m ⁻¹' S) ≤
      (μ : Measure (WalkPath d)).real (Metric.cthickening (3*δ) F) +
      (μ : Measure (WalkPath d)).real (badMesh m δ) :=
    (measureReal_mono (shadow_lower m hδ F)).trans (measureReal_union_le _ _)
  have h₃ : (ν n : Measure (WalkPath d)).real (badMesh m δ) ≤ ε/4 :=
    (measureReal_mono (badMesh_anti δ hm)).trans hn
  linarith only [h₁,h₂,h₃,hlim,henl,hμ]

theorem weak_of_mesh (hc : MeshConvergence ν μ) (ht : MeshTight ν) :
    Tendsto ν atTop (𝓝 μ) := by
  apply tendsto_of_forall_isClosed_limsup_real_le'
  intro F hF
  have ub : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (ν n : Measure (WalkPath d)).real F) :=
    ⟨_,eventually_map.mpr (closed_bound_of_mesh hc ht hF zero_lt_one)⟩
  have lb : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ (ν n : Measure (WalkPath d)).real F) :=
    ⟨0,eventually_map.mpr (Eventually.of_forall (fun _ ↦ measureReal_nonneg))⟩
  refine (limsup_le_iff lb.isCoboundedUnder_le ub).mpr ?_
  intro b hb
  have he : 0 < (b-(μ : Measure (WalkPath d)).real F)/2 := by linarith
  filter_upwards [closed_bound_of_mesh hc ht hF he] with n hn
  linarith only [hn,hb]

theorem polygonal_second_of_mesh {Ω : Type} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {X : Ω → ℕ → VectorD d} (hX : Measurable X)
    (hc : MeshConvergence (pathLaw P X) μ) (ht : MeshTight (pathLaw P X)) (N : ℕ) :
    limsup (fun n ↦ ∫ ω, (count N (polygonal n (X ω)):ℝ)^2 ∂(P : Measure Ω))
      atTop ≤ cellSecond N μ :=
  polygonal_second_upper P hX (weak_of_mesh hc ht) N

#print axioms weak_of_mesh
#print axioms polygonal_second_of_mesh
end
end KiwiLean.P5d
