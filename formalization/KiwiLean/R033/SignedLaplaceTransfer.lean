import KiwiLean.R033.SignedLaplaceDecoder
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! A weak mapping principle for the measurable continuation. All
continuity assertions are relative to closed sets of large probability,
so arbitrary jumps outside those sets are harmless. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def laplaceObserved (D : ℝ) := laplaceObserve '' laplaceCompact D

theorem laplaceObserved_closed (D : ℝ) : IsClosed (laplaceObserved D) :=
  ((laplace_compact D).image laplaceObserve_cont).isClosed

theorem laplaceDecode_cont (D : ℝ) : ContinuousOn laplaceDecode (laplaceObserved D) := by
  apply continuousOn_iff_isClosed.mpr
  intro t ht
  refine ⟨laplaceObserve '' (laplaceCompact D ∩ t),
    (((laplace_compact D).inter_right ht).image laplaceObserve_cont).isClosed,?_⟩
  ext y
  constructor
  · rintro ⟨hy,h⟩
    refine ⟨?_,h⟩
    obtain ⟨z,hz,rfl⟩ := h
    change laplaceDecode (laplaceObserve z) ∈ t at hy
    rw [laplaceDecode_observe (laplaceCompact_sub D hz)] at hy
    exact ⟨z,⟨hz,hy⟩,rfl⟩
  · rintro ⟨⟨z,⟨hz,ht⟩,rfl⟩,h⟩
    refine ⟨?_,h⟩
    rw [Set.mem_preimage,laplaceDecode_observe (laplaceCompact_sub D hz)]
    exact ht

theorem weak_map_closed_control {X Y : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {P : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (weak : Tendsto P atTop (𝓝 μ))
    {g : X → Y} (mg : Measurable g)
    (control : ∀ ε : ℝ≥0, 0 < ε → ∃ A : Set X, IsClosed A ∧ ContinuousOn g A ∧
      ∀ᶠ n in atTop, (P n : Measure X) Aᶜ ≤ ε) :
    Tendsto (fun n => (P n).map g) atTop (𝓝 (μ.map g)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro B hb
  apply ENNReal.le_of_forall_pos_le_add
  intro ε ep _
  obtain ⟨A,ha,cg,cost⟩ := control ε ep
  let D := A ∩ g ⁻¹' B
  have hd : IsClosed D := cg.preimage_isClosed_of_isClosed ha hb
  let b := fun n => (P n : Measure X) D
  have comp : ∀ᶠ n in atTop, ((P n).map g : Measure Y) B ≤ b n + ε := by
    filter_upwards [cost] with n hn
    rw [ProbabilityMeasure.map_apply' _ mg.aemeasurable hb.measurableSet]
    have sub : g ⁻¹' B ⊆ D ∪ Aᶜ := by
      intro x hx
      by_cases h : x ∈ A
      · exact Or.inl ⟨h,hx⟩
      exact Or.inr h
    exact (measure_mono sub).trans ((measure_union_le ..).trans (add_le_add le_rfl hn))
  calc
    _ ≤ atTop.limsup (fun n => b n + ε) := limsup_le_limsup comp
    _ = atTop.limsup b + ε := limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ (μ : Measure X) D + ε :=
      add_le_add (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak hd) le_rfl
    _ ≤ _ := by
      rw [ProbabilityMeasure.map_apply' _ mg.aemeasurable hb.measurableSet]
      exact add_le_add (measure_mono inter_subset_right) le_rfl

theorem weak_laplace_decode {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {P : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} (weak : Tendsto P atTop (𝓝 μ))
    {p : X → C(ℝ,ℝ)} (cp : Continuous p) {C : ℝ} (cn : 0 ≤ C)
    (price : ∀ D : ℝ, 0 < D → ∀ᶠ n in atTop, (P n : Measure X).real
      (p ⁻¹' (laplaceObserved D)ᶜ) ≤ C/D) :
    Tendsto (fun n => (P n).map (laplaceDecode ∘ p)) atTop (𝓝 (μ.map (laplaceDecode ∘ p))) := by
  apply weak_map_closed_control weak (laplaceDecode_meas.comp cp.measurable)
  intro ε ep
  have e : 0 < (ε:ℝ) := by exact_mod_cast ep
  let D := 1 + C/ε
  have dp : 0 < D := by unfold D; positivity
  have de : C/D ≤ ε := by
    apply (div_le_iff₀ dp).mpr
    unfold D
    field_simp
    linarith
  refine ⟨p ⁻¹' laplaceObserved D,(laplaceObserved_closed D).preimage cp,
    (laplaceDecode_cont D).comp cp.continuousOn (fun _ h => h),?_⟩
  filter_upwards [price D dp] with n hn
  exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top).mp (hn.trans de)

#print axioms weak_laplace_decode
end KiwiLean.R033
