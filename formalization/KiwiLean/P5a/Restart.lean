import KiwiLean.P5a.Renewal
import KiwiLean.P5a.StackLawBasic

/-! Freshness after a finite stopping block on iid paths, including marked
paths. On the null event of no finite stop the clock may equal zero. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {A : Type*} [MeasurableSpace A] [Nonempty A]
  {μ : Measure (ℕ → A)} [IsProbabilityMeasure μ]
  {τ : (ℕ → A) → ℕ} {Y : (ℕ → A) → ℝ}

def suffix (k : ℕ) (ω : ℕ → A) (i : ℕ) := ω (k+i)

def restart (τ : (ℕ → A) → ℕ) (ω : ℕ → A) := suffix (τ ω) ω

omit [Nonempty A] in
theorem measurable_suffix (k : ℕ) : Measurable (suffix (A := A) k) :=
  Measurable.of_eval (fun _ ↦ measurable_pi_apply _)

omit [Nonempty A] in
theorem measurable_restart (ht : Measurable τ) : Measurable (restart τ) := by
  have H : Measurable (fun z : (ℕ → A) × ℕ ↦ suffix z.2 z.1) :=
    measurable_from_prod_countable_left (fun k ↦ measurable_suffix k)
  exact H.comp (measurable_id.prodMk ht)

structure PathLaw (μ : Measure (ℕ → A)) : Prop where
  indep : iIndepFun (fun i (ω : ℕ → A) ↦ ω i) μ
  law : ∀ i j, IdentDistrib (fun ω : ℕ → A ↦ ω i) (fun ω ↦ ω j) μ μ

omit [Nonempty A] [IsProbabilityMeasure μ] in
theorem PathLaw.stationary (h : PathLaw μ) (k : ℕ) :
    MeasurePreserving (suffix k) μ μ := by
  have hd : IdentDistrib (suffix k) id μ μ :=
    IdentDistrib.pi (X := fun i (ω : ℕ → A) ↦ ω (k+i))
      (Y := fun i (ω : ℕ → A) ↦ ω i) (fun i ↦ h.law _ i)
      (h.indep.precomp (g := (k+·)) (fun _ _ he ↦ Nat.add_left_cancel he)) h.indep
  exact ⟨measurable_suffix k,hd.map_eq.trans Measure.map_id⟩

omit [IsProbabilityMeasure μ] in
theorem PathLaw.prefix_factor (h : PathLaw μ) {k : ℕ} {E B : Set (ℕ → A)}
    (he : MeasurableSet E) (hb : MeasurableSet B)
    (hp : ∀ x y : ℕ → A, (∀ i < k, x i = y i) → (x ∈ E ↔ y ∈ E)) :
    μ (E ∩ suffix k ⁻¹' B) = μ E * μ B := by
  classical
  let f := E.indicator (fun _ ↦ (1:ℝ))
  have hf : Measurable f := measurable_const.indicator he
  have h₁ : ∀ x y, Set.EqOn x y (Set.Iio k) → f x = f y := by
    intro x y heq
    have H := hp x y (fun i hi ↦ heq hi)
    by_cases hx : x ∈ E
    · simp [f,hx,H.mp hx]
    · simp [f,hx,mt H.mpr hx]
  have h₂ : ∀ x y : ℕ → A, Set.EqOn x y (Set.Ici k) → suffix k x = suffix k y := by
    intro x y heq
    funext j
    exact heq (Set.mem_Ici.mpr (Nat.le_add_right k j))
  have hi : IndepFun f (suffix k) μ :=
    Forest.indep_of_disjoint (Classical.arbitrary A) h.indep (fun i ↦ measurable_pi_apply i)
      (Set.Iio_disjoint_Ici le_rfl) hf (measurable_suffix k) h₁ h₂
  have H := hi.measure_inter_preimage_eq_mul {1} B (measurableSet_singleton _) hb
  have hx : f ⁻¹' {1} = E := by
    ext x
    by_cases hxe : x ∈ E <;> simp [f,hxe]
  rwa [hx,(h.stationary k).measure_preimage hb.nullMeasurableSet] at H

omit [IsProbabilityMeasure μ] in
/-- Only joint level sets at positive stopping times need be determined by
the prefix. This formulation permits an arbitrary null-event fallback. -/
theorem PathLaw.stop_factor (h : PathLaw μ) (ht : Measurable τ)
    (hpos : ∀ᵐ ω ∂μ, 0 < τ ω) (hy : Measurable Y)
    (hp : ∀ (k : ℕ) (x y : ℕ → A), τ x = k+1 → (∀ i < k+1, x i = y i) →
      τ y = k+1 ∧ Y x = Y y)
    {U : Set ℝ} {B : Set (ℕ → A)} (hu : MeasurableSet U) (hb : MeasurableSet B) :
    μ (Y ⁻¹' U ∩ restart τ ⁻¹' B) = μ (Y ⁻¹' U) * μ B := by
  let E (k : ℕ) := τ ⁻¹' {k+1} ∩ Y ⁻¹' U
  have hm (k) : MeasurableSet (E k) :=
    ((measurableSet_singleton _).preimage ht).inter (hu.preimage hy)
  have hd : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij (Nat.add_right_cancel ((show τ x = i+1 from hi.1).symm.trans hj.1))
  have he (k) : μ (E k ∩ restart τ ⁻¹' B) = μ (E k) * μ B := by
    have eq : E k ∩ restart τ ⁻¹' B = E k ∩ suffix (k+1) ⁻¹' B := by
      ext x
      by_cases hx : x ∈ E k
      · simp only [Set.mem_inter_iff,Set.mem_preimage,restart,show τ x = k+1 from hx.1]
      · simp [hx]
    rw [eq]
    apply h.prefix_factor (hm k) hb
    intro x y hxy
    constructor
    · intro hx
      obtain ⟨hy',e⟩ := hp k x y hx.1 hxy
      exact ⟨hy',show Y y ∈ U from e ▸ (show Y x ∈ U from hx.2)⟩
    · intro hy'
      obtain ⟨hx,e⟩ := hp k y x hy'.1 (fun i hi ↦ (hxy i hi).symm)
      exact ⟨hx,show Y x ∈ U from e ▸ (show Y y ∈ U from hy'.2)⟩
  have ha : Y ⁻¹' U =ᵐ[μ] ⋃ k, E k := by
    filter_upwards [hpos] with x hx
    apply propext
    exact ⟨fun h₀ ↦ Set.mem_iUnion.mpr ⟨τ x - 1,show τ x = τ x - 1 + 1 by omega,h₀⟩,
      fun h₀ ↦ (Set.mem_iUnion.mp h₀).choose_spec.2⟩
  have ha' : Y ⁻¹' U ∩ restart τ ⁻¹' B =ᵐ[μ] ⋃ k, E k ∩ restart τ ⁻¹' B := by
    rw [← Set.iUnion_inter]
    filter_upwards [ha] with x hx
    exact congrArg (fun z : Prop ↦ z ∧ restart τ x ∈ B) hx
  rw [measure_congr ha',measure_congr ha,measure_iUnion
    (fun _ _ hij ↦ (hd hij).mono Set.inter_subset_left Set.inter_subset_left)
    (fun k ↦ (hm k).inter (hb.preimage (measurable_restart ht))),
    measure_iUnion hd hm,← ENNReal.tsum_mul_right]
  exact tsum_congr he

theorem PathLaw.restart_fresh (h : PathLaw μ) (ht : Measurable τ)
    (hpos : ∀ᵐ ω ∂μ, 0 < τ ω) (hy : Measurable Y)
    (hp : ∀ (k : ℕ) (x y : ℕ → A), τ x = k+1 → (∀ i < k+1, x i = y i) →
      τ y = k+1 ∧ Y x = Y y) :
    MeasurePreserving (restart τ) μ μ ∧ IndepFun Y (restart τ) μ := by
  have hs : MeasurePreserving (restart τ) μ μ := by
    refine ⟨measurable_restart ht,?_⟩
    ext B hb
    rw [Measure.map_apply (measurable_restart ht) hb]
    simpa using h.stop_factor ht hpos hy hp MeasurableSet.univ hb
  refine ⟨hs,indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_⟩
  intro U B hu hb
  rw [hs.measure_preimage hb.nullMeasurableSet]
  exact h.stop_factor ht hpos hy hp hu hb

#print axioms PathLaw.restart_fresh
end
end KiwiLean.P5a.Renewal
