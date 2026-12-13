module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistribIndep

/-! Discrete conditional sampling from disjoint parts of an independent array. -/
@[expose] public section
namespace KiwiLean.P5a.Forest

open ProbabilityTheory MeasureTheory

variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ] {μ : Measure Ω}

section Mixture

variable [Countable α] [MeasurableSingletonClass α]
  {T : Ω → α} {Y : α → Ω → β} {F : α → β → γ}

omit [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [Countable α] [MeasurableSingletonClass α] in
private theorem fiber_union (T : Ω → α) (Y : α → Ω → β) (F : α → β → γ) (s : Set γ) :
    (fun ω => F (T ω) (Y (T ω) ω)) ⁻¹' s =
      ⋃ t : α, T ⁻¹' {t} ∩ Y t ⁻¹' (F t ⁻¹' s) := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
  exact ⟨fun hw => ⟨_, rfl, hw⟩, fun ⟨_, ht, hw⟩ => by rw [ht]; exact hw⟩

theorem measurable_choice (hT : Measurable T) (hY : ∀ t, Measurable (Y t))
    (hF : ∀ t, Measurable (F t)) :
    Measurable (fun ω => F (T ω) (Y (T ω) ω)) := by
  intro s hs
  rw [fiber_union]
  exact MeasurableSet.iUnion fun t => ((measurableSet_singleton _).preimage hT).inter
    ((hs.preimage (hF t)).preimage (hY t))

/-- The continuation may depend on the first value. For each fixed
value it must be independent of the first draw. -/
theorem hasLaw_choice {p : PMF α} {q : α → PMF β} (F : α → β → γ)
    (hT : Measurable T) (hY : ∀ t, Measurable (Y t)) (hF : ∀ t, Measurable (F t))
    (ht : HasLaw T p.toMeasure μ) (hy : ∀ t, HasLaw (Y t) (q t).toMeasure μ)
    (hind : ∀ t, IndepFun T (Y t) μ) :
    HasLaw (fun ω => F (T ω) (Y (T ω) ω))
      (p.bind fun t => (q t).map (F t)).toMeasure μ := by
  have hm := measurable_choice hT hY hF
  refine ⟨hm.aemeasurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, fiber_union, PMF.toMeasure_bind_apply _ _ _ hs, measure_iUnion]
  · refine tsum_congr fun t => ?_
    rw [(hind t).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton _)
      (hs.preimage (hF t)), ← Measure.map_apply hT (measurableSet_singleton _), ht.map_eq,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← Measure.map_apply (hY t) (hs.preimage (hF t)), (hy t).map_eq,
      PMF.toMeasure_map_apply _ _ _ (hF t) hs]
  · intro a b hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab
      ((show T ω = a from ha.1).symm.trans hb.1)
  · exact fun t => ((measurableSet_singleton _).preimage hT).inter
      ((hs.preimage (hF t)).preimage (hY t))

end Mixture

section Independent

variable {ι : Type*} {X : ι → Ω → α}

open Classical in
private noncomputable def fill (a : α) (S : Set ι) (x : S → α) (i : ι) : α :=
  if h : i ∈ S then x ⟨i,h⟩ else a

private theorem measurable_fill (a : α) (S : Set ι) : Measurable (fill a S) := by
  classical
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ S
  · simpa [fill, h] using (measurable_pi_apply (X := fun _ : S => α) (⟨i,h⟩ : S))
  · simp [fill, h]

/-- Measurable functions of disjoint sets of coordinates are independent.
The sets need not be finite. -/
theorem indep_of_disjoint (a : α) (hi : iIndepFun X μ) (hm : ∀ i, Measurable (X i))
    {S T : Set ι} (hd : Disjoint S T)
    {f : (ι → α) → β} {g : (ι → α) → γ} (hf : Measurable f) (hg : Measurable g)
    (hs : ∀ x y, Set.EqOn x y S → f x = f y) (ht : ∀ x y, Set.EqOn x y T → g x = g y) :
    IndepFun (fun ω => f (fun i => X i ω)) (fun ω => g (fun i => X i ω)) μ := by
  have h := (hi.indepFun_set S T hd hm).comp (hf.comp (measurable_fill a S))
    (hg.comp (measurable_fill a T))
  have he : (f ∘ fill a S) ∘ (fun ω (i : S) => X i ω) = fun ω => f (fun i => X i ω) := by
    ext1 ω
    apply hs
    intro i h
    simp [fill, h]
  have he' : (g ∘ fill a T) ∘ (fun ω (i : T) => X i ω) = fun ω => g (fun i => X i ω) := by
    ext1 ω
    apply ht
    intro i h
    simp [fill, h]
  rw [he, he'] at h
  exact h

end Independent

end KiwiLean.P5a.Forest
