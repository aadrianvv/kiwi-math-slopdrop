import KiwiLean.P4a.MovingDecay

/-! No regularity of the tested boundary is needed for countable
reduction: use a dense subset of its graph, not just of the time set. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory Filter
noncomputable section

theorem countable_tests (S : Set ℝ) (b : ℝ → ℝ) :
    ∃ U : Set ℝ, U ⊆ S ∧ U.Countable ∧ ∀ f : ℝ → ℝ, Continuous f →
      ((∀ t ∈ S, f t ≤ b t) ↔ ∀ t ∈ U, f t ≤ b t) := by
  let G := {z : ℝ × ℝ | z.1 ∈ S ∧ z.2 = b z.1}
  obtain ⟨A,hc,hA,hd⟩ := TopologicalSpace.exists_countable_dense_subset G
  refine ⟨Prod.fst '' A,image_subset_iff.mpr (fun z hz ↦ (hA hz).1),hc.image _,
    fun f hf ↦ ⟨fun h t ht ↦ ?_,fun h t ht ↦ ?_⟩⟩
  · obtain ⟨z,hz,rfl⟩ := ht
    exact h _ (hA hz).1
  have ha : A ⊆ {z : ℝ × ℝ | f z.1 ≤ z.2} := by
    intro z hz
    exact (h z.1 (mem_image_of_mem _ hz)).trans_eq (hA hz).2.symm
  exact closure_minimal ha (isClosed_le (hf.comp continuous_fst) continuous_snd)
    (hd (show (t,b t) ∈ G from ⟨ht,rfl⟩))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ → Ω → ℝ}

theorem actual_countable (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (he : ∀ t, X t =ᵐ[P] Y t) (S : Set ℝ) (b : ℝ → ℝ) :
    ∃ U : Set ℝ, U ⊆ S ∧ U.Countable ∧ actual X S b =ᵐ[P] actual Y U b := by
  obtain ⟨U,hu,hc',h⟩ := countable_tests S b
  let _ := hc'.to_subtype
  refine ⟨U,hu,hc',?_⟩
  filter_upwards [hc,ae_all_iff.mpr (fun i : U ↦ he i)] with ω hω h'
  apply propext
  refine (h _ hω).trans ⟨fun hx t ht ↦ ?_,fun hy t ht ↦ ?_⟩
  · rw [← h' ⟨t,ht⟩]
    exact hx _ ht
  rw [h' ⟨t,ht⟩]
  exact hy _ ht

theorem actual_measurable (hc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hm : ∀ t, Measurable (X t)) (S : Set ℝ) (b : ℝ → ℝ) :
    MeasurableSet (actual X S b) := by
  obtain ⟨U,_,hu,h⟩ := countable_tests S b
  let _ := hu.to_subtype
  have he : actual X S b = {ω | ∀ i : U, X i ω ≤ b i} := by
    ext ω
    exact (h _ (hc ω)).trans (by simp)
  rw [he]
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le (hm i) measurable_const

#print axioms countable_tests
#print axioms actual_countable
#print axioms actual_measurable
end
end KiwiLean.P4a.Moving
