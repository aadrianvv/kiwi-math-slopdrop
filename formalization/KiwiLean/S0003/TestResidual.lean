import KiwiLean.S0003.NoHit
import KiwiLean.S0003.LexLattice

/-! A union bound for finite no-hit tests and their limits. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

variable (C : Continuous F) {β : ℝ} (bp : 0 ≤ β)
include C bp

lemma test_mono (Y : Finset (Coord d)) {Z W : Finset (Coord d)} (h : Z ⊆ W) :
    pattern ν F β Y W ≤ pattern ν F β Y Z := by
  have K : ∀ x, Continuous (fun t => F t x) := fun x => C.clm_apply continuous_const
  obtain ⟨T,p,b⟩ := finite_bound F K (cluster (Y ∪ W))
  have J (X : Finset (Coord d)) (e : X ⊆ W) :=
    pattern_law ν F K β p (x := 0) (Y := Y) (Z := X) (fun θ y hy => by
      simpa using b θ y (Finset.insert_subset_insert 0
        (Finset.union_subset_union (Finset.Subset.refl Y) e) hy))
  apply hasSum_le _ (J W (Finset.Subset.refl _)) (J Z h)
  intro n
  let inst := offset_prob p
  let L : IsProbabilityMeasure (sampleLaw ν n T) := by unfold sampleLaw;infer_instance
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (fun _ k => guard_mono _ _ _ _ (Finset.Subset.refl _) h k)) (poisson_nn (by positivity) n)

lemma test_le_same (Y Z : Finset (Coord d)) :
    pattern ν F β Y Z ≤ sameProbability ν F β Y := by
  simpa [pattern] using test_mono ν F C bp Y (Finset.empty_subset Z)

lemma test_residual {ι : Type*} (z : ι → Coord d) (W : Finset ι)
    (Z : Finset (Coord d)) :
    pattern ν F β ∅ Z ≤ pattern ν F β ∅ (W.image z ∪ Z) +
      ∑ i ∈ W, sameProbability ν F β {z i} := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | @insert i W e ih =>
    rw [Finset.image_insert,Finset.insert_union,Finset.sum_insert e]
    by_cases h : z i ∈ W.image z ∪ Z
    · rw [Finset.insert_eq_of_mem h]
      have K : 0 < sameProbability ν F β {z i} := exp_pos _
      linarith
    rw [pattern_insert ν F β ∅ _ h]
    have K := test_le_same ν F C bp {z i} (W.image z ∪ Z)
    change pattern ν F β ∅ Z ≤
      pattern ν F β ∅ (W.image z ∪ Z) - pattern ν F β {z i} (W.image z ∪ Z) + _
    linarith

omit C bp in
lemma finite_earlier {c : ℝ} {Y : Finset (Coord d)}
    (h : (↑Y : Set (Coord d)) ⊆ earlier d c) :
    ∃ t : Finset (Label d), t.image (site c) = Y ∧ ∀ i ∈ t, i < 0 := by
  classical
  have K : ∀ i : Y, ∃ j : Label d, j < 0 ∧ site c j = i.val := fun i => h i.property
  choose z hz using K
  refine ⟨Finset.univ.image z,?_,?_⟩
  · rw [Finset.image_image]
    ext x
    simp [Function.comp_def,fun i => (hz i).2]
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
  exact (hz j).1

lemma test_error {c ε : ℝ} (t : Finset (Label d))
    (k : ∀ u : Finset (Label d), Disjoint u t →
      (∀ i ∈ u, i < 0) → (∑ i ∈ u, sameProbability ν F β {site c i}) ≤ ε) :
    pattern ν F β ∅ (t.image (site c)) - ε ≤ noHit ν F β (earlier d c) := by
  apply le_noHit
  intro Y hy
  obtain ⟨u,rfl,g⟩ := finite_earlier hy
  have G := test_residual ν F C bp (site c) (u \ t) (t.image (site c))
  have L := k (u \ t) Finset.sdiff_disjoint
    (fun i hi => g i (Finset.mem_sdiff.mp hi).1)
  have J : u.image (site c) ⊆ (u \ t).image (site c) ∪ t.image (site c) := by
    rw [←Finset.image_union]
    apply Finset.image_mono
    intro i hi
    by_cases b : i ∈ t
    · exact Finset.mem_union.mpr (Or.inr b)
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hi,b⟩))
  have H := test_mono ν F C bp ∅ J
  linarith

end Arrangement
end KiwiLean.S0003
