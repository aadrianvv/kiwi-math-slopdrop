import KiwiLean.S0012.TreeBoundary
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Actual finite generation sizes: measurable in the whole child-count
table and satisfying the exact subtree branching recursion. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def generation (T : Tree) (n : ℕ) : ℕ := (level T n).card

@[simp] theorem generation_zero (T : Tree) : generation T 0=1 := by simp [generation,level]

theorem level_succ_root (T : Tree) (n : ℕ) : level T (n+1)=
    (Finset.range (T [])).biUnion fun i => (level (below T [i]) n).image (List.cons i) := by
  ext v
  simp only [mem_level,Finset.mem_biUnion,Finset.mem_range,Finset.mem_image]
  constructor
  · intro h
    cases v with
    | nil => simp at h
    | cons i u =>
      have hn : u.length=n := by simpa using h.1
      obtain ⟨hi,hu⟩:=h.2
      exact ⟨i,hi,u,⟨hn,hu⟩,rfl⟩
  · rintro ⟨i,hi,u,hu,rfl⟩
    obtain ⟨hn,hu'⟩ := hu
    exact ⟨by simp [hn],⟨hi,hu'⟩⟩

theorem generation_succ (T : Tree) (n : ℕ) : generation T (n+1)=
    ∑ i ∈ Finset.range (T []), generation (below T [i]) n := by
  unfold generation
  rw [level_succ_root,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2)
  · intro i _ j _ hne
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
    obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
    exact hne (List.cons.inj (ha.trans hb.symm)).1

/-- Exact finite-level membership is measurable, with no uniform bound on
vertex degree required. -/
theorem measurableSet_level_mem (n : ℕ) (v : Address) : MeasurableSet {T : Tree | v∈level T n} := by
  by_cases h : v.length=n
  · convert measurableSet_legal v using 1
    ext T; simp [mem_level,h]
  · convert (MeasurableSet.empty : MeasurableSet (∅ : Set Tree)) using 1
    ext T; simp [mem_level,h]

theorem measurableSet_level_eq (n : ℕ) (S : Finset Address) : MeasurableSet {T : Tree | level T n=S} := by
  have e : {T : Tree | level T n=S} = ⋂ v : Address, {T : Tree | (v∈level T n ↔ v∈S)} := by
    ext T; simp only [mem_ofPred_eq,mem_iInter]; exact ⟨fun h => h ▸ fun _ => Iff.rfl,fun h => Finset.ext h⟩
  rw [e]
  apply MeasurableSet.iInter
  intro v
  by_cases h : v∈S
  · simpa [h] using measurableSet_level_mem n v
  · convert (measurableSet_level_mem n v).compl using 1
    ext T; simp [h]

theorem measurable_generation (n : ℕ) : Measurable (fun T : Tree => generation T n) := by
  apply measurable_to_countable'
  intro k
  have e : (fun T : Tree => generation T n) ⁻¹' {k} =
      ⋃ S : Finset Address, {T : Tree | level T n=S ∧ S.card=k} := by
    ext T; simp only [mem_preimage,mem_singleton_iff,mem_iUnion,mem_ofPred_eq,generation]
    exact ⟨fun h => ⟨level T n,rfl,h⟩,fun ⟨S,h,hc⟩ => h.symm ▸ hc⟩
  rw [e]
  apply MeasurableSet.iUnion
  intro S
  by_cases h : S.card=k
  · simpa [h] using measurableSet_level_eq n S
  · simp [h]

#print axioms generation_succ
#print axioms measurable_generation
end
end KiwiLean.S0012
