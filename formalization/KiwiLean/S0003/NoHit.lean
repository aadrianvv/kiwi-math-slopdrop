import KiwiLean.S0003.PatternLaw

/-! No-hit probability against any set of competitors. This is a
decreasing limit of finite no-hit tests, defined without choosing
a measurable realization of an infinite mosaic. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def finiteTests (β : ℝ) (P : Set (Coord d)) :=
  {v | ∃ Z : Finset (Coord d), (↑Z : Set (Coord d)) ⊆ P ∧ v = pattern ν F β ∅ Z}

def noHit (β : ℝ) (P : Set (Coord d)) := sInf (finiteTests ν F β P)

variable (c : ∀ x, Continuous (fun t => F t x))

include c in
omit [SecondCountableTopology Θ] [BorelSpace Θ] [MeasurableSpace Θ] in
lemma finite_bound (Z : Finset (Coord d)) :
    ∃ T : ℝ, 0 < T ∧ ∀ θ, ∀ y ∈ Z, |F θ y| ≤ T := by
  induction Z using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert x Z _ ih =>
    obtain ⟨T,p,b⟩ := ih
    obtain ⟨K,h⟩ := isCompact_univ.bddAbove_image (c x).abs.continuousOn
    refine ⟨max T K,p.trans_le (le_max_left _ _),fun θ y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|e
    · exact (h (mem_image_of_mem _ (mem_univ θ))).trans (le_max_right _ _)
    exact (b θ y e).trans (le_max_left _ _)

variable {β : ℝ} (bp : 0 ≤ β) {P : Set (Coord d)}

include c bp

lemma pattern_nonneg (Z : Finset (Coord d)) : 0 ≤ pattern ν F β ∅ Z := by
  obtain ⟨T,p,b⟩ := finite_bound F c (cluster (∅ ∪ Z))
  have J := pattern_law ν F c β p (x := 0) (Y := ∅) (Z := Z)
    (fun θ y hy => by simpa using b θ y hy)
  rw [←J.tsum_eq]
  exact tsum_nonneg fun n => mul_nonneg (poisson_nn (by positivity) n) measureReal_nonneg

lemma noHit_le {Z : Finset (Coord d)} (h : (↑Z : Set (Coord d)) ⊆ P) :
    noHit ν F β P ≤ pattern ν F β ∅ Z := by
  refine csInf_le ⟨0,?_⟩ ⟨Z,h,rfl⟩
  rintro _ ⟨Y,_,rfl⟩
  exact pattern_nonneg ν F c bp Y

omit c bp [IsProbabilityMeasure ν] [TopologicalSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] in
lemma le_noHit {a : ℝ} (k : ∀ Z : Finset (Coord d), (↑Z : Set (Coord d)) ⊆ P →
    a ≤ pattern ν F β ∅ Z) : a ≤ noHit ν F β P := by
  refine le_csInf ⟨_,∅,by simp,rfl⟩ ?_
  rintro _ ⟨Y,h,rfl⟩
  exact k Y h

theorem noHit_nonneg (P : Set (Coord d)) : 0 ≤ noHit ν F β P :=
  le_noHit ν F fun Z _ => pattern_nonneg ν F c bp Z

end Arrangement
end KiwiLean.S0003
