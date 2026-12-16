import KiwiLean.R398.RecordSearch
import KiwiLean.R398.OuterSearchMixture

/-! The admissible detection states are the actual wired-to-target
law with certain exterior bits fixed. A failed trial produces a
mixture of exactly these states at the next, smaller box. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def exteriorCoordinates (U : Set Site) (r : ℕ) : Set Site :=
  U \ boxAround 0 r

theorem finite_exteriorCoordinates {U : Set Site} (fU : U.Finite) (r : ℕ) :
    (exteriorCoordinates U r).Finite := fU.subset sdiff_subset

theorem exteriorCoordinates_anti (U : Set Site) {r s : ℕ} (hrs : r ≤ s) :
    exteriorCoordinates U s ⊆ exteriorCoordinates U r := by
  intro x hx
  exact ⟨hx.1,fun hy => hx.2 (mem_boxAround_zero.mpr ((mem_boxAround_zero.mp hy).trans hrs))⟩

def ExteriorLaw (U : Set Site) (L : ℝ) (r : ℕ) (μ : Measure Config) : Prop :=
  ∃ g : exteriorCoordinates U r → Bool,
    siteLaw critical (reach U L ∩ recordAtom (exteriorCoordinates U r) g) ≠ 0 ∧
    μ = (reachLaw U L)[|recordAtom (exteriorCoordinates U r) g]

theorem recordAtom_constant {A S : Set Site} {E : Set Config} (loc : SiteLocal S E) (sub : S ⊆ A) :
    AtomConstant (recordAtom A) E := by
  intro g
  by_cases h : ∃ ξ ∈ recordAtom A g, ξ ∈ E
  · obtain ⟨ξ,ha,he⟩ := h
    refine Or.inl (fun ω hω => (loc (ω := ξ) (ν := ω) ?_).mp he)
    intro x hx
    exact ((mem_recordAtom.mp ha) ⟨x,sub hx⟩).trans (((mem_recordAtom.mp hω) ⟨x,sub hx⟩).symm)
  · exact Or.inr (Set.disjoint_left.mpr (fun ω hx hy => h ⟨ω,hx,hy⟩))

private theorem cond_reach_record_probability {U : Set Site} (fU : U.Finite)
    {L : ℝ} {μ : Measure Config} {r : ℕ} (h : ExteriorLaw U L r μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨g,hg,rfl⟩ := h
  have m := (recordAtom_local _ g).measurableSet (finite_exteriorCoordinates fU r)
  rw [reachLaw,cond_cond_eq_cond_inter (reach_measurable fU L) m]
  exact cond_isProbabilityMeasure hg

private theorem fine_cond_exterior {U : Set Site} (fU : U.Finite) {L : ℝ}
    {r r' : ℕ} (hr : r' ≤ r) {μ : Measure Config} (hμ : ExteriorLaw U L r μ)
    (g : exteriorCoordinates U r' → Bool) (hp : μ (recordAtom (exteriorCoordinates U r') g) ≠ 0) :
    ExteriorLaw U L r' (μ[|recordAtom (exteriorCoordinates U r') g]) := by
  obtain ⟨a,_,rfl⟩ := hμ
  let E := recordAtom (exteriorCoordinates U r) a
  let F := recordAtom (exteriorCoordinates U r') g
  have mE := (recordAtom_local _ a).measurableSet (finite_exteriorCoordinates fU r)
  have mF := (recordAtom_local _ g).measurableSet (finite_exteriorCoordinates fU r')
  have mT := reach_measurable fU L
  let : IsFiniteMeasure (reachLaw U L) := by unfold reachLaw; infer_instance
  change ((reachLaw U L)[|E]) F ≠ 0 at hp
  have hp' : siteLaw critical ((reach U L ∩ E) ∩ F) ≠ 0 := by
    rw [reachLaw,cond_cond_eq_cond_inter mT mE,cond_apply (mT.inter mE)] at hp
    exact (mul_ne_zero_iff.mp hp).2
  have hs : F ⊆ E := by
    rcases recordAtom_constant (recordAtom_local _ a) (exteriorCoordinates_anti U hr) g with h|h
    · exact h
    · exact (hp' (by rw [inter_assoc,inter_comm E F,disjoint_iff_inter_eq_empty.mp h,
        inter_empty,measure_empty])).elim
  have hEF : E∩F = F := inter_eq_right.mpr hs
  refine ⟨g,by simpa only [inter_assoc,hEF] using hp',?_⟩
  change ((reachLaw U L)[|E][|F]) = (reachLaw U L)[|F]
  rw [cond_cond_eq_cond_inter mE mF,hEF]

private theorem initial_cond_exterior {U : Set Site} (fU : U.Finite) {L : ℝ} {r : ℕ}
    (g : exteriorCoordinates U r → Bool) (hp : reachLaw U L (recordAtom (exteriorCoordinates U r) g) ≠ 0) :
    ExteriorLaw U L r ((reachLaw U L)[|recordAtom (exteriorCoordinates U r) g]) := by
  obtain h := (recordAtom_local _ g).measurableSet (finite_exteriorCoordinates fU r)
  rw [reachLaw,cond_apply (reach_measurable fU L)] at hp
  exact ⟨g,(mul_ne_zero_iff.mp hp).2,rfl⟩

theorem exterior_residual_mixture {U : Set Site} (fU : U.Finite) {L : ℝ} {r : ℕ}
    (μ D : Measure Config) [IsFiniteMeasure μ]
    (hd : D ≤ μ) (ha : Atomwise μ (recordAtom (exteriorCoordinates U r)) D)
    (next : ∀ g : exteriorCoordinates U r → Bool,
      μ (recordAtom (exteriorCoordinates U r) g) ≠ 0 →
      ExteriorLaw U L r (μ[|recordAtom (exteriorCoordinates U r) g])) :
    ∃ B : RecordMixture (ExteriorLaw U L r), D + B.combine = μ := by
  let I := exteriorCoordinates U r
  let fI := finite_exteriorCoordinates fU r
  let _ : Finite I := fI.to_subtype
  let _ : Fintype (I → Bool) := Fintype.ofFinite _
  let A := recordAtom I
  let w : (I → Bool) → ℝ≥0∞ := fun i => μ (A i) - D (A i)
  have positive (i : I → Bool) (hi : w i ≠ 0) : μ (A i) ≠ 0 := by
    intro hz
    exact hi (by simp [w,hz])
  let B : RecordMixture (ExteriorLaw U L r) :=
    ⟨I → Bool,inferInstance,w,fun i => μ[|A i],
      fun i hi => cond_isProbabilityMeasure (positive i hi),
      fun i hi => next i (positive i hi)⟩
  exact ⟨B,atomwise_residual (fun i => (recordAtom_local I i).measurableSet fI)
    disjoint_recordAtom (iUnion_recordAtom I) ha hd⟩

theorem exterior_next_mixture {U : Set Site} (fU : U.Finite) {L : ℝ}
    {r r' : ℕ} (hr : r' ≤ r) {μ D : Measure Config}
    (hμ : ExteriorLaw U L r μ) (hd : D ≤ μ)
    (ha : Atomwise μ (recordAtom (exteriorCoordinates U r')) D) :
    ∃ B : RecordMixture (ExteriorLaw U L r'), D + B.combine = μ := by
  let : IsProbabilityMeasure μ := cond_reach_record_probability fU hμ
  exact exterior_residual_mixture fU μ D hd ha (fine_cond_exterior fU hr hμ)

theorem exterior_initial_mixture {U : Set Site} (fU : U.Finite) (L : ℝ) (r : ℕ) :
    ∃ M : RecordMixture (ExteriorLaw U L r), M.combine = reachLaw U L := by
  let μ := reachLaw U L
  let : IsFiniteMeasure μ := by unfold μ reachLaw; infer_instance
  obtain ⟨M,hM⟩ := exterior_residual_mixture (r := r) fU μ 0 bot_le
    (Atomwise.zero μ _) (initial_cond_exterior fU)
  exact ⟨M,by simpa only [zero_add] using hM⟩

end
end KiwiLean.R398.Arm
