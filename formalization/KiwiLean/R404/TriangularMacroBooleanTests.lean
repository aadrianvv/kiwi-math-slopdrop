import KiwiLean.R404.TriangularMacroCompactTests

/-! Finite Boolean combinations of the actual compact macro tests.
A coupling need only control each primitive disk-to-disk or
annulus decision, with no joint convergence claim supplied. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology symmDiff

namespace KiwiLean.R404.Triangular

def couplingMismatch {S T : Type*} (A : Set S) (B : Set T) : Set (S × T) :=
  (Prod.fst ⁻¹' A) ∆ (Prod.snd ⁻¹' B)

private theorem mem_iff_of_not_couplingMismatch {S T : Type*} {A : Set S} {B : Set T}
    {x : S × T} (h : x ∉ couplingMismatch A B) : x.1 ∈ A ↔ x.2 ∈ B := by
  constructor
  · intro hA
    by_contra hB
    exact h (Set.mem_symmDiff.mpr (Or.inl ⟨hA,hB⟩))
  · intro hB
    by_contra hA
    exact h (Set.mem_symmDiff.mpr (Or.inr ⟨hB,hA⟩))

private theorem not_mem_couplingMismatch_of_iff {S T : Type*} {A : Set S} {B : Set T}
    {x : S × T} (h : x.1 ∈ A ↔ x.2 ∈ B) : x ∉ couplingMismatch A B := by
  intro hn
  exact (Set.mem_symmDiff.mp hn).elim (fun ha => ha.2 (h.mp ha.1)) (fun hb => hb.2 (h.mpr hb.1))

theorem couplingMismatch_compl {S T : Type*} (A : Set S) (B : Set T) :
    couplingMismatch Aᶜ Bᶜ = couplingMismatch A B := by
  ext x
  constructor <;> intro hx <;> by_contra hn
  · have hh := mem_iff_of_not_couplingMismatch hn
    exact not_mem_couplingMismatch_of_iff (not_congr hh) hx
  · have hh := mem_iff_of_not_couplingMismatch hn
    change (¬ x.1 ∈ A) ↔ (¬ x.2 ∈ B) at hh
    exact not_mem_couplingMismatch_of_iff (A := A) (B := B) (by tauto) hx

theorem couplingMismatch_inter_subset {S T : Type*} (A A' : Set S) (B B' : Set T) :
    couplingMismatch (A ∩ A') (B ∩ B') ⊆ couplingMismatch A B ∪ couplingMismatch A' B' := by
  intro x hx
  by_contra hn
  have h₁ := mem_iff_of_not_couplingMismatch (A := A) (B := B) (fun h => hn (Or.inl h))
  have h₂ := mem_iff_of_not_couplingMismatch (A := A') (B := B') (fun h => hn (Or.inr h))
  exact not_mem_couplingMismatch_of_iff (A := A ∩ A') (B := B ∩ B') (h₁.and h₂) hx

theorem couplingMismatch_iInter_subset {S T ι : Type*} (A : ι → Set S) (B : ι → Set T) :
    couplingMismatch (⋂ i, A i) (⋂ i, B i) ⊆ ⋃ i, couplingMismatch (A i) (B i) := by
  intro x hx
  by_contra hn
  apply not_mem_couplingMismatch_of_iff _ hx
  simp only [mem_iInter]
  exact forall_congr' fun i => mem_iff_of_not_couplingMismatch (fun h => hn (mem_iUnion.mpr ⟨i,h⟩))

theorem tendsto_couplingMismatch_inter {X S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {l : Filter X} (κ : X → Measure (S × T)) [∀ x, IsFiniteMeasure (κ x)]
    {A A' : X → Set S} {B B' : Set T}
    (h : Tendsto (fun x => (κ x).real (couplingMismatch (A x) B)) l (𝓝 0))
    (h' : Tendsto (fun x => (κ x).real (couplingMismatch (A' x) B')) l (𝓝 0)) :
    Tendsto (fun x => (κ x).real (couplingMismatch (A x ∩ A' x) (B ∩ B'))) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) (Eventually.of_forall (fun x =>
    (measureReal_mono (couplingMismatch_inter_subset (A x) (A' x) B B')).trans (measureReal_union_le _ _)))
  simpa only [add_zero] using h.add h'

theorem tendsto_couplingMismatch_iInter {X S T ι : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Fintype ι] {l : Filter X} (κ : X → Measure (S × T)) [∀ x, IsFiniteMeasure (κ x)]
    {A : ι → X → Set S} {B : ι → Set T}
    (h : ∀ i, Tendsto (fun x => (κ x).real (couplingMismatch (A i x) (B i))) l (𝓝 0)) :
    Tendsto (fun x => (κ x).real (couplingMismatch (⋂ i, A i x) (⋂ i, B i))) l (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) (Eventually.of_forall (fun x =>
    (measureReal_mono (couplingMismatch_iInter_subset (fun i => A i x) B)).trans (measureReal_iUnion_fintype_le _)))
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => h i)

theorem tendsto_measureReal_of_couplingMismatch {X S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {l : Filter X} {μ : X → Measure S} {ρ : Measure T}
    (κ : X → Measure (S × T)) [∀ x, IsFiniteMeasure (κ x)]
    (hLeft : ∀ x, MeasurePreserving Prod.fst (κ x) (μ x))
    (hRight : ∀ x, MeasurePreserving Prod.snd (κ x) ρ)
    {A : X → Set S} {B : Set T} (hA : ∀ᶠ x in l, MeasurableSet (A x)) (hB : MeasurableSet B)
    (h : Tendsto (fun x => (κ x).real (couplingMismatch (A x) B)) l (𝓝 0)) :
    Tendsto (fun x => (μ x).real (A x)) l (𝓝 (ρ.real B)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ h
  filter_upwards [hA] with x hx
  rw [← (hLeft x).map_eq,← (hRight x).map_eq,map_measureReal_apply measurable_fst hx,
    map_measureReal_apply measurable_snd hB,Real.norm_eq_abs]
  exact abs_measureReal_sub_le_measureReal_symmDiff (hx.preimage measurable_fst).nullMeasurableSet
    (hB.preimage measurable_snd).nullMeasurableSet

#print axioms tendsto_couplingMismatch_iInter
#print axioms tendsto_measureReal_of_couplingMismatch

end KiwiLean.R404.Triangular
