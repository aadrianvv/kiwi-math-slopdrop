import KiwiLean.S0012.DimensionCover
import KiwiLean.S0012.AffinityFinite
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! Deterministic last step of the finite-power-moment strict dimension drop.
All dimension assertions concern genuine Hausdorff dimension of Borel sets. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
noncomputable section
set_option linter.unusedSectionVars false

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable {ι : ℕ → Type*} [∀ n, Countable (ι n)]

/-- Measurable union of selected cylinders with summable mass has null limsup. -/
theorem null_frequentCover (μ : Measure X) (C : ∀ n, ι n → Set X)
    (h : ∑' n, μ (⋃ i, C n i) ≠ ∞) : μ (frequentCover C) = 0 := by
  have H := measure_limsup_atTop_eq_zero h
  have e : frequentCover C = limsup (fun n => ⋃ i, C n i) atTop := by
    ext x
    rw [mem_limsup_iff_frequently_mem,Filter.frequently_atTop]
    constructor
    · intro hx N
      obtain ⟨k,hk⟩ := mem_iUnion.mp (mem_iInter.mp hx N)
      exact ⟨k+N,Nat.le_add_left _ _,hk⟩
    · intro hx
      apply mem_iInter.mpr
      intro N
      obtain ⟨n,hn,hmem⟩ := hx N
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      exact mem_iUnion.mpr ⟨k,by rwa [Nat.add_comm k N]⟩
  rwa [← e] at H

private theorem not_frequentCover (F : ∀ n, ι n → Set X) {x : X} (h : x∉frequentCover F) :
    ∃ N : ℕ, ∀ k : ℕ, x∉⋃ i, F (k+N) i := by
  change x∉ ⋂ N : ℕ, ⋃ k : ℕ, ⋃ i, F (k+N) i at h
  have notall : ¬ ∀ N : ℕ, x∈⋃ k : ℕ, ⋃ i, F (k+N) i := fun H => h (mem_iInter.mpr H)
  obtain ⟨N,hN⟩ := not_forall.mp notall
  exact ⟨N,fun k hK => hN (mem_iUnion.mpr ⟨k,hK⟩)⟩

/-- If every ray at every depth is either small-W, low-mass with a
large W, or high-mass, then outside the null low-mass limsup every ray
belongs to the small-W limsup or the eventually high-mass set. -/
theorem full_mass_cover_union {κ β ν : ℕ → Type*} [∀ n, Countable (κ n)]
    [∀ n, Countable (β n)] [∀ n, Countable (ν n)]
    (μ : Measure X) (A : Set X) (hA : μ Aᶜ=0)
    (small : ∀ n, κ n → Set X) (bad : ∀ n, β n → Set X) (large : ∀ n, ν n → Set X)
    (hbad : ∑' n, μ (⋃ i, bad n i) ≠ ∞)
    (hcover : ∀ n, A ⊆ (⋃ i, small n i) ∪ (⋃ i, bad n i) ∪ ⋃ i, large n i) :
    μ (frequentCover small ∪ eventualCover large)ᶜ = 0 := by
  have hb := null_frequentCover μ bad hbad
  have sub : (frequentCover small ∪ eventualCover large)ᶜ ⊆ Aᶜ ∪ frequentCover bad := by
    intro x hx
    by_cases hxa : x∈A
    · right
      by_contra hb'
      have hn : x∉frequentCover small := fun h => hx (Or.inl h)
      have hl : x∉eventualCover large := fun h => hx (Or.inr h)
      have a := not_frequentCover small hn
      have b := not_frequentCover bad hb'
      obtain ⟨N,hN⟩ := a; obtain ⟨M,hM⟩ := b
      apply hl
      refine mem_iUnion.mpr ⟨N+M,mem_iInter.mpr fun k => ?_⟩
      have h := hcover (k+(N+M)) hxa
      have ns : x∉⋃ i, small (k+(N+M)) i := by
        have hEq : k+(N+M)=(k+M)+N := by omega
        rw [hEq]; exact hN (k+M)
      have nb : x∉⋃ i, bad (k+(N+M)) i := by
        rw [← Nat.add_assoc]; exact hM (k+N)
      exact h.resolve_left (fun hs => hs.elim ns nb)
    · exact Or.inl hxa
  apply le_antisymm _ bot_le
  exact (measure_mono sub).trans ((measure_union_le _ _).trans_eq (by simp [hA,hb]))

/-- A full-mass Borel set of strict dimension is obtained from the two
Hausdorff cover estimates and the affinity-controlled null limsup. -/
theorem full_mass_dim_upper {κ β ν : ℕ → Type*} [∀ n, Countable (κ n)]
    [∀ n, Countable (β n)] [∀ n, Countable (ν n)]
    (μ : Measure X) (A : Set X) (hA : μ Aᶜ=0)
    (small : ∀ n, κ n → Set X) (bad : ∀ n, β n → Set X) (large : ∀ n, ν n → Set X)
    (hsmall : ∀ n i, MeasurableSet (small n i)) (hlarge : ∀ n i, MeasurableSet (large n i))
    (hbad : ∑' n, μ (⋃ i, bad n i) ≠ ∞)
    (hcover : ∀ n, A ⊆ (⋃ i, small n i) ∪ (⋃ i, bad n i) ∪ ⋃ i, large n i)
    (d₁ d₂ : ℝ≥0) (r : ℕ → ℝ≥0∞) (hr : Tendsto r atTop (𝓝 0)) (hrm : Antitone r)
    (hdiam₁ : ∀ n i, Metric.ediam (small n i) ≤ r n)
    (hdiam₂ : ∀ n i, Metric.ediam (large n i) ≤ r n)
    (hc₁ : ∑' n, ∑' i, Metric.ediam (small n i)^(d₁:ℝ) ≠ ∞)
    (hc₂ : Tendsto (fun n => ∑' i, Metric.ediam (large n i)^(d₂:ℝ)) atTop (𝓝 0)) :
    ∃ B : Set X, MeasurableSet B ∧ μ Bᶜ = 0 ∧ dimH B ≤ max (d₁:ℝ≥0∞) (d₂:ℝ≥0∞) := by
  refine ⟨frequentCover small ∪ eventualCover large,
    (measurable_frequentCover small hsmall).union (measurable_eventualCover large hlarge),
    full_mass_cover_union μ A hA small bad large hbad hcover,?_⟩
  rw [dimH_union]
  exact max_le_max (dim_frequentCover_le small d₁ r hr hrm hdiam₁ hc₁)
    (dim_eventualCover_le large d₂ r hr hdiam₂ hc₂)

#print axioms lowMass_le_affinity
#print axioms full_mass_cover_union
#print axioms full_mass_dim_upper
end
end KiwiLean.S0012
