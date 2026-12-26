import KiwiLean.S0003.AtlasSeparated
import KiwiLean.S0003.SurveyCriterion

/-! Raw vacancy inputs for the representative calculation. The law
of each finite pattern is derived by inclusion-exclusion. The summable
majorant can depend on the tuple length and the chart resolution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}

structure VacancyTests (E : ι → Experiment α Ω) (P : ι → Measure Ω)
    (G : ι → Mesh α) (A : ι → α → Set Ω) (D : ι → α → Chart d)
    (T : Finset (Label d) → ι → α → Finset α) (c : ℝ) (l : Filter ι) : Prop where
  meas : ∀ᶠ i in l, ∀ x, MeasurableSet (A i x)
  compact : ∃ K : Set (Chart d), IsCompact K ∧ (∀ B ∈ K, 0 < jacobian B) ∧
    ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, D i x ∈ K
  sub : ∀ S, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, T S i x ⊆ (G i).earlier x
  extra : ∀ k : ℕ, ∃ w : Label d → ℝ, Summable w ∧
    ∀ S, ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ x ∈ s, ∃ u : α → Label d,
      InjOn u (↑((G i).earlier x \ T S i x) : Set α) ∧
      (∀ j ∈ (G i).earlier x \ T S i x, u j ∉ S) ∧
      ∀ j ∈ (G i).earlier x \ T S i x,
        (P i).real (joint (A i) (insert j s)) ≤ (E i).cap^k * w (u j)
  finite : ∀ k : ℕ, ∀ S, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      ∃ u : s → Coord d → α, (∀ x : s, T S i x = (testOffsets c S).image (u x)) ∧
      ∀ Y : s → Finset (Coord d), (∀ x, Y x ⊆ testOffsets c S) →
        |(P i).real (joint (A i) (Mesh.additions s u Y)) / (E i).cap^k -
          ∏ x : s, Mesh.jointFactor (D i) x (Y x)| ≤ ε

theorem VacancyTests.separated {E : ι → Experiment α Ω} {P : ι → Measure Ω}
    [∀ i, IsProbabilityMeasure (P i)] {G : ι → Mesh α} {A : ι → α → Set Ω}
    {D : ι → α → Chart d} {T : Finset (Label d) → ι → α → Finset α}
    {c : ℝ} {l : Filter ι} (h : VacancyTests E P G A D T c l)
    (hd : 3 ≤ d) (cp : 0 < c) (pos : ∀ᶠ i in l, 0 < (E i).cap) (k : ℕ) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      |(P i).real (joint ((G i).keep (A i)) s) / (E i).cap^k -
        ∏ x ∈ s, representativeChance c (D i x)| ≤ ε := by
  obtain ⟨_,hc,a,charts⟩ := h.compact
  obtain ⟨_,summ,extra⟩ := h.extra k
  exact atlas_separated hd cp hc a charts h.meas pos h.sub summ extra (h.finite k)

end KiwiLean.S0003
