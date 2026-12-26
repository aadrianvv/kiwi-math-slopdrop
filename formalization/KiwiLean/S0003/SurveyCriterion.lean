import KiwiLean.S0003.AdjacentRates
import KiwiLean.S0003.SeparatedEstimate

/-! Survey criterion for a chart mesh with polynomially many neighbors.
Use the representative law only in the retained interior, raw vacancy
bounds for pairs, and the singleton estimate on all discarded sites. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]

theorem surveyed_of_estimates {E : ι → Experiment α Ω} {l : Filter ι} {m : ℝ}
    {G : ι → Mesh α} {A : ι → α → Set Ω} {P : ι → Measure Ω}
    {g : ι → α → ℝ} {u : ι → ℝ} (large : Tendsto u l atTop)
    (scale : ∀ᶠ i in l, (E i).cap = exp (-u i))
    {D p : ℝ} (size : ∀ᶠ i in l, (E i).degree ≤ D * u i ^ p)
    (mass : Tendsto (fun i => (E i).mass) l (𝓝 m))
    (total : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ((E i).grid.sites.card:ℝ)*(E i).cap ≤ C)
    (survey : ∀ᶠ i in l, (E i).law = P i ∧ (E i).Survey (G i) (A i))
    (factor : ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, (E i).weight x = (E i).cap * g i x)
    (far : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      |(P i).real (joint ((G i).keep (A i)) s) / (E i).cap^k - ∏ x ∈ s, g i x| ≤ ε)
    (near : ∀ k : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ j ∈ (E i).grid.fringe s,
        (G i).Apart (insert j s) →
        (P i).real (joint (A i) (insert j s)) ≤ (E i).cap^k * (C * exp (-c * u i)))
    (small : Tendsto (fun i => (((G i).sites \ (E i).grid.sites).card:ℝ)*(E i).cap) l (𝓝 0))
    {K : ℝ} (single : ∀ᶠ i in l, ∀ x ∈ (G i).sites \ (E i).grid.sites,
      (P i).real (A i x) ≤ (E i).cap * K) :
    Surveyed P G A l m := by
  have pos : ∀ᶠ i in l, 0 < (E i).cap := by
    filter_upwards [scale] with i hi
    rw [hi]
    exact exp_pos _
  have degree : Tendsto (fun i => (E i).degree*(E i).cap) l (𝓝 0) := by
    refine (degree_decay large size zero_lt_one zero_le_one).congr' ?_
    filter_upwards [scale] with i hi
    rw [hi,one_mul,neg_one_mul]
  have rates : RareRates E l m := by
    refine rates_of_joint mass total degree survey pos factor far ?_
    intro k
    obtain ⟨c,C,hc,hC,H⟩ := near k
    refine adjacent_rates large size (survey.mono fun _ h => h.2) hc hC ?_
    filter_upwards [survey,H] with i hi h
    rw [hi.1]
    exact h
  refine ⟨E,rates.sparse,survey,?_⟩
  have B := small.mul_const K
  rw [zero_mul] at B
  have bounds : ∀ᶠ i in l, 0 ≤ (E i).bill (G i) (A i) ∧
      (E i).bill (G i) (A i) ≤ (((G i).sites \ (E i).grid.sites).card:ℝ)*(E i).cap*K := by
    filter_upwards [survey,single] with i hi h
    rw [mul_assoc]
    rw [← hi.1] at h
    exact (E i).discarded h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds B
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

#print axioms surveyed_of_estimates
end KiwiLean.S0003
