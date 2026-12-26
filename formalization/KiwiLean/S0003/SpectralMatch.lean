import KiwiLean.S0003.RelativeCost
import KiwiLean.S0003.PolarTests

/-! Pass from spectral data to joint vacancy estimates for fixed
finite selections of offsets, uniformly in the chosen tuple. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement Rayleigh
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure SpectralMatch (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (V g C x t p δ prob cost : ℝ) where
  Q : Form F
  K : Submodule ℝ F
  ground : Ground Q K
  flow : Flow ground
  path : ℝ → ℝ
  observation : Observation flow path C
  volume : Q.V = V
  gap : Q.g = g
  event : path t = prob
  small : bottom Q K ≤ x
  hit : |path 1 - 1| ≤ p
  rate : |bottom Q K * t - cost| ≤ δ

namespace SpectralMatch

theorem relative {V g C x t p δ prob cost : ℝ}
    (h : SpectralMatch F V g C x t p δ prob cost) (ht : 1 ≤ t) (hx : x ≤ g/2) :
    |prob / exp (-cost) - 1| ≤ relativeBudget V g C x t p δ := by
  have H := h.observation.relative_cost ht h.small
    (show x ≤ h.Q.g/2 by rw [h.gap];exact hx) h.hit h.rate
  rw [h.volume,h.gap,h.event] at H
  exact H

end SpectralMatch

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}
  {E : ι → Experiment α Ω} {P : ι → Measure Ω}
  {A : ι → α → Set Ω} {D : ι → α → Chart d}
  {T : Finset (Label d) → ι → α → Finset α}
  {c ζ : ℝ} {u t : ι → ℝ} {l : Filter ι}

theorem spectral_groups {V g : ℝ} (hg : 0 < g) (ht : Tendsto t l atTop)
    (records : ∀ k : ℕ, ∀ S, ∃ (C : ℝ) (x p δ : ι → ℝ),
      Tendsto x l (𝓝 0) ∧ Tendsto p l (𝓝 0) ∧ Tendsto δ l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
        ∃ v : s → Coord d → α, (∀ j : s, T S i j = (testOffsets c S).image (v j)) ∧
        ∀ Y : s → Finset (Coord d), (∀ j, Y j ⊆ testOffsets c S) →
          Nonempty (SpectralMatch F V g C (x i) (t i) (p i) (δ i)
            ((P i).real (joint (A i) (Mesh.additions s v Y)))
            (Polar.totalCost s (D i) Y (u i) ζ))) :
    Polar.GroupEstimate E P A D T c ζ u l := by
  intro k S ε he
  obtain ⟨C,x,p,δ,hx,hp,hd,h⟩ := records k S
  have B := relative_budget_limit hg ht hx hp hd V C
  filter_upwards [h, B.eventually (gt_mem_nhds he), ht.eventually (eventually_ge_atTop 1),
    hx.eventually (gt_mem_nhds (show 0 < g/2 by positivity))] with i hi b a z
  intro s hs
  obtain ⟨v,jointV,H⟩ := hi s hs
  refine ⟨v,jointV,?_⟩
  intro Y hY
  obtain ⟨f⟩ := H Y hY
  exact (f.relative a z.le).trans b.le

#print axioms spectral_groups
end KiwiLean.S0003
