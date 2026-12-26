import KiwiLean.S0003.RareMesh

/-! Sufficient estimates in units of single-site vacancy probability.
For a separated list we only need an absolute error tending to zero
after rescaling. For a list and one nearby point the rescaled upper
bound must decay faster than the mesh degree grows. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]

structure RareRates (E : ι → Experiment α Ω) (l : Filter ι) (u : ℝ) : Prop where
  intensity : Tendsto (fun i => (E i).mass) l (𝓝 u)
  total : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ((E i).grid.sites.card:ℝ)*(E i).cap ≤ C
  degree : Tendsto (fun i => (E i).degree*(E i).cap) l (𝓝 0)
  costs : ∀ k : ℕ, ∃ e r : ι → ℝ,
    Tendsto e l (𝓝 0) ∧ Tendsto (fun i => (E i).degree*r i) l (𝓝 0) ∧
    ∀ᶠ i in l, 0 ≤ e i ∧ 0 ≤ r i ∧
      (E i).Accuracy k ((E i).cap^k*e i) ((E i).cap^k*r i)

namespace RareRates
variable {E : ι → Experiment α Ω} {l : Filter ι} {u : ℝ} (h : RareRates E l u)
include h

theorem sparse : Sparse E l u := by
  refine ⟨h.intensity,h.degree,?_⟩
  intro k
  obtain ⟨e,r,he,hr,d⟩ := h.costs k
  refine ⟨fun i => (E i).cap^k*e i,fun i => (E i).cap^k*r i,d.mono (fun _ q => q.2.2),?_⟩
  obtain ⟨C,c,b⟩ := h.total
  have H := (((hr.const_mul (k:ℝ)).add he).const_mul (C^k))
  rw [mul_zero,add_zero,mul_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
  · filter_upwards [d] with i di
    have := (E i).cap_nn
    have := (E i).deg_nn
    have := di.1
    have := di.2.1
    unfold Experiment.expense
    positivity
  filter_upwards [d,b] with i di bi
  have := (E i).cap_nn
  have := (E i).deg_nn
  have := di.1
  have := di.2.1
  unfold Experiment.expense
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) bi k) (by positivity :
      0 ≤ (k:ℝ)*((E i).degree*r i)+e i))
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem probability_zero : Tendsto (fun i => (E i).zero) l (𝓝 (exp (-u))) :=
  h.sparse.probability_zero

end RareRates
end KiwiLean.S0003
