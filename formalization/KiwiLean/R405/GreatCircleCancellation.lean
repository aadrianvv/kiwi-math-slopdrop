import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

/-! # R405: the intersection of great circles and cancellation of the projection

In a simultaneous round metric the fixed circle is a great circle. Any translate by
a linear sphere isometry meets it. Once the two lifted maps have equal projections
there, local unramifiedness gives true equality of germs and the identity principle
gives equality on a connected holomorphic chart. -/

namespace KiwiLean.R405
open Set Filter Topology

/-- Two linear hyperplanes in dimension at least three share a point of the unit sphere. -/
theorem great_sections_meet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hd : 3 ≤ Module.finrank ℝ V) (l k : V →ₗ[ℝ] ℝ) :
    ∃ z : V, ‖z‖ = 1 ∧ l z = 0 ∧ k z = 0 := by
  let L : V →ₗ[ℝ] ℝ × ℝ := l.prod k
  have hn : L.ker ≠ ⊥ := by
    intro he
    have hl := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp he)
    have h2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
    omega
  obtain ⟨v, hker, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have he : L v = 0 := hker
  have hl : l v = 0 := congrArg Prod.fst he
  have hk : k v = 0 := congrArg Prod.snd he
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · simp [hl]
  · simp [hk]

/-- Literally a point in the great circle whose image under a round isometry
again belongs to that same great circle. -/
theorem great_circle_hits_translate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hd : 3 ≤ Module.finrank ℝ V) (l : V →ₗ[ℝ] ℝ) (A : V ≃ₗᵢ[ℝ] V) :
    ∃ z : V, ‖z‖ = 1 ∧ l z = 0 ∧ ‖A z‖ = 1 ∧ l (A z) = 0 := by
  obtain ⟨z, hz, hz1, hz2⟩ := great_sections_meet hd l (l.comp A.toLinearEquiv.toLinearMap)
  exact ⟨z, hz, hz1, (A.norm_map z).trans hz, hz2⟩

/-- Cancellation near a common real point: both families can leave the real
locus nearby. Injectivity merely on that locus is used for the central equality;
local injectivity in the ambient space is used for the neighborhood. -/
theorem germ_cancel_at_real_point {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p q : X → Y} {h : Y → Z} {R : Set Y} {z : X} (hr : InjOn h R)
    (hpR : p z ∈ R) (hqR : q z ∈ R) (hh : (h ∘ p) = (h ∘ q))
    (hpc : ContinuousAt p z) (hqc : ContinuousAt q z)
    (hunram : ∃ U ∈ 𝓝 (p z), InjOn h U) : p =ᶠ[𝓝 z] q := by
  have hpq : p z = q z := hr hpR hqR (congrFun hh z)
  obtain ⟨U, hU, hUi⟩ := hunram
  have hup : ∀ᶠ x in 𝓝 z, p x ∈ U := hpc.eventually hU
  have huq : ∀ᶠ x in 𝓝 z, q x ∈ U := hqc.eventually (hpq ▸ hU)
  filter_upwards [hup, huq] with x hx hy
  exact hUi hx hy (congrFun hh x)

/-- The complete projection-identity step on any connected holomorphic chart. -/
theorem analytic_projected_maps_agree {p q : ℂ → ℂ} {Z : Type*} {h : ℂ → Z}
    {D R : Set ℂ} {z : ℂ} (hD : IsPreconnected D) (hz : z ∈ D)
    (hp : AnalyticOnNhd ℂ p D) (hq : AnalyticOnNhd ℂ q D) (hr : InjOn h R)
    (hpR : p z ∈ R) (hqR : q z ∈ R) (hh : (h ∘ p) = (h ∘ q))
    (hunram : ∃ U ∈ 𝓝 (p z), InjOn h U) : EqOn p q D :=
  hp.eqOn_of_preconnected_of_eventuallyEq hq hD hz
    (germ_cancel_at_real_point hr hpR hqR hh (hp z hz).continuousAt (hq z hz).continuousAt hunram)

#print axioms great_circle_hits_translate
#print axioms analytic_projected_maps_agree
end KiwiLean.R405
