import KiwiLean.S0002.GirthContinuity
import Mathlib.Topology.Compactness.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A positive jointly continuous speed density on a compact set of
unit tangent data gives uniform multiplicative comparison. -/
namespace KiwiLean.S0002.GirthContinuity
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X]

theorem uniform_relative (D : ℝ × X → ℝ) (K : Set X) (hK : IsCompact K)
    (hD : Continuous D) (s : ℝ) (hp : ∀ x ∈ K, 0 < D (s,x))
    (e : ℝ) (he : 0 < e) : ∀ᶠ t in 𝓝 s, ∀ x ∈ K,
      (1-e)*D (s,x) ≤ D (t,x) ∧ D (t,x) ≤ (1+e)*D (s,x) := by
  let U : Set (ℝ × X) := {p | (1-e)*D (s,p.2) < D p ∧ D p < (1+e)*D (s,p.2)}
  have cs : Continuous (fun p : ℝ × X => D (s,p.2)) := hD.comp (continuous_const.prodMk continuous_snd)
  have hU : IsOpen U := (isOpen_lt (continuous_const.mul cs) hD).inter (isOpen_lt hD (continuous_const.mul cs))
  have sub : ({s}:Set ℝ) ×ˢ K ⊆ U := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t=s := ht
    have H := mul_pos he (hp x hx)
    exact ⟨by dsimp [U]; nlinarith only [H], by dsimp [U]; nlinarith only [H]⟩
  obtain ⟨I,J,oI,_,i0,jK,inside⟩ := generalized_tube_lemma isCompact_singleton hK hU sub
  filter_upwards [oI.mem_nhds (i0 (mem_singleton _))] with t ht
  intro x hx
  have h : (t,x) ∈ U := inside ⟨ht,jK hx⟩
  exact ⟨h.1.le,h.2.le⟩

end
end KiwiLean.S0002.GirthContinuity
