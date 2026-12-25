import KiwiLean.R404.RingRoughCompactTransfer

/-! Compact interior price comparison suffices for the ranked angular
stability input and hence the positive critical disk amplitude. The
cross-mesh comparison of these compact probes remains an explicit input. -/

noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

def CompactRingTransfer (ρ : ℝ) : Prop :=
  ∃ᶠ τ in 𝓝[>] (0:ℝ), ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 0 < α ∧
    ∀ d w : ℝ, 0 < d → 8*d ≤ w → w ≤ α →
      ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ), compactMatch ρ τ ε d w δ η

theorem stable_of_compact_rings (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (transfer : CompactRingTransfer ρ) : Stable (ringExperiment ρ) := by
  refine (transfer.and_eventually self_mem_nhdsWithin).mono ?_
  rintro τ ⟨step,tp⟩
  have pos : 0 < τ := tp
  obtain ⟨l,lp,base⟩ := ring_support_floor charts rp rs pos
  let ε := l*τ/12
  have ep : 0 < ε := div_pos (mul_pos lp pos) (by norm_num)
  obtain ⟨α,ap,pairs⟩ := step ε ep
  obtain ⟨d,w,ds,dw,small,close⟩ := compact_values_close rs pos ep ap
  have tiny : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Icc (0:ℝ) (1/10000) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1/10000 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with δ low high
    exact ⟨(show 0 < δ from low).le,high.le⟩
  refine ((pairs d w ds dw small).and_eventually (base.and tiny)).mono ?_
  rintro δ ⟨run,lower,smallδ⟩
  refine (run.and_eventually lower).mono ?_
  rintro η ⟨pair,floor⟩
  exact supports_via_compact_match pos lp (by unfold ε; linarith) floor
    (close.mono fun _ price => price δ smallδ η) pair

theorem sharp_of_compact_rings (charts : DomainCharts) {ρ : ℝ} (rp : 0 < ρ)
    (rs : ρ ≤ 1/10000) (transfer : CompactRingTransfer ρ) :
    ∃ c : ℝ, 0 < c ∧ Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c :=
  sharp_of_rings charts rp rs (stable_of_compact_rings charts rp rs transfer)

#print axioms stable_of_compact_rings
#print axioms sharp_of_compact_rings
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
