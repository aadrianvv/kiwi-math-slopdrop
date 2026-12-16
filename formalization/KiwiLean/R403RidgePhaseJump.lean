import KiwiLean.R403RidgeTraceMass

/-! # The four normal phase masses in the second exchange

This reduces the analytic signed jump to one off-diagonal compactness
condition. Both boundary projections and all four finite changes are
computed on the same packet trace.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped ENNReal ComplexInnerProductSpace
noncomputable section
namespace KiwiLean.R403

open Transfer Transfer.Action Trace

variable {E X ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {a : Action E μ} {f : E →L[ℝ] ℝ} {l : f.ker →L[ℝ] ℝ}
    {K : Set E} {S : Slab E f.ker ι}

local notation "H" => Lp ℂ 2 μ
local notation "N" => RidgeChart.N f l
local notation "F" => normalSpace a (N : RidgeChart.G f l → E) 0

set_option maxHeartbeats 3200000 in
theorem RidgeFrame.phase_jump [Finite ι] [SeparableSpace H] [CompleteSpace F] {v : F}
    {u : l.ker →L[ℝ] E} (D : PacketData a F v u) (hv : ∀ᵐ ω ∂μ, (v : H) ω = 1)
    (s : D.toTracePackets.system.Seeds)
    {w : f.ker} {d : E} (B : RidgeFrame K S l w d)
    (hk : IsCompact K) (hS : S.tangent = f.ker.subtypeL)
    {P : Set E → H →L[ℂ] H} (hp : ∀ A, MeasurableSet A → IsStarProjection (P A))
    (ht : HasMoments P a.koopman)
    (Q : LiftedCuts (L := l.ker) P (S.tangent.comp l.ker.subtypeL) s.frame.ideal)
    (ρ : Measure E) [ρ.IsAddHaarMeasure] {M : E → H →L[ℂ] H}
    {γ : ℝ} (hM : Continuous M) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hcmp : ∀ᵐ z ∂ρ, ‖P (cutoff K z) - M z‖ ≤ γ)
    {R : EndSec l.ker H} (hr : Acts R (fun x => M (S.p + S.tangent x)))
    (hrp : IsStarProjection R) (hrm : R ∈ D.toTracePackets.alg)
    {e : f.ker} (he : 0 < l e) (hm : S.RegularMotion (S.tangent e))
    (hc : ∀ n : ℕ, Q.cut (S.border (S.tangent e) S.width) *
      (R - (Q.cut (S.middle (S.tangent e)) + Q.cut (S.border (S.tangent e) S.width))) ^ n *
      (Q.cut (S.middle (S.tangent e)) - Q.cut (S.middle (-S.tangent e))) ∈
        s.frame.ideal.comp) :
    PhaseJump a (ridgeMass K f l S.p) (ridgeMass K f l (S.p+S.tangent w))
      (ridgeMass K f l (S.p+(d-S.tangent w))) (ridgeMass K f l (S.p+d)) := by
  let freq := fun z => N ((RidgeChart.P f l) z)
  have mass (z : E) : ∃ U : FullNormalPhase a (N : RidgeChart.G f l → E) (freq z),
      Q.cut (S.parallelBand l K z) ∈ s.frame.ideal.fin ∧
        s.frame.ideal.tr (Q.cut (S.parallelBand l K z)) = ridgeMass K f l (S.p+z) * U.mass.toReal := by
    obtain ⟨U⟩ := exists_fullNormalPhase a (N : RidgeChart.G f l → E) (freq z)
    exact ⟨U,Slab.band_trace D hv s hk hS hp ht Q z U⟩
  have h₀ := mass 0
  have h₃ := mass d
  have e₀ : freq 0 = 0 := by simp [freq]
  have e₃ : freq d = freq (S.tangent w) + freq (d-S.tangent w) := by
    dsimp only [freq]
    rw [← map_add,← map_add,add_sub_cancel]
  rw [e₀,add_zero] at h₀
  rw [e₃] at h₃
  obtain ⟨U₀,m₀⟩ := h₀
  obtain ⟨U₁,m₁⟩ := mass (S.tangent w)
  obtain ⟨U₂,m₂⟩ := mass (d-S.tangent w)
  obtain ⟨U₃,m₃⟩ := h₃
  have hP := ht.spectral hp
  have p := B.crossing Q ρ hP hM hγ hlt hcmp hr hrp hrm hm
  have q := B.crossing Q ρ hP hM hγ hlt hcmp hr hrp hrm hm.neg
  have ha (b : ℝ) := Q.commute hP (S.measurable_border (S.tangent e) b)
    (S.measurable_border (-S.tangent e) b)
  obtain ⟨j₁,j₂⟩ := B.operator_jumps Q hk.isClosed he hm hP
  exact PhaseJump.of_crossings U₀ U₁ U₂ U₃ p q (ha _) (ha _) hc j₁ j₂ m₀ m₁ m₂ m₃

end KiwiLean.R403
