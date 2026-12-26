import KiwiLean.R033.InitialFourMixing

/-! Initial coefficient decisions on either ordering asymptotically
decouple from the actual four compact physical polynomial tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem physical_terminal_mixing (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    ∃ μ : ProbabilityMeasure ReverseHistory,
      ReverseInvariant μ (reverseProposals F 0) 0 (reverseEndWall 0 L η) ∧
      NoSignedContact (μ.map (reverseSignedAt 0)) ∧
      ∀ {k : ℕ} {S T : ℕ → Set (DyadicWorld F)},
      (∀ n, InitialMark F k (S n)) → (∀ n, InitialMark F k (T n)) →
      ∀ {K : ℝ}, 0 ≤ K →
      let V n := terminalConditional F W L η (d n)
      let E n := firstWorlds F ⁻¹' (S n ×ˢ T n)
      let c := (signedFourLaw μ : Measure TerminalFour).real (compactTerminalTest K 2 0)
      Tendsto (fun n => (V n).real (physicalTerminalTest F (d n) K ∩ E n) -
        c * (V n).real (E n)) atTop (𝓝 0) := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  obtain ⟨P,μ,p,weak,inv,_,push,_⟩ := signed_terminal_convergence F W ind noise grow h2 lp η
  have null : NoSignedContact (μ.map (reverseSignedAt 0)) := p.signed_contact (reverseEndWall_cont ..) (fun t _ => reverseEndWall_nonneg lp t)
    (terminalWall_eventually _ _ _ grow) weak inv
  refine ⟨μ,inv,null,?_⟩
  intro k S T ms mt K kp V E c
  have mc : compactTerminalTest K 2 0 ∈ continuityTests (signedFourLaw μ : Measure TerminalFour) := by
    have cont : Continuous (Prod.mk ((2:ℝ),(0:ℝ)) : TerminalFour → TerminalState) :=
      continuous_const.prodMk continuous_id
    exact ⟨((compactTerminalEvent_closed K).preimage cont).measurableSet,
      measure_mono_null (cont.frontier_preimage_subset _) (null.terminal_frontier kp 2 0)⟩
  have mix := p.initial_four_mixing grow h2 lp W ind noise weak ms mt mc
  have err := physical_terminal_replacement F ν H W raw ind noise good hg bp I
    big even d4 lp η kp
  let : ∀ n, IsProbabilityMeasure (terminalConditional F W L η (d n)) := by
    intro n
    apply (Measure.isProbabilityMeasure_map_iff (push n).measurable.aemeasurable).mp
    change IsProbabilityMeasure ((V n).map (signedTerminalFour F (h n)))
    rw [show (V n).map (signedTerminalFour F (h n)) = _ from (push n).map_eq]
    infer_instance
  have diff := marked_terminal_transfer err E
  have lim := diff.add mix
  rw [zero_add] at lim
  apply lim.congr
  intro n
  change _ - (V n).real (terminalProxy F (d n) K ∩ E n) +
    ((V n).real (E n ∩ terminalProxy F (d n) K) - c * (V n).real (E n)) = _
  rw [inter_comm (E n),sub_add_sub_cancel]

#print axioms physical_terminal_mixing
end KiwiLean.R033
