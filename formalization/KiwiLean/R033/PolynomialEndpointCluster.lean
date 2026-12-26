import KiwiLean.R033.InitialStreamCluster

/-! A common subsequence handles all initial Borel tests and all compact
terminal tests. Both ends of the word have the same initial law. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem polynomial_endpoint_cluster (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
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
    ∃ (μ : ProbabilityMeasure ReverseHistory) (Q : ProbabilityMeasure (ℕ → ℝ)) (j : ℕ → ℕ),
      StrictMono j ∧
      ReverseInvariant μ (reverseProposals F 0) 0 (reverseEndWall 0 L η) ∧
      NoSignedContact (μ.map (reverseSignedAt 0)) ∧
      ∀ m : ℕ, 0 < m → ∀ S T : Set (Fin m → ℝ), MeasurableSet S → MeasurableSet T →
      ∀ {K : ℝ}, 0 ≤ K →
      let X := seqPrefix m ∘ ordinaryPhysicalStream F
      let E := firstWorlds F ⁻¹' ((X ⁻¹' S) ×ˢ (X ⁻¹' T))
      let c := (signedFourLaw μ : Measure TerminalFour).real (compactTerminalTest K 2 0)
      let q := fun U => (Q : Measure (ℕ → ℝ)).real (seqPrefix m ⁻¹' U)
      Tendsto (fun n => (terminalConditional F W L η (d (j n))).real
        (physicalTerminalTest F (d (j n)) K ∩ E)) atTop (𝓝 (c * (q S * q T))) := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  obtain ⟨μ,inv,null,mix⟩ := physical_terminal_mixing F ν H W raw ind noise good hg bp I
    big even d4 lp η
  obtain ⟨Q,j,mono,cl⟩ := symmetric_stream_cluster F ν W raw ind noise grow h2 lp η
  refine ⟨μ,Q,j,mono,inv,null,?_⟩
  intro m mp S T ms mt K kp X E c q
  have sm := initial_prefix_mark F ms
  have tm := initial_prefix_mark F mt
  have err := (mix (S := fun _ => X ⁻¹' S) (T := fun _ => X ⁻¹' T) (fun _ => sm)
    (fun _ => tm) kp).comp mono.tendsto_atTop
  have mass : Tendsto (fun n => (terminalConditional F W L η (d (j n))).real E)
      atTop (𝓝 (q S * q T)) := by
    refine ((cl m mp S ms).mul (cl m mp T mt)).congr ?_
    intro n
    obtain ⟨V,hV,push⟩ := conditional_worlds F W ind noise (h2 (j n)) lp η
    rw [terminalWall_event] at hV
    change _ = (ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W))
      (symmetricFourEvent F (h (j n)) L η)).real E
    unfold Measure.real E X
    rw [push.measure_preimage (sm.1.prod tm.1).nullMeasurableSet,
      Measure.prod_prod,hV,cond_apply' sm.1,cond_apply' tm.1]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
    ring
  have lim := err.add (mass.const_mul c)
  rw [zero_add] at lim
  exact lim.congr fun n => sub_add_cancel _ _

#print axioms polynomial_endpoint_cluster
end KiwiLean.R033
