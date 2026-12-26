import KiwiLean.R033.NegativeLimitCompacts

/-! Reduction of the original conditional probability to initial
coefficient cylinders in one ordering and interior error control. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

def InitialCylinderLimits (F : FBM (1/2)) (W : Measure (DyadicWorld F))
    (d : ℕ → ℕ) (L η : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ S : Set (Fin m → ℝ), MeasurableSet S →
    let X := seqPrefix m ∘ ordinaryPhysicalStream F
    let A n := symmetricPhysicalEvent F (terminalCut (d n)) L η
    ∃ p : ℝ, Tendsto (fun n => W.real (A n ∩ X ⁻¹' S) / W.real (A n)) atTop (𝓝 p)

theorem negative_limit_of_initial (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    (interior : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ J : ℝ in atTop, ∀ᶠ n : ℕ in atTop,
      Even n → (terminalConditional F W L η n).real (physicalInteriorTest F n J)ᶜ ≤ ε)
    (initial : InitialCylinderLimits F W d L η) :
    ∃ p : ℝ, Tendsto (fun n => (terminalConditional F W L η (d n)).real
      (physicalTerminalWord F (d n) ⁻¹' negativeDegree (d n))) atTop (𝓝 p) := by
  apply negative_limit_of_compacts F W big even L η interior
  intro r K rp r1 kp
  let V := fun n => terminalConditional F W L η (d n)
  let : ∀ n, IsFiniteMeasure (V n) := fun n => terminal_finite F W L η (d n)
  refine limit_by_fixed_tests V (fun n => physicalTerminalTest F (d n) K)
    (fun n => physicalSmallTest F (d n) r) ?_
  intro ε ep
  obtain ⟨m,S,mp,ms,approx⟩ := four_disk_approx F ν H m0 m2 W raw ind noise big lp η rp r1 ep
  obtain ⟨μ,_,_,mix⟩ := physical_terminal_mixing F ν H W raw ind noise good hg bp I
    big even d4 lp η
  obtain ⟨p,hp⟩ := initial m mp S ms
  let X := seqPrefix m ∘ ordinaryPhysicalStream F
  let E := firstWorlds F ⁻¹' ((X ⁻¹' S) ×ˢ (X ⁻¹' S))
  let c := (signedFourLaw μ : Measure TerminalFour).real (compactTerminalTest K 2 0)
  refine ⟨E,c*(p*p),?_,approx⟩
  let h := terminalCut ∘ d
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  have sm := initial_prefix_mark F ms
  have err := mix (S := fun _ => X ⁻¹' S) (T := fun _ => X ⁻¹' S) (fun _ => sm)
    (fun _ => sm) kp
  have mass : Tendsto (fun n => (V n).real E) atTop (𝓝 (p * p)) := by
    refine (hp.mul hp).congr ?_
    intro n
    obtain ⟨U,hU,push⟩ := conditional_worlds F W ind noise (h2 n) lp η
    rw [terminalWall_event] at hU
    change _ = (ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W))
      (symmetricFourEvent F (h n) L η)).real E
    unfold Measure.real E X
    rw [push.measure_preimage (sm.1.prod sm.1).nullMeasurableSet,
      Measure.prod_prod,hU,cond_apply' sm.1]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
    unfold h
    simp only [Function.comp_apply]
    ring
  have lim := err.add (mass.const_mul c)
  rw [zero_add] at lim
  exact lim.congr fun n => sub_add_cancel _ _

#print axioms negative_limit_of_initial
end KiwiLean.R033
