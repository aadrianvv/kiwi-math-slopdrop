import KiwiLean.R033.SecondPairMass

/-! Mixing of actual negative-argument terminal decisions with the two marked initial pieces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_terminal_mixing (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 0 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    (u : ℝ) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) {K : ℝ} (kp : 0 ≤ K) :
    ∀ {k : ℕ} {S : Set (DyadicWorld F)}, InitialMark F k S →
    let E := firstWorlds F ⁻¹' (S ×ˢ S)
    ∃ c : ℝ, Tendsto (fun n => (secondConditional F W L η (d n)).real
      (secondRightTest F (d n) u K ∩ E)) atTop (𝓝 c) := by
  let h := terminalCut ∘ d
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have h2 (n) : 2 ≤ h n := by
    change 2 ≤ 2*(d n/4)
    have := d4 n
    omega
  let G := secondBrown F
  let U := secondLaw F W
  let : IsProbabilityMeasure U := secondLaw_prob W
  have ii := secondLaw_indep W ind
  have nn := secondLaw_noise W noise
  obtain ⟨P,μ,p,weak,inv,_,push,_⟩ := signed_terminal_convergence G U ii nn grow h2 lp η
  have null : NoSignedContact (μ.map (reverseSignedAt 0)) := p.signed_contact (reverseEndWall_cont ..) (fun t _ => reverseEndWall_nonneg lp t)
    (terminalWall_eventually _ _ _ grow) weak inv
  intro k S ms E
  have mc : compactTerminalTest K 2 0 ∈ continuityTests (signedFourLaw μ : Measure TerminalFour) := by
    have cont : Continuous (Prod.mk ((2:ℝ),(0:ℝ)) : TerminalFour → TerminalState) :=
      continuous_const.prodMk continuous_id
    exact ⟨((compactTerminalEvent_closed K).preimage cont).measurableSet,
      measure_mono_null (cont.frontier_preimage_subset _) (null.terminal_frontier kp 2 0)⟩
  let c := (signedFourLaw μ : Measure TerminalFour).real (compactTerminalTest K 2 0)
  let V := fun n => secondConditional F W L η (d n)
  let : ∀ n, IsProbabilityMeasure (V n) := fun n => secondConditional_prob W ind noise (h2 n) lp η
  let Q := fun n => (V n).prod (V n)
  let A := fun n => secondRightTest F (d n) u K
  have err := twin_replacement F ν H W raw ind noise good hg bp I big even d4 u lp η kp
  have both {S' : Set (DyadicWorld F)} (ms' : InitialMark F k S') :
      let E' := firstWorlds F ⁻¹' (S' ×ˢ S')
      ∃ b : ℝ, Tendsto (fun n => (Q n).real ((A n ×ˢ A n) ∩ (univ ×ˢ E'))) atTop (𝓝 b) := by
    intro E'
    let T := secondRecover F ⁻¹' S'
    let D := firstWorlds G ⁻¹' (T ×ˢ T)
    let R := fun n => terminalConditional G U L η (d n)
    have mix := p.initial_four_mixing grow h2 lp U ii nn weak
      (S:=fun _ => T) (T:=fun _ => T) (fun _ => secondInitial_recover ms')
      (fun _ => secondInitial_recover ms') mc
    obtain ⟨q,hq⟩ := second_pair_mass F W ind noise big lp η ms'
    have mass : Tendsto (fun n => (R n).real D) atTop (𝓝 q) := by
      refine hq.congr ?_
      intro n
      have eq := twin_mark_mass W L η (d n) ms'.1 MeasurableSet.univ
      simp only [inter_univ,preimage_univ,twinConditional,measureReal_prod_prod] at eq
      change (V n).real E' = (R n).real D
      change (R n).real D = (V n).real univ * (V n).real E' at eq
      rw [probReal_univ,one_mul] at eq
      exact eq.symm
    have diff := marked_terminal_transfer (W:=Q) err (fun _ => univ ×ˢ E')
    have sum := diff.add (mix.add (mass.const_mul c))
    rw [zero_add,zero_add] at sum
    refine ⟨c*q,sum.congr ?_⟩
    intro n
    let B := terminalProxy G (d n) K
    have mb : MeasurableSet B := (push n).measurable (compactTerminalTest_meas ..)
    have eq := twin_mark_mass W L η (d n) ms'.1 mb
    change (R n).real (D ∩ B) = (Q n).real ((univ ×ˢ E') ∩ twinProxy F (d n) K) at eq
    change (Q n).real ((A n ×ˢ A n) ∩ (univ ×ˢ E')) -
      (Q n).real (twinProxy F (d n) K ∩ (univ ×ˢ E')) +
      ((R n).real (D ∩ B) - c * (R n).real D + c * (R n).real D) = _
    rw [sub_add_cancel,eq,inter_comm (univ ×ˢ E'),sub_add_cancel]
  have mu : InitialMark F k univ := ⟨MeasurableSet.univ,fun _ _ _ => Iff.rfl⟩
  obtain ⟨a,ha⟩ := both mu
  simp only [univ_prod_univ,preimage_univ,inter_univ] at ha
  obtain ⟨b,hb⟩ := both ms
  exact second_of_twin V A E ha hb

#print axioms second_terminal_mixing
end KiwiLean.R033
