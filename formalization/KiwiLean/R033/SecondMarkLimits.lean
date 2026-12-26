import KiwiLean.R033.SecondLift

/-! Conditional convergence of arbitrary initial marks with only the negative-argument Brownian wall imposed. The auxiliary independent copy cancels exactly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem secondLift_preimage (F : FBM.{0} (1/2)) (h : ℕ) (L η : ℝ) :
    secondLift F ⁻¹' symmetricPhysicalEvent (secondBrown F) h L η =
      secondPhysicalEvent F h L η ×ˢ secondPhysicalEvent F h L η := by
  ext p
  rfl

theorem secondLaw_mass (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W] (h : ℕ) (L η : ℝ) :
    secondLaw F W (symmetricPhysicalEvent (secondBrown F) h L η) =
      W (secondPhysicalEvent F h L η) * W (secondPhysicalEvent F h L η) := by
  rw [secondLaw,Measure.map_apply (secondLift_meas _) (initial_symmetric_meas ..),
    secondLift_preimage,Measure.prod_prod]

theorem secondPhysical_pos (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (h2 : 2 ≤ h) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    W (secondPhysicalEvent F h L η) ≠ 0 := by
  intro zero
  apply symmetricPhysicalEvent_pos F W ind noise h2 lp η
  exact measure_mono_null (fun _ hz => hz.2) zero

theorem second_mark_limits (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) {L : ℝ} (lp : 0 ≤ L) (η : ℝ)
    {k : ℕ} {S : Set (DyadicWorld F)} (ms : InitialMark F k S) :
    let A n := secondPhysicalEvent F (terminalCut (d n)) L η
    ∃ p : ℝ, Tendsto (fun n => W.real (A n ∩ S) / W.real (A n)) atTop (𝓝 p) := by
  intro A
  let V := secondLaw F W
  let : IsProbabilityMeasure V := secondLaw_prob W
  have sm : InitialMark (secondBrown F) k (secondRecover F ⁻¹' S) := by
    refine ⟨secondRecover_meas F ms.1,?_⟩
    intro x y he
    exact ms.2 _ _ fun i hi => by simp only [secondRecover,he i hi]
  obtain ⟨p,hp⟩ := initial_mark_limits (secondBrown F) V (secondLaw_indep W ind)
    (secondLaw_noise W noise) big lp η k _ sm
  refine ⟨p,hp.congr' ?_⟩
  have grow : Tendsto (terminalCut ∘ d) atTop atTop := evenQuarter_tendsto.comp big
  filter_upwards [grow.eventually_ge_atTop 2] with n hn
  let B := symmetricPhysicalEvent (secondBrown F) (terminalCut (d n)) L η
  have eq : V (B ∩ secondRecover F ⁻¹' S) = W (A n) * W (A n ∩ S) := by
    have read : secondLift F ⁻¹' (B ∩ secondRecover F ⁻¹' S) = A n ×ˢ (A n ∩ S) := by
      rw [preimage_inter,show secondLift F ⁻¹' B = A n ×ˢ A n from secondLift_preimage ..]
      ext z
      exact and_assoc
    rw [show V = (W.prod W).map (secondLift F) from rfl,Measure.map_apply
      (secondLift_meas _) ((initial_symmetric_meas ..).inter sm.1),read,Measure.prod_prod]
  have nz : W.real (A n) ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨secondPhysical_pos W ind noise hn lp η,measure_ne_top _ _⟩
  change V.real (B ∩ secondRecover F ⁻¹' S) / V.real B = _
  have den : V B = W (A n) * W (A n) := secondLaw_mass W _ L η
  simp only [measureReal_def,eq,den,ENNReal.toReal_mul]
  exact mul_div_mul_left _ _ nz

#print axioms second_mark_limits
end KiwiLean.R033
