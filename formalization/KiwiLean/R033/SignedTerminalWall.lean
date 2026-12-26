import KiwiLean.R033.SignedTerminalRead
import KiwiLean.R033.SignedLaplaceLimitContact

/-! Compact tests in both orientations of both signs. The threshold
and the reflection parameter can move with the sample size. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

abbrev TerminalState := (ℝ × ℝ) × TerminalFour

def compactTerminalEvent (K : ℝ) : Set TerminalState :=
  {z | ∀ rev sg : Bool, ∀ w ∈ Icc 0 K, terminalJoined z.1.1 rev sg z.2 w ≤ z.1.2}

def compactTerminalTest (K j b : ℝ) : Set TerminalFour := Prod.mk (j,b) ⁻¹' compactTerminalEvent K

theorem compactTerminalEvent_closed (K : ℝ) : IsClosed (compactTerminalEvent K) := by
  simp only [compactTerminalEvent,ofPred_forall]
  refine isClosed_iInter fun rev => isClosed_iInter fun sg =>
    isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  have h : Continuous (fun z : TerminalState => terminalJoined z.1.1 rev sg z.2) :=
    (terminalJoined_cont rev sg).comp (continuous_fst.fst.prodMk continuous_snd)
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem compactTerminalEvent_interior (K : ℝ) (z : TerminalState)
    (strict : ∀ rev sg : Bool, ∀ w ∈ Icc 0 K, terminalJoined z.1.1 rev sg z.2 w < z.1.2) :
    z ∈ interior (compactTerminalEvent K) := by
  let A := {x : TerminalState | ∀ rev sg : Bool, ∀ w ∈ Icc 0 K,
    terminalJoined x.1.1 rev sg x.2 w < x.1.2}
  have sub : A ⊆ compactTerminalEvent K := by
    intro x h rev sg w hw
    exact (h rev sg w hw).le
  apply interior_maximal sub _ strict
  have E : A = ⋂ rev : Bool, ⋂ sg : Bool, {x : TerminalState | ∀ w ∈ Icc 0 K,
      terminalJoined x.1.1 rev sg x.2 w < x.1.2} := by simp only [A,ofPred_forall]
  rw [E]
  apply isOpen_iInter_of_finite
  intro rev
  apply isOpen_iInter_of_finite
  intro sg
  let R := fun x : TerminalState => terminalJoined x.1.1 rev sg x.2 -
    ContinuousMap.const ℝ x.1.2
  have cr : Continuous R :=
    ((terminalJoined_cont rev sg).comp (continuous_fst.fst.prodMk continuous_snd)).sub
      (by fun_prop)
  have H := (compactSignedStrict_open K 0).preimage cr
  simpa only [R,Set.preimage_ofPred_eq,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    ContinuousMap.zero_apply,sub_neg] using H

theorem NoSignedContact.joined {μ : ProbabilityMeasure ReverseHistory}
    (null : NoSignedContact (μ.map (reverseSignedAt 0))) {K : ℝ} (kp : 0 ≤ K)
    (j : ℝ) (rev sg : Bool) (g : C(ℝ,ℝ)) :
    (signedFourLaw μ : Measure TerminalFour)
      (terminalJoined j rev sg ⁻¹' compactSignedContact K g) = 0 := by
  let Q : Measure C(ℝ,ℝ) := μ.map (reverseSignedAt 0)
  let L := fun v : TerminalPair => v.1 + terminalReflect j v.2
  have c : Continuous L := continuous_fst.add
    (terminalReflect_cont.comp (continuous_const.prodMk continuous_snd))
  have m := c.measurable (compactSignedContact_meas K g)
  change (signedFourLaw μ : Measure TerminalFour)
    (terminalInputs rev sg ⁻¹' (L ⁻¹' compactSignedContact K g)) = 0
  rw [(terminalInputs_preserving μ rev sg).measure_preimage m.nullMeasurableSet]
  change Q.prod Q _ = 0
  rw [Measure.prod_apply_symm m]
  apply lintegral_eq_zero_of_ae_eq_zero
  apply ae_of_all
  intro v
  apply measure_mono_null _ (null kp (g - terminalReflect j v))
  intro u hu
  constructor
  · intro w hw
    rw [ContinuousMap.sub_apply]
    exact le_sub_iff_add_le.mpr (hu.1 w hw)
  intro h
  exact hu.2 fun w hw => lt_sub_iff_add_lt.mp (h w hw)

theorem NoSignedContact.terminal_frontier {μ : ProbabilityMeasure ReverseHistory}
    (null : NoSignedContact (μ.map (reverseSignedAt 0))) {K : ℝ} (kp : 0 ≤ K)
    (j b : ℝ) :
    (signedFourLaw μ : Measure TerminalFour)
      (Prod.mk (j,b) ⁻¹' frontier (compactTerminalEvent K)) = 0 := by
  have no (rev sg : Bool) := measure_eq_zero_iff_ae_notMem.mp
    (null.joined kp j rev sg (ContinuousMap.const ℝ b))
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_all_iff.mpr (fun rev => ae_all_iff.mpr (no rev))] with z h
  intro hz
  have le : ((j,b),z) ∈ compactTerminalEvent K := (compactTerminalEvent_closed K).closure_eq ▸ hz.1
  apply hz.2
  apply compactTerminalEvent_interior
  intro rev sg
  by_contra fail
  exact h rev sg ⟨le rev sg,fail⟩

#print axioms NoSignedContact.terminal_frontier
end KiwiLean.R033
