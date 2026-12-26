import KiwiLean.R033.TerminalSegmentCut
import KiwiLean.R033.InitialMark
import KiwiLean.R033.OrientedTests
import KiwiLean.R033.TerminalPairMarked

/-! The other sign may be tested simultaneously. Integrating out its
upper frequencies leaves an initial mark of weight at most one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem terminalTest_mass {l s : ℝ} (wide : l ≤ reverseClock s 1)
    (Q : PathLaw (windowKernel (exp l) (exp s))) {f : ℝ → ℝ}
    (fp : ∀ t ∈ Icc l s, 0 ≤ f t) :
    0 < Q.rowMeasure.real (terminalTest l s f) := by
  have band (t : ℝ) (ht : t ∈ Icc l s) := And.intro (exp_le_exp.mpr ht.1) (exp_le_exp.mpr ht.2)
  rw [PathLaw.rowMeasure,measureReal_def,Measure.map_apply Q.path_meas (terminalTest_meas ..)]
  exact physical_window_mass_pos (exp_pos _) (exp_lt_exp.mpr (reverseWindow_lt wide))
    Q _ band f fp

def markedPairMass (sg : Bool) (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F)) (h : ℕ)
    (f : ℝ → ℝ) (S : Set (DyadicWorld F)) (U T : Set C(ℝ,ℝ)) : ℝ :=
  (W.restrict S).real (terminalPair F h 0 ⁻¹' orientedTests sg U T) / W.real (terminalEvent F h 0 f)

theorem markedPairMass_law (sg : Bool) (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h k : ℕ} (hk : k ≤ prefixCover h) {S : Set (DyadicWorld F)} (ms : InitialMark F k S)
    (h2 : 2 ≤ h) {f : ℝ → ℝ} (fp : ∀ t ∈ Icc (terminalStart h 0) 0, 0 ≤ f t)
    {T : Set C(ℝ,ℝ)} (mt : MeasurableSet T) (sub : T ⊆ terminalTest (terminalStart h 0) 0 f) :
    ∃ (L : PathLaw (windowKernel (exp (terminalStart h 0)) (terminalEdge h k)))
      (R : PathLaw (windowKernel (terminalEdge h k) (exp 0)))
      (τ : Measure C(ℝ,ℝ)), IsFiniteMeasure τ ∧ τ ≤ L.rowMeasure ∧
      ∀ U : Set C(ℝ,ℝ), MeasurableSet U →
        markedPairMass sg F W h f S U T = (pathSumLaw τ R.rowMeasure).real U /
          (pathSumLaw L.rowMeasure R.rowMeasure).real (terminalTest (terminalStart h 0) 0 f) := by
  obtain ⟨L,R,σ,_,dom,pair⟩ := terminalPair_marked F W ind noise hk ms
  let Q := independentWindow L R
  let A := terminalTest (terminalStart h 0) 0 f
  let V := pathSumLaw L.rowMeasure R.rowMeasure
  have ma : MeasurableSet A := terminalTest_meas ..
  have eq : V = Q.rowMeasure := pathSumLaw_window L R Q
  have pos : 0 < V.real A := by
    rw [eq]
    exact terminalTest_mass (terminalStart_wide h2 0) Q fp
  have nz : V A ≠ 0 := by
    intro hz
    rw [measureReal_def,hz,ENNReal.toReal_zero] at pos
    exact pos.false
  obtain ⟨τ,_,le,price⟩ := oriented_normalize sg dom mt sub nz
  have full := physical_terminal_law F W ind noise h 0 Q
  have den : W.real (terminalEvent F h 0 f) = V.real A * V.real A := by
    rw [terminalEvent_pair,eq,measureReal_def,
      full.measure_preimage (ma.prod ma).nullMeasurableSet,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  refine ⟨L,R,τ,inferInstance,le,?_⟩
  intro U mu
  rw [markedPairMass,den,measureReal_def,pair.measure_preimage (orientedTests_meas sg mu mt).nullMeasurableSet]
  change (pairTotal σ R.rowMeasure).real (orientedTests sg U T) / (V.real A * V.real A) =
    (pathSumLaw τ R.rowMeasure).real U / V.real A
  rw [price U mu]
  exact mul_div_mul_left _ _ pos.ne'

#print axioms markedPairMass_law
end KiwiLean.R033
