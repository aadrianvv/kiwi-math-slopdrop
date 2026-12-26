import KiwiLean.R033.PhysicalTerminalPath

/-! Exact joint law of both original signs, expressed on the same
translated clock as the canonical clipped reverse chain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def terminalTest (l s : ℝ) (f : ℝ → ℝ) : Set C(ℝ,ℝ) :=
  {z | ∀ t ∈ Icc l s, z t ≤ f t}

theorem terminalTest_meas (l s : ℝ) (f : ℝ → ℝ) : MeasurableSet (terminalTest l s f) := by
  apply IsClosed.measurableSet
  simp only [terminalTest,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

def terminalEvent (F : FBM.{0} (1/2)) (h : ℕ) (s : ℝ) (f : ℝ → ℝ) :=
  let g := fun t => f (t-terminalShift h s)
  physicalSignedEvent F h (Icc (log 2) (log ((h:ℝ)+2))) g g

def terminalPair (F : FBM.{0} (1/2)) (h : ℕ) (s : ℝ) (z : DyadicWorld F) :=
  (physicalTerminalPath F h s false z, physicalTerminalPath F h s true z)

theorem terminalEvent_pair (F : FBM.{0} (1/2)) (h : ℕ) (s : ℝ) (f : ℝ → ℝ) :
    let A := terminalTest (terminalStart h s) s f
    terminalEvent F h s f = terminalPair F h s ⁻¹' (A ×ˢ A) := by
  intro A
  ext z
  let b := terminalShift h s
  have E (sg : Bool) : physicalTerminalPath F h s sg z ∈ A ↔
      ∀ t ∈ Icc (log 2) (log ((h:ℝ)+2)), (∑ i : Fin (prefixCover h),
        ordinaryRefPulse F i.val ((h:ℝ)+2) (cutSign sg (z i.val).1) t) ≤ f (t-b) := by
    constructor
    · intro hz t ht
      have u := hz (t-b) ⟨sub_le_sub_right ht.1 b,by
        unfold b terminalShift; linarith only [ht.2]⟩
      simp only [physicalTerminalPath,ContinuousMap.coe_mk,b,sub_add_cancel] at u
      exact u
    · intro hz t ht
      have u := hz (t+b) ⟨by
          unfold terminalStart at ht
          unfold b
          linarith only [ht.1],by unfold b terminalShift; linarith only [ht.2]⟩
      rw [add_sub_cancel_right] at u
      exact u
  rw [Set.mem_preimage,Set.mem_prod]
  exact and_congr (E false).symm (E true).symm

theorem physical_terminal_law (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h : ℕ) (s : ℝ) (L : PathLaw (windowKernel (exp (terminalStart h s)) (exp s))) :
    MeasurePreserving (terminalPair F h s) W (L.rowMeasure.prod L.rowMeasure) := by
  obtain ⟨Q,p,pres,read⟩ := physical_pair_reference F window_chain_ready W
    (fun i z => (z i).1) (ind.comp (fun _ x => x.1) (fun _ => measurable_fst)) noise h
  let R := Q.translatedWindow s
  have push : MeasurePreserving R.path R.μ L.rowMeasure := ⟨R.path_meas,R.path_law_unique L⟩
  have eq : terminalPair F h s = Prod.map R.path R.path ∘ p := by
    funext z
    apply Prod.ext
    · ext t
      have e := (read z (t + terminalShift h s)).1
      rw [← Fin.sum_univ_eq_sum_range] at e
      exact e.symm
    · ext t
      have e := (read z (t + terminalShift h s)).2
      rw [← Fin.sum_univ_eq_sum_range] at e
      exact e.symm
  rw [eq]
  exact (push.prod push).comp pres

#print axioms terminalEvent_pair
#print axioms physical_terminal_law
end KiwiLean.R033
