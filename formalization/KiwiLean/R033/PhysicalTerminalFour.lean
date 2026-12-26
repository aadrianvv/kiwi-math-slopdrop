import KiwiLean.R033.PhysicalTerminalWindows

/-! The four continuous outputs are independent after conditioning on
the actual symmetric test. This holds for every admissible finite h. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

abbrev TerminalPair := C(ℝ,ℝ) × C(ℝ,ℝ)
abbrev TerminalFour := TerminalPair × TerminalPair

def terminalFour (F : FBM.{0} (1/2)) (h : ℕ) (s : ℝ) (z : Fin 3 → DyadicWorld F) : TerminalFour :=
  (terminalPair F h s (z 0),terminalPair F h s (z 1))

def symmetricFourEvent (F : FBM.{0} (1/2)) (h : ℕ) (L η : ℝ) :=
  physicalWall F h (Icc (log 2) (log ((h:ℝ)+2)))
    (fun t => L * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t)))

def terminalFourLaw (P : ProbabilityMeasure ReverseHistory) : ProbabilityMeasure TerminalFour :=
  let Q := P.map (reverseAt 0)
  (Q.prod Q).prod (Q.prod Q)

theorem physical_terminal_four (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (h2 : 2 ≤ h) (s L η : ℝ) {P : ProbabilityMeasure ReverseHistory}
    (law : let l := terminalStart h s
           let K := prefixCover h
           let f := terminalWall s L η h
           MeasurePreserving (reverseWindowHistory F l s K)
             (ProbabilityTheory.cond (reverseWindowMeasure F K) (reverseWindowEvent F l s K f))
             (P : Measure ReverseHistory)) :
    MeasurePreserving (terminalFour F h s)
      (ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W)) (symmetricFourEvent F h L η))
      (terminalFourLaw P : Measure TerminalFour) := by
  let A := symmetricPhysicalEvent F h L η
  have ma : MeasurableSet A := by
    have ne := nonempty_Icc.mpr (log_le_log (by norm_num : (0:ℝ)<2)
      (show 2 ≤ (h:ℝ)+2 by simp))
    exact physical_signed_meas F h _ ne (by fun_prop) (by fun_prop)
  have p := physical_terminal_conditioned F W ind noise h2 s (terminalWall s L η h) law
  rw [terminalWall_event] at p
  have joint := conditioned_preserving (first_two_of_three W) (ma.prod ma)
  rw [conditioned_square] at joint
  rw [symmetricFourEvent,physical_wall_ends]
  exact (p.prod p).comp joint

theorem terminalFourLaw_tendsto {P : ℕ → ProbabilityMeasure ReverseHistory}
    {μ : ProbabilityMeasure ReverseHistory} (weak : Tendsto P atTop (𝓝 μ)) :
    Tendsto (fun n => terminalFourLaw (P n)) atTop (𝓝 (terminalFourLaw μ)) := by
  have a := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P μ weak
    (reverseAt_continuous 0)
  have b := (ProbabilityMeasure.continuous_prod.tendsto _).comp (a.prodMk_nhds a)
  exact (ProbabilityMeasure.continuous_prod.tendsto _).comp (b.prodMk_nhds b)

#print axioms physical_terminal_four
#print axioms terminalFourLaw_tendsto
end KiwiLean.R033
