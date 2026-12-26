import KiwiLean.R033.PhysicalTerminalLaw
import KiwiLean.R033.WindowHistoryStationary
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! The two original signs, conditioned jointly, are independent copies
of the canonical zeroth reverse path. The identity holds at each real
cutoff, prior to the weak limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem conditioned_square {X : Type} [MeasurableSpace X] (U : Measure X)
    [IsProbabilityMeasure U] (A : Set X) :
    ProbabilityTheory.cond (U.prod U) (A ×ˢ A) =
      (ProbabilityTheory.cond U A).prod (ProbabilityTheory.cond U A) := by
  unfold ProbabilityTheory.cond
  rw [Measure.prod_prod,← Measure.prod_restrict,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,ENNReal.mul_inv (Or.inr (measure_ne_top U A)) (Or.inl (measure_ne_top U A))]

theorem reverseWindow_terminal (F : FBM.{0} (1/2)) {l s : ℝ} {K : ℕ}
    (wide : l ≤ reverseClock s 1) (cover : reverseClock s K ≤ l) (f : ℝ → ℝ)
    {P : ProbabilityMeasure ReverseHistory}
    (law : MeasurePreserving (reverseWindowHistory F l s K)
      (ProbabilityTheory.cond (reverseWindowMeasure F K) (reverseWindowEvent F l s K f))
      (P : Measure ReverseHistory))
    (L : PathLaw (windowKernel (exp l) (exp s))) :
    ProbabilityTheory.cond L.rowMeasure (terminalTest l s f) =
      (P.map (reverseAt 0) : Measure C(ℝ,ℝ)) := by
  obtain ⟨Q,T,p,read⟩ := reverseWindow_law F wide cover
  have pq : MeasurePreserving Q.path Q.μ L.rowMeasure := ⟨Q.path_meas,Q.path_law_unique L⟩
  have full : MeasurePreserving (reverseAt 0 ∘ reverseWindowHistory F l s K)
      (reverseWindowMeasure F K) L.rowMeasure := by
    have e : reverseAt 0 ∘ reverseWindowHistory F l s K = Q.path ∘ T := by
      funext w
      ext t
      exact (read w t).symm
    rw [e]
    exact pq.comp p
  have push : MeasurePreserving (reverseAt 0 ∘ reverseWindowHistory F l s K)
      (ProbabilityTheory.cond (reverseWindowMeasure F K) (reverseWindowEvent F l s K f))
      (P.map (reverseAt 0) : Measure C(ℝ,ℝ)) :=
    (MeasurePreserving.mk (reverseAt_continuous 0).measurable rfl).comp law
  exact (conditioned_preserving full (terminalTest_meas ..)).map_eq.symm.trans push.map_eq

theorem physical_terminal_conditioned (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (h2 : 2 ≤ h) (s : ℝ) (f : ℝ → ℝ) {P : ProbabilityMeasure ReverseHistory}
    (law : let l := terminalStart h s
           let K := prefixCover h
           MeasurePreserving (reverseWindowHistory F l s K)
             (ProbabilityTheory.cond (reverseWindowMeasure F K) (reverseWindowEvent F l s K f))
             (P : Measure ReverseHistory)) :
    let Q := P.map (reverseAt 0)
    MeasurePreserving (terminalPair F h s) (ProbabilityTheory.cond W (terminalEvent F h s f))
      ((Q.prod Q) : Measure (C(ℝ,ℝ) × C(ℝ,ℝ))) := by
  let L := brownianWindow F (exp_pos _) (exp_lt_exp.mpr (reverseWindow_lt (terminalStart_wide h2 s)))
  have eq := reverseWindow_terminal F (terminalStart_wide h2 s) (terminalStart_cover h s) f law L
  let A := terminalTest (terminalStart h s) s f
  have ma : MeasurableSet A := terminalTest_meas ..
  have H := conditioned_preserving (physical_terminal_law F W ind noise h s L) (ma.prod ma)
  rw [conditioned_square,show ProbabilityTheory.cond L.rowMeasure A = _ from eq] at H
  rw [terminalEvent_pair]
  exact H

#print axioms physical_terminal_conditioned
end KiwiLean.R033
