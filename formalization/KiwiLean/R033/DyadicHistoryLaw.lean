import KiwiLean.R033.SignedHistoryInvariant
import KiwiLean.R033.FiniteReverseConvergence
import KiwiLean.R033.ReversePrefixDecay

/-! A moving dyadic terminal point gives a full finite update and
arbitrarily wide observations on exactly the same conditional law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal MeasureTheory Topology

def dyadicWallEvent (F : FBM.{0} (1/2)) (h K : ℕ) (s : ℝ) (f : ℝ → ℝ) :=
  let g := fun t => f (t-(cutClock K-s))
  physicalSignedEvent F h (Icc (log 2) (cutClock K)) g g

theorem dyadicWall_parameters {K h : ℕ} (dy : (h:ℝ)+2 = actualStart K) {s : ℝ}
    {f : ℝ → ℝ} (fp : ∀ t ∈ Iic s, 0 ≤ f t) :
    let S := Icc (log 2) (cutClock K)
    S.Nonempty ∧ (∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2) ∧
      ∀ t ∈ S, 0 ≤ f (t-(cutClock K-s)) := by
  have pos := actualStart_pos K
  have eq : exp (cutClock K) = (h:ℝ)+2 := (exp_log pos).trans dy.symm
  have two := exp_log (by norm_num : (0:ℝ)<2)
  exact ⟨nonempty_Icc.mpr (exp_le_exp.mp (by rw [two,eq];simp)),
    fun _ ht => ⟨two.symm.le.trans (exp_le_exp.mpr ht.1),(exp_le_exp.mpr ht.2).trans eq.le⟩,
    fun _ ht => fp _ (show _ ≤ s by linarith only [ht.2])⟩

theorem dyadic_history_law (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h K : ℕ} (h2 : 2 ≤ h) (dy : (h:ℝ)+2 = actualStart K) (sg : Bool) {s : ℝ} {f : ℝ → ℝ}
    (cf : Continuous f) (fp : ∀ t ∈ Iic s, 0 ≤ f t) :
    ∃ P : ProbabilityMeasure ReverseHistory, MeasurePreserving (reversePhysicalHistory F h K sg s)
      (ProbabilityTheory.cond W (dyadicWallEvent F h K s f)) (P : Measure ReverseHistory) := by
  obtain ⟨ne,band,gp⟩ := dyadicWall_parameters dy fp
  let S := Icc (log 2) (cutClock K)
  let g := fun t => f (t-(cutClock K-s))
  have cg : Continuous g := cf.comp (continuous_id.sub continuous_const)
  obtain ⟨Q,eq⟩ := signed_common_wall_law F W ind noise h
  have hp := physical_window_mass_pos (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast (show 2 < h+2 by omega)) Q S band g gp
  let E := dyadicWallEvent F h K s f
  have mass : 0 < W.real E := (sq_pos_of_pos hp).trans_eq (eq S ne g cg).symm
  have nz : W E ≠ 0 := by
    intro z
    rw [measureReal_def,z,ENNReal.toReal_zero] at mass
    exact lt_irrefl _ mass
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond W E) := cond_isProbabilityMeasure nz
  have pm := reversePhysicalHistory_meas F h K sg s
  exact ⟨⟨(ProbabilityTheory.cond W E).map _,(Measure.isProbabilityMeasure_map_iff
    pm.aemeasurable).mpr inferInstance⟩,pm,rfl⟩

#print axioms dyadic_history_law
end KiwiLean.R033
