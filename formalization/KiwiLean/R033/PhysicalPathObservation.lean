import KiwiLean.R033.ReversePhysicalPath
import KiwiLean.R033.WindowPositiveBridge
import Mathlib.Probability.ConditionalProbability

/-! A concrete source for the weak-limit criterion. Both signs are
conditioned on the original dyadic world before the low-frequency
path is observed. Positivity follows from the window representation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem physical_path_observation (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h : ℕ} (h2 : 2 ≤ h) (S : Set ℝ) (ne : S.Nonempty)
    (band : ∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2)
    (g : ℝ → ℝ) (cg : Continuous g) (gp : ∀ t ∈ S, 0 ≤ g t)
    (K : ℕ) (sg : Bool) (s : ℝ) (f : ℝ → ℝ)
    (wall : ∀ t, g (t + (cutClock K-s)) ≤ f t) :
    ∃ P : ProbabilityMeasure C(ℝ,ℝ), ∀ width : ℝ, Icc (cutClock K-width) (cutClock K) ⊆ S →
      Nonempty (ReverseObservation F P s f (fun y t => y t) width) := by
  let A := physicalSignedEvent F h S g g
  let path := reversePhysicalPath F h K sg s
  have pm : Measurable path := reversePhysicalPath_meas F h K sg s
  obtain ⟨Q,eq⟩ := signed_common_wall_law F W ind noise h
  have hp := physical_window_mass_pos (by norm_num : (0:ℝ) < 2)
    (by exact_mod_cast (show 2 < h+2 by omega)) Q S band g gp
  have mass : 0 < W.real A := (sq_pos_of_pos hp).trans_eq (eq S ne g cg).symm
  have nz : W A ≠ 0 := by
    intro z
    rw [measureReal_def,z,ENNReal.toReal_zero] at mass
    exact lt_irrefl _ mass
  let _ : IsProbabilityMeasure (ProbabilityTheory.cond W A) := cond_isProbabilityMeasure nz
  let P : ProbabilityMeasure C(ℝ,ℝ) := ⟨(ProbabilityTheory.cond W A).map path,
    (Measure.isProbabilityMeasure_map_iff pm.aemeasurable).mpr inferInstance⟩
  refine ⟨P,fun width inside => ⟨⟨W,ind,noise,h,h2,S,ne,band,g,cg,gp,K,sg,inside,wall,
    path,fun _ _ => rfl,?_⟩⟩⟩
  intro B mb
  change (((ProbabilityTheory.cond W A).map path) B).toReal = W.real (A ∩ path ⁻¹' B) / W.real A
  rw [Measure.map_apply pm mb,cond_apply' (pm mb) W]
  simp only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..

#print axioms physical_path_observation
end KiwiLean.R033
