import KiwiLean.R033.PhysicalShiftedSpliceZones
import KiwiLean.R033.SpliceWordCylinder
import KiwiLean.R033.PhysicalSpliceMass
import KiwiLean.R033.SecondPhysicalEvent

/-! A centered even word also works after a fixed negative shift upon
shrinking the collar. The two fresh samples use the same iid law as
the retained coefficients. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem drift_splice_word {L : ℕ} {a : ℕ → ℝ} {μ κ δ D : ℝ} (mp : 0 < μ)
    (w : a ∈ spliceWord L κ δ D) :
    (fun j => a j-μ) ∈ spliceWord L (κ/2) (min δ (κ/2/μ)) (D+μ) := by
  constructor
  · intro x hx
    have old := w.1 x (hx.trans (add_le_add_right (min_le_left ..) _))
    have low : -(κ/2/μ) ≤ 1+x := by
      linarith only [(abs_le.mp hx).1,min_le_right δ (κ/2/μ)]
    have hi : -(κ/2) ≤ μ*(1+x) := by
      rw [←neg_div] at low
      rw [mul_comm]
      exact (div_le_iff₀ mp).mp low
    rw [shift_eval_sub,even_geometric_mass]
    linarith only [old,mul_le_mul_of_nonneg_right hi (evenMass_nonneg L x)]
  intro j hj
  exact (abs_sub _ _).trans (add_le_add (w.2 j hj) (abs_of_pos mp).le)

theorem second_resample (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (n H : ℕ) (μ : ℝ) (A B E : Set (Fin 3 → DyadicWorld F))
    (works : ∀ a ∈ A, ∀ b ∈ B, ∀ u ∈ E,
      threePiece n H (physicalDriftWord F n μ a) (physicalDriftWord F n μ b)
        (physicalDriftWord F n μ u) ∈ negativeDegree n) :
    let V := Measure.pi (fun _ : Fin 3 => W)
    V.real A * V.real B * V.real E ≤ V.real (physicalDriftWord F n μ ⁻¹' negativeDegree n) := by
  intro V
  let T := fun (x : Fin (n+1) → ℝ) (j : Fin (n+1)) => x j-μ
  let S := T ⁻¹' finiteNegativeDegree n
  let P := seqPrefix (n+1) ∘ physicalTerminalWord F n
  have law := physical_terminal_word_law F ν W raw n
  have ms : MeasurableSet S := (finiteNegativeDegree_meas n).preimage
    (by unfold T; fun_prop)
  have eq : physicalDriftWord F n μ ⁻¹' negativeDegree n = P ⁻¹' S := by
    ext z
    exact (finiteNegativeDegree_iff n (physicalDriftWord F n μ z)).symm
  rw [eq,measureReal_def (μ:=V) (s:=P ⁻¹' S),law.measure_preimage ms.nullMeasurableSet]
  apply resample_two_ends_lower V ν n H P law A B E S ms
  intro z ha hb hu
  let w := threePiece n H (physicalDriftWord F n μ (z 0)) (physicalDriftWord F n μ (z 1))
    (physicalDriftWord F n μ (z 2))
  have read : T (resampledEnds n H P z) = seqPrefix (n+1) w := by
    funext j
    simp only [T,w,P,resampledEnds,finiteEndSite,endSite,seqPrefix,physicalDriftWord,
      Function.comp_apply,threePiece]
    split_ifs <;>rfl
  change T (resampledEnds n H P z) ∈ finiteNegativeDegree n
  rw [read,finiteNegativeDegree_iff]
  exact works _ ha _ hb _ hu

#print axioms drift_splice_word
#print axioms second_resample
end KiwiLean.R033
