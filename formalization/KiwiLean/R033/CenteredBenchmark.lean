import KiwiLean.R033.InitialMarkConvergence
import KiwiLean.R033.CenteredReferenceRatio
import KiwiLean.R033.ReverseGaussianLaw
import KiwiLean.R033.ReflectedCentered

/-! A single Gaussian reference sequence for all centered coefficient distributions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

def centeredWindow (F : FBM.{0} (1/2)) (n : ℕ) : PathLaw (windowKernel 2 (terminalScale n)) :=
  clipBrownWindow F (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))

def centeredBenchmark (F : FBM.{0} (1/2)) (n : ℕ) :=
  let Q := centeredWindow F n
  Q.μ.real (below Q.X (escapeWindow (terminalCut n)) (fun _ => 0)) ^ 4

theorem PathLaw.zero_below_unique {K : ℝ → ℝ → ℝ} (P Q : PathLaw K) (S : Set ℝ) :
    P.μ.real (below P.X S (fun _ => 0)) = Q.μ.real (below Q.X S (fun _ => 0)) := by
  let E := {w : C(ℝ,ℝ) | ∀ t ∈ S, w t ≤ 0}
  have me : MeasurableSet E := by
    apply IsClosed.measurableSet
    simp only [E,ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_const
  have eq := congrArg (fun μ : Measure C(ℝ,ℝ) => μ E) (P.path_law_unique Q)
  simp only [Measure.map_apply P.path_meas me,Measure.map_apply Q.path_meas me] at eq
  exact congrArg ENNReal.toReal eq

theorem centeredBenchmark_eq (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (n : ℕ) (η : ℝ) :
    (Measure.pi (fun _ : Fin 3 => W)).real (symmetricFourEvent F (terminalCut n) 0 η) =
      centeredBenchmark F n := by
  obtain ⟨Q,law⟩ := physical_common_wall_law F W ind noise (terminalCut n)
  have wall := (law _ (escapeWindow_nonempty (terminalCut n)) (fun _ => 0) continuous_const).2
  rw [centeredBenchmark,←Q.zero_below_unique (centeredWindow F n)]
  unfold symmetricFourEvent
  simp only [zero_mul]
  exact wall

#print axioms centeredBenchmark_eq
end KiwiLean.R033
