import KiwiLean.R033.ReverseProposals
import KiwiLean.R033.PhysicalReverseHistory

/-! Translating the observation clock gives an exact, scale-free law
for each complete row, while retaining the original Brownian samples. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem actualStart_strictMono : StrictMono actualStart := by
  apply strictMono_nat_of_lt_succ
  intro i
  have pos := actualStart_pos i
  rw [actualStart,actualStart,pow_succ]
  unfold actualStart at pos
  linarith only [pos]

theorem cutClock_strictMono : StrictMono cutClock :=
  fun i _ h => log_lt_log (actualStart_pos i) (actualStart_strictMono h)

theorem translated_windowKernel (a b c t u : ℝ) :
    windowKernel a b (t+c) (u+c) = windowKernel (a*exp (-c)) (b*exp (-c)) t u := by
  have trans : decay (t+c) (u+c) = decay t u * exp (-c) := by
    unfold decay
    rw [add_mul,←exp_add,←exp_add,neg_add,neg_add]
  rw [windowKernel,windowKernel,trans,stationary,stationary,add_sub_add_right_eq_sub]
  congr 3 <;> ring

theorem translated_actualStart (s : ℝ) {j K : ℕ} (hj : j ≤ K) :
    actualStart (K-j) * exp (-(cutClock K-s)) = exp (reverseClock s j) := by
  rw [← exp_log (actualStart_pos _),←exp_add]
  congr 1
  change cutClock (K-j) + _ = _
  linarith only [reverseClock_translate s hj]

def reversePhysicalBlock (F : FBM.{0} (1/2)) (s : ℝ) {K j : ℕ} (hj : j < K) :
    PathLaw (windowKernel (exp (reverseClock s (j+1))) (exp (reverseClock s j))) :=
  let ab : actualStart (K-(j+1)) < actualStart (K-j) := actualStart_strictMono (by omega)
  let L := brownianWindow F (actualStart_pos _) ab
  let c := cutClock K-s
  { Ω := L.Ω
    μ := L.μ
    X := fun t => L.X (t+c)
    meas := fun _ => L.meas _
    cont := fun w => (L.cont w).comp (continuous_id.add continuous_const)
    gaussian := L.gaussian.comp_right (fun t => t+c)
    mean := fun _ => L.mean _
    covar := by
      intro t u
      rw [L.covar,translated_windowKernel]
      unfold c
      rw [translated_actualStart s hj,translated_actualStart s hj.le] }

theorem reversePhysicalBlock_law (F : FBM.{0} (1/2)) (s : ℝ) {K j : ℕ} (hj : j < K) :
    MeasurePreserving (reversePhysicalBlock F s hj).path F.μ (reverseBlock F s j).rowMeasure :=
  ⟨(reversePhysicalBlock F s hj).path_meas,(reversePhysicalBlock F s hj).path_law_unique _⟩

#print axioms reversePhysicalBlock_law
end KiwiLean.R033
