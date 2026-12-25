import KiwiLean.R033.ReverseGaussianChain
import KiwiLean.R033.ReversePrefixDecay

/-! Standard Gaussian proposals sampled independently on the descending
dyadic frequency slabs. The proposal law is independent of the original
window length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem reverseClock_step (s : ℝ) (i : ℕ) : reverseClock s (i+1) < reverseClock s i := by
  unfold reverseClock
  push_cast
  linarith only [log_pos (by norm_num : (1:ℝ) < 2)]

def reverseBlock (F : FBM.{0} (1/2)) (s : ℝ) (i : ℕ) :
    PathLaw (windowKernel (exp (reverseClock s (i+1))) (exp (reverseClock s i))) :=
  brownianWindow F (exp_pos _) (exp_lt_exp.mpr (reverseClock_step s i))

def reverseProposals (F : FBM.{0} (1/2)) (s : ℝ) (m : ℕ) : Measure (ReverseHead m) :=
  reverseChain (d := fun i => exp (reverseClock s i)) (reverseBlock F s) m

instance (F : FBM.{0} (1/2)) (s : ℝ) (m : ℕ) : IsProbabilityMeasure (reverseProposals F s m) :=
  by unfold reverseProposals; infer_instance

theorem reverseProposals_standard (F : FBM.{0} (1/2)) (s : ℝ) :
    StandardReversePrefix (reverseProposals F s) s s := by
  intro m hm
  obtain ⟨L,T,p,read⟩ := reverse_chain_law (d := fun i => exp (reverseClock s i))
    (reverseBlock F s) hm
  have eq (t : ℝ) : @reversePrefixRead m t = L.X t ∘ T := funext (fun w => (read w t).symm)
  constructor
  · constructor
    intro I
    let V := fun w : L.Ω => I.restrict (fun t => L.X t w)
    have mv : Measurable V := Measurable.of_eval (fun _ => L.meas _)
    have e : (fun w : ReverseHead m => I.restrict (fun t => reversePrefixRead t w)) = V ∘ T :=
      funext fun w => funext fun t => (read w t.val).symm
    rw [e]
    refine ⟨(mv.comp p.measurable).aemeasurable,?_⟩
    rw [← Measure.map_map mv p.measurable]
    rw [show (reverseProposals F s m).map T = L.μ from p.map_eq]
    exact (L.gaussian.hasGaussianLaw I).isGaussian_map
  constructor
  · intro t
    rw [eq]
    exact (p.hasLaw.integral_comp (L.meas t).aestronglyMeasurable).trans (L.mean _)
  · intro t u
    rw [eq,eq]
    refine (p.hasLaw.covariance_comp (L.meas t).aemeasurable
      (L.meas u).aemeasurable).trans ((L.covar ..).trans ?_)
    rw [show reverseClock s 0 = s by simp [reverseClock]]

#print axioms reverseProposals_standard
end KiwiLean.R033
