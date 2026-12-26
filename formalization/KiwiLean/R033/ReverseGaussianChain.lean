import KiwiLean.R033.ReverseGaussianLaw
import KiwiLean.R033.IndependentWindows

/-! A finite descending chain of adjacent Gaussian windows on the
canonical continuous-path coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def PathLaw.canonical {K : ℝ → ℝ → ℝ} (L : PathLaw K) : PathLaw K where
  Ω := C(ℝ,ℝ)
  μ := L.μ.map L.path
  prob := (Measure.isProbabilityMeasure_map_iff L.path_meas.aemeasurable).mpr inferInstance
  X := fun t w => w t
  meas := ContinuousMap.measurable_eval
  cont := fun w => w.continuous
  gaussian := by
    constructor
    intro I
    have m : Measurable (fun (w : C(ℝ,ℝ)) => I.restrict (fun t => w t)) :=
      Measurable.of_eval (fun _ => ContinuousMap.measurable_eval _)
    refine ⟨m.aemeasurable,?_⟩
    rw [Measure.map_map m L.path_meas]
    exact (L.gaussian.hasGaussianLaw I).isGaussian_map
  mean := by
    intro t
    rw [integral_map L.path_meas.aemeasurable (ContinuousMap.measurable_eval t).aestronglyMeasurable]
    exact L.mean t
  covar := by
    intro t u
    rw [covariance_map (ContinuousMap.measurable_eval t).aestronglyMeasurable
      (ContinuousMap.measurable_eval u).aestronglyMeasurable L.path_meas.aemeasurable]
    exact L.covar t u

def PathLaw.rowMeasure {K : ℝ → ℝ → ℝ} (L : PathLaw K) : Measure C(ℝ,ℝ) :=
  L.μ.map L.path

instance {K : ℝ → ℝ → ℝ} (L : PathLaw K) : IsProbabilityMeasure L.rowMeasure :=
  L.canonical.prob

def reverseChain {d : ℕ → ℝ} (B : ∀ i, PathLaw (windowKernel (d (i+1)) (d i)))
    (m : ℕ) : Measure (ReverseHead m) :=
  Measure.pi (fun i : Fin m => (B i.val).rowMeasure)

instance {d : ℕ → ℝ} (B : ∀ i, PathLaw (windowKernel (d (i+1)) (d i))) (m : ℕ) :
    IsProbabilityMeasure (reverseChain B m) := by unfold reverseChain; infer_instance

theorem reverse_chain_law {d : ℕ → ℝ} (B : ∀ i, PathLaw (windowKernel (d (i+1)) (d i)))
    {m : ℕ} (hm : 0 < m) :
    ∃ Q : PathLaw (windowKernel (d m) (d 0)), ∃ T : ReverseHead m → Q.Ω,
      MeasurePreserving T (reverseChain B m) Q.μ ∧
        ∀ w t, Q.X t (T w) = reversePrefixRead t w := by
  induction m,hm using Nat.le_induction generalizing d with
  | base =>
    refine ⟨(B 0).canonical,fun w => w 0,measurePreserving_eval _ 0,?_⟩
    intro w t
    simp only [reversePrefixRead,Fin.sum_univ_one]
    rfl
  | succ m _ ih =>
    let d' : ℕ → ℝ := fun i => d (i+1)
    let B' : ∀ i, PathLaw (windowKernel (d' (i+1)) (d' i)) := fun i => B (i+1)
    obtain ⟨L,T,p,read⟩ := ih B'
    let R := (B 0).canonical
    let A := fun w : ReverseHead (m+1) => (w 0,fun j : Fin m => w j.succ)
    have split : MeasurePreserving A (reverseChain B (m+1))
        ((B 0).rowMeasure.prod (reverseChain B' m)) :=
      measurePreserving_piFinSuccAbove (fun i : Fin (m+1) => (B i.val).rowMeasure) 0
    refine ⟨independentWindow L R,fun w => (T (A w).2,(A w).1),
      Measure.measurePreserving_swap.comp (((MeasurePreserving.id _).prod p).comp split),?_⟩
    intro w t
    change L.X t (T (A w).2) + w 0 t = _
    rw [read,reversePrefixRead,reversePrefixRead,Fin.sum_univ_succ,add_comm]

#print axioms reverse_chain_law
end KiwiLean.R033
