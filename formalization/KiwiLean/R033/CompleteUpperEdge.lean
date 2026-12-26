import KiwiLean.R033.IndependentWindows
import KiwiLean.R033.ExteriorOU
import KiwiLean.R033.ScaledWindowBarrier

/-! Completing a finite frequency window by an independent upper tail
restores the stationary covariance, up to a positive deterministic factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

def upperEdgeLaw (G : PathLaw stationary) (b : ℝ) :
    PathLaw (fun s t => edge s b * edge t b * stationary s t) where
  Ω := G.Ω
  μ := G.μ
  X := fun t z => edge t b * G.X t z
  meas := fun t => (G.meas t).const_mul _
  cont := fun z => (show Continuous (fun t => edge t b) by unfold edge; fun_prop).mul (G.cont z)
  gaussian := G.gaussian.smul (fun t => edge t b)
  mean := fun t => by rw [integral_const_mul,G.mean,mul_zero]
  covar := fun s t => by
    rw [covariance_const_mul_left,covariance_const_mul_right,G.covar]
    ring

theorem completed_window_orthant (G : PathLaw stationary) {a b : ℝ}
    (Q : PathLaw (windowKernel a b)) {ι : Type} [Fintype ι] (t : ι → ℝ) :
    Orthant (fun z i => Q.X (t i) z.1 + edge (t i) b * G.X (t i) z.2)
      (Q.μ.prod G.μ) 0 ≤ Orthant (fun z i => G.X (t i) z) G.μ 0 := by
  let R := upperEdgeLaw G b
  let f := fun z i => combinedSample Q R z (t i)
  let g := fun z i => edge (t i) a * G.X (t i) z
  have eq (i j : ι) : windowKernel a b (t i) (t j) +
      edge (t i) b * edge (t j) b * stationary (t i) (t j) =
      edge (t i) a * edge (t j) a * stationary (t i) (t j) := by
    rw [window_factors]
    ring
  have mf : Measurable f := Measurable.of_eval fun i =>
    ((Q.meas (t i)).comp measurable_fst).add ((R.meas (t i)).comp measurable_snd)
  have mg : Measurable g := Measurable.of_eval fun i => (G.meas (t i)).const_mul _
  have bound : Orthant f (Q.μ.prod R.μ) 0 ≤ Orthant g G.μ 0 := by
    rw [orthant_law mf.aemeasurable,orthant_law mg.aemeasurable]
    exact slepian_barrier (combined_grid Q R t) (G.scaled (fun s => edge s a) t)
      (fun i => eq i i) (fun i j => (eq i j).le) 0
  apply bound.trans
  refine measureReal_mono ?_ (measure_ne_top G.μ _)
  intro z hz i
  exact nonpos_of_mul_nonpos_right (hz i) (edge_pos _ _)

theorem completed_window_countable (G : PathLaw stationary) {a b : ℝ}
    (Q : PathLaw (windowKernel a b)) {ι : Type} [Countable ι] (t : ι → ℝ) :
    (Q.μ.prod G.μ).real {z | ∀ i, Q.X (t i) z.1 + edge (t i) b * G.X (t i) z.2 ≤ 0}
      ≤ G.μ.real {z | ∀ i, G.X (t i) z ≤ 0} := by
  apply le_of_tendsto_of_tendsto
    (finite_test_limit (μ:=Q.μ.prod G.μ) (fun i => ((Q.meas (t i)).comp measurable_fst).add
      (((G.meas (t i)).comp measurable_snd).const_mul (edge (t i) b))) (fun _ => 0))
    (finite_test_limit (μ:=G.μ) (fun i => G.meas (t i)) (fun _ => 0))
  exact Eventually.of_forall fun s => completed_window_orthant G Q (fun i : s => t i)

#print axioms completed_window_countable
end KiwiLean.R033
