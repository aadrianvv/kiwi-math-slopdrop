import KiwiLean.R007.BlockProduct
import KiwiLean.R404.LatticeInversion
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
/-! Fourier inversion specialized to actual probabilities on the integer lattice.
This reuses the already-formalized lattice inversion from the percolation
project, not its probabilistic assumptions. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal
open KiwiLean.R404 (latticePhase shellCharacteristic angleMeasure lattice_inversion norm_latticePhase)

instance {d:ℕ} (p:Fin d→unitInterval) : IsProbabilityMeasure (blockLaw p) := by
  unfold blockLaw; infer_instance

def chargeLaw {d:ℕ} (b:ℕ) (p:Fin d→unitInterval) : Measure ℕ :=
  (blockLaw p).map (blockCharge b)

instance {d:ℕ} (b:ℕ) (p:Fin d→unitInterval) : IsProbabilityMeasure (chargeLaw b p) := by
  constructor
  rw [chargeLaw,Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  simp

private lemma atom_summable (μ:Measure ℕ) [IsFiniteMeasure μ] :
    Summable (fun n:ℕ => |μ.real {n}|) := by
  simp only [abs_of_nonneg measureReal_nonneg]
  apply ENNReal.summable_toReal
  have H := tsum_meas_le_meas_iUnion_of_disjoint μ
    (As := fun n:ℕ=>({n}:Set ℕ)) (fun n=>measurableSet_singleton n)
    (fun i j h=> by simpa using h)
  exact ne_of_lt (H.trans_lt (measure_lt_top _ _))

theorem characteristic_eq_integral (μ:Measure ℕ) [IsFiniteMeasure μ] (θ:ℝ) :
    shellCharacteristic (fun n=>μ.real {n}) θ = ∫ n, latticePhase θ n ∂μ := by
  have hf : Integrable (latticePhase θ) μ :=
    (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun n=>by rw [norm_latticePhase]))
  rw [integral_countable hf]
  simp only [shellCharacteristic,latticePhase,Complex.real_smul]

theorem atom_le_fourier_integral (μ:Measure ℕ) [IsFiniteMeasure μ] (n:ℕ) :
    (2*Real.pi)*μ.real {n} ≤ ∫ θ, ‖∫ k, latticePhase θ k ∂μ‖ ∂angleMeasure := by
  let f := fun θ => shellCharacteristic (fun k=>μ.real {k}) θ*latticePhase (-θ) n
  have h := congrArg (fun z:ℂ=> ‖z‖) (lattice_inversion (atom_summable μ) n)
  change ‖((μ.real {n}:ℝ):ℂ)‖= ‖(∫ θ, f θ ∂angleMeasure)/((2*Real.pi:ℝ):ℂ)‖ at h
  have pi0 : 0<2*Real.pi := by positivity
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pi0.le] at h
  calc
    _ = ‖∫ θ, f θ ∂angleMeasure‖ := by
      have hh := (eq_div_iff pi0.ne').mp h; linarith
    _ ≤ ∫ θ, ‖f θ‖ ∂angleMeasure := norm_integral_le_integral_norm _
    _ = _ := by
      apply integral_congr_ae; apply Filter.Eventually.of_forall; intro θ
      simp only [f,norm_mul,norm_latticePhase,mul_one,characteristic_eq_integral]

theorem chargeLaw_char {d:ℕ} (b:ℕ) (p:Fin d→unitInterval) (θ:ℝ) :
    (∫ k, latticePhase θ k ∂chargeLaw b p) =
      ∫ x, phase (2*(θ/2)*(blockCharge b x:ℝ)) ∂blockLaw p := by
  unfold chargeLaw
  rw [integral_map (measurable_of_countable _).aemeasurable
       (measurable_of_countable _).aestronglyMeasurable]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro x
  simp only [latticePhase,phase]
  congr 1; push_cast; ring

#print axioms atom_le_fourier_integral
#print axioms chargeLaw_char
end KiwiLean.R007.BlockFourier
