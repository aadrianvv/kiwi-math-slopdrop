import KiwiLean.R404.ReservoirRecords
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! # Exact-mean lattice inversion for independent integer reservoirs -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory Complex
open scoped ENNReal BigOperators

namespace KiwiLean.R404

variable {ι : Type*} [Fintype ι] (ν : ι → Measure ℕ)
  [∀ i, IsProbabilityMeasure (ν i)]

def reservoirVolume (x : ι → ℕ) : ℕ := ∑ i,x i

def reservoirProductMass (n : ℕ) : ℝ :=
  (Measure.pi ν).real {x | reservoirVolume x = n}

def centeredPhaseMean (μ : Measure ℕ) (θ c : ℝ) : ℂ :=
  ∫ n, Complex.exp ((θ:ℂ)*(((n:ℂ)-(c:ℂ))*I)) ∂μ

theorem centeredPhaseMean_eq (μ : Measure ℕ) (θ c : ℝ) :
    centeredPhaseMean μ θ c =
      Complex.exp ((θ:ℂ)*((-(c:ℂ))*I)) * ∫ n, latticePhase θ n ∂μ := by
  rw [← integral_const_mul]
  unfold centeredPhaseMean
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro n
  simp only [latticePhase]
  rw [← Complex.exp_add]
  congr 1
  ring

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem reservoirProductMass_eq_shell :
    reservoirProductMass ν =
      measuredShellMass (Measure.pi ν) univ (fun x => (reservoirVolume x:ℕ∞)) := by
  funext n
  unfold reservoirProductMass measuredShellMass shellFiber
  simp only [Set.univ_inter,ENat.natCast_inj]

theorem reservoirProduct_characteristic (θ : ℝ) :
    shellCharacteristic (reservoirProductMass ν) θ =
      ∏ i, ∫ n, latticePhase θ n ∂ν i := by
  classical
  let V (x : ι → ℕ) : ℕ∞ := (reservoirVolume x : ℕ∞)
  have hV : Measurable V := measurable_of_countable _
  rw [reservoirProductMass_eq_shell, measuredShellCharacteristic_eq MeasurableSet.univ hV]
  have hall : finiteShell (univ : Set (ι → ℕ)) V = univ := by
    ext x
    simp [finiteShell,V]
  rw [hall,setIntegral_univ]
  have hphase (x : ι → ℕ) : latticePhase θ (V x).toNat = ∏ i, latticePhase θ (x i) := by
    simp only [V,ENat.toNat_natCast,reservoirVolume,latticePhase_sum]
  simp_rw [hphase]
  exact integral_fintype_prod_eq_prod _

theorem reservoirProduct_inversion_at_mean (c : ι → ℝ) (n : ℕ)
    (hmean : ∑ i,c i = (n:ℝ)) :
    (reservoirProductMass ν n : ℂ) =
      (∫ θ, ∏ i, centeredPhaseMean (ν i) θ (c i) ∂angleMeasure) / ((2*Real.pi:ℝ):ℂ) := by
  have hn : Summable (fun n => |reservoirProductMass ν n|) := by
    rw [reservoirProductMass_eq_shell]
    simpa only [abs_of_nonneg (measuredShellMass_nonneg _ _ _ _)] using
      measuredShellMass_summable (μ := Measure.pi ν) (S := univ)
        MeasurableSet.univ (measurable_of_countable (fun x : ι → ℕ => (reservoirVolume x : ℕ∞)))
  rw [lattice_inversion hn n]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro θ
  dsimp only
  rw [reservoirProduct_characteristic, Finset.prod_congr rfl (fun i _ =>
    centeredPhaseMean_eq (ν i) θ (c i)), Finset.prod_mul_distrib, mul_comm, ← Complex.exp_sum]
  unfold latticePhase
  congr 2
  rw [← Finset.mul_sum]
  have e : (∑ i, (-(c i:ℂ))*I) = -((n:ℂ)*I) := by
    simp only [neg_mul,Finset.sum_neg_distrib,← Finset.sum_mul]
    congr 2
    exact_mod_cast hmean
  rw [e]
  push_cast
  ring

/-- The enlarged Fourier interval after standardization. The factor
`s` is the lattice spacing conversion times the standard deviation. -/
theorem reservoirProduct_inversion_scaled (c : ι → ℝ) (n : ℕ)
    (hmean : ∑ i,c i = (n:ℝ)) {s : ℝ} (hs : 0 < s) :
    (s:ℂ) * (reservoirProductMass ν n:ℂ) =
      (∫ z in (-Real.pi*s)..(Real.pi*s),
        ∏ i, centeredPhaseMean (ν i) (z/s) (c i)) / ((2*Real.pi:ℝ):ℂ) := by
  let F (θ : ℝ) := ∏ i, centeredPhaseMean (ν i) θ (c i)
  have he := reservoirProduct_inversion_at_mean ν c n hmean
  change (reservoirProductMass ν n:ℂ) = (∫ θ, F θ ∂angleMeasure) / _ at he
  rw [angleMeasure, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
    -Real.pi ≤ Real.pi)] at he
  have rescale : (∫ z in (-Real.pi*s)..(Real.pi*s), F (z/s)) =
      (s:ℂ) * ∫ z in (-Real.pi)..Real.pi, F z := by
    rw [intervalIntegral.integral_comp_div F hs.ne', Complex.real_smul,
      mul_div_cancel_right₀ _ hs.ne', mul_div_cancel_right₀ _ hs.ne']
  change _ = (∫ z in (-Real.pi*s)..(Real.pi*s), F (z/s)) / _
  rw [he,rescale,mul_div_assoc]

#print axioms reservoirProduct_characteristic
#print axioms reservoirProduct_inversion_at_mean
#print axioms reservoirProduct_inversion_scaled

end KiwiLean.R404
