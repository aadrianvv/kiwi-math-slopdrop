import KiwiLean.R007.BlockInversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! An explicit local upper bound for every integer mass of the terminal
geometric wing. In a block with failure probabilities uniformly bounded
below, this is O(length ^ (-3/2)), uniformly in the target and the
starting index. No Gaussian local limit or bridge assumption is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Finset Set
open KiwiLean.R404 (latticePhase angleMeasure)

private theorem angular_envelope (A L θ:ℝ) :
    Real.exp (-A*min 1 ((L*|θ/2|)^2)) ≤
      Real.exp (-(A*L^2/4)*θ^2)+Real.exp (-A) := by
  rcases le_total 1 ((L*|θ/2|)^2) with H|H
  · rw [min_eq_left H,mul_one]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [min_eq_right H,show -A*((L*|θ/2|)^2) = -(A*L^2/4)*θ^2 by
          rw [mul_pow,sq_abs]; ring]
    exact le_add_of_nonneg_right (Real.exp_pos _).le

/-- Scalar integration of the two-scale angular estimate. -/
theorem atom_of_angular_bound (μ:Measure ℕ) [IsFiniteMeasure μ] {A L:ℝ}
    (hA:0<A) (hL:0<L)
    (H:∀ θ,|θ|≤Real.pi → ‖∫ k, latticePhase θ k ∂μ‖ ≤
      Real.exp (-A*min 1 ((L*|θ/2|)^2))) (n:ℕ) :
    (2*Real.pi)*μ.real {n} ≤ Real.sqrt (Real.pi/(A*L^2/4))+
      2*Real.pi*Real.exp (-A) := by
  have B : 0 < A*L^2/4 := by positivity
  let g := fun θ:ℝ => Real.exp (-(A*L^2/4)*θ^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq B
  have hg' : Integrable g angleMeasure := hg.restrict
  have hc : Integrable (fun _:ℝ=>Real.exp (-A)) angleMeasure :=
    (continuous_const.intervalIntegrable (-Real.pi) Real.pi).1
  have hdom : ∀ᵐ θ∂angleMeasure, ‖∫ k, latticePhase θ k ∂μ‖ ≤ g θ+Real.exp (-A) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro θ hθ
    exact (H θ (abs_le.mpr ⟨le_of_lt hθ.1,hθ.2⟩)).trans (angular_envelope A L θ)
  have glob : (∫ θ,g θ ∂angleMeasure) ≤ Real.sqrt (Real.pi/(A*L^2/4)) := by
    calc
      _ ≤ ∫ θ,g θ := setIntegral_le_integral hg (Filter.Eventually.of_forall fun θ=>(Real.exp_pos _).le)
      _ = _ := integral_gaussian _
  have const : (∫ _:ℝ,Real.exp (-A) ∂angleMeasure) = 2*Real.pi*Real.exp (-A) := by
    have hπ : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    have E : angleMeasure.real Set.univ = 2*Real.pi := by
      unfold angleMeasure
      rw [measureReal_def,Measure.restrict_apply_univ,←measureReal_def,Real.volume_real_Ioc_of_le hπ]
      ring
    rw [integral_const,E,smul_eq_mul]
  calc
    _ ≤ _ := atom_le_fourier_integral μ n
    _ ≤ ∫ θ,g θ+Real.exp (-A) ∂angleMeasure := integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _=>norm_nonneg _) (hg'.add hc) hdom
    _ ≤ _ := by rw [integral_add hg' hc,const]; linarith

theorem block_point_probability (N b:ℕ) (hN:1≤N) (p:Fin (2*N)→unitInterval)
    (hp:∀i,p i≠0) (r₀:ℝ) (hr:0<r₀) (hfloor:∀i,r₀≤1-(p i:ℝ)) (n:ℕ) :
    (2*Real.pi) * (chargeLaw b p).real {n} ≤
      Real.sqrt (Real.pi/((r₀*(N:ℝ)/32)*(N:ℝ)^2/4))+
      2*Real.pi * Real.exp (-(r₀*(N:ℝ)/32)) := by
  have nn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  apply atom_of_angular_bound (chargeLaw b p) (by positivity) nn _ n
  intro θ hθ
  rw [chargeLaw_char]
  have hny : |θ/2| ≤ Real.pi/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have B := block_characteristic_bound N b hN p hp r₀ hr.le hfloor (θ/2) hny
  convert B using 2; ring

#print axioms atom_of_angular_bound
#print axioms block_point_probability
end KiwiLean.R007.BlockFourier
