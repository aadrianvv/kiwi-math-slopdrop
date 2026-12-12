import SmoothFourierMomentBounds
import SUnitMomentEnvelope
import Mathlib.Topology.Algebra.Order.Floor

namespace KiwiLean.P3a
open MeasureTheory AddCircle Filter
open scoped BigOperators Topology

theorem factorial_moment_barrier (c C : ℝ) (hc : 0<c) (_hC : 0≤C) :
    ∃ k : ℕ, 3*(C+1)^(2*(k+2)) < ((k+2).factorial:ℝ)*c^(k+2) := by
  let A := (C+1)^2/c
  have H := (FloorSemiring.tendsto_pow_div_factorial_atTop A).eventually_lt_const
    (by norm_num : (0:ℝ)<1/3)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp H
  let k := N
  refine ⟨k,?_⟩
  have Hp := hN (k+2) (by omega)
  have H' := (div_lt_iff₀ (by positivity : 0<((k+2).factorial:ℝ))).mp Hp
  dsimp only [A] at H'
  rw [div_pow,←pow_mul] at H'
  have H'' := (div_lt_iff₀ (pow_pos hc (k+2))).mp H'
  nlinarith only [H'']

theorem smoothMomentErrorConstant_nonneg (S : Finset ℕ) (M : ℝ) (q : ℕ) (hM : 0≤M) :
    0≤smoothMomentErrorConstant S M q := by
  unfold smoothMomentErrorConstant partitionMomentConstant smoothMomentK
  exact Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))

theorem small_error_parameter (X Y : ℝ) (hX : 0≤X) (hY : 0≤Y) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ δ*X≤1 ∧ δ*Y≤1 := by
  refine ⟨1/(X+Y+1),by positivity,?_ ,?_ ,?_⟩
  · rw [div_le_one (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    linarith
  · rw [div_mul_eq_mul_div,one_mul,div_le_one (by positivity)]
    linarith

theorem high_moments_contradict_bounded_approximation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (Y Z : α→ℝ) (C U : ℝ) (m : ℕ)
    (hC : 0≤C) (hU : 0≤U) (hY : ∀ᵐ x ∂μ, |Y x|≤C)
    (hZ₁ : Integrable (fun x => |Z x|^m) μ)
    (hZ₂ : MemLp (fun x => |Z x|^m) 2 μ) (hDiff : MemLp (fun x => |Z x-Y x|) 2 μ)
    (hupper : (∫ x, |Z x|^(2*m) ∂μ)≤U)
    (hdiff : (∫ x, |Z x-Y x|^2 ∂μ)≤1/(U+1))
    (hlower : (C+1)^m+1 < ∫ x, |Z x|^m ∂μ) : False := by
  have H := moment_envelope_probability μ Y Z C m hC hY hZ₁ hZ₂ hDiff
  have h₀ : (0:ℝ)≤∫ x, |Z x-Y x|^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have Hd : Real.sqrt U * Real.sqrt (1/(U+1)) ≤ 1 := by
    rw [←Real.sqrt_mul hU]
    apply Real.sqrt_le_iff.mpr
    norm_num
    rw [←div_eq_mul_inv,div_le_one (by positivity)]
    linarith
  have Hu := mul_le_mul (Real.sqrt_le_sqrt hupper) (Real.sqrt_le_sqrt hdiff)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact (not_lt_of_ge (H.trans (add_le_add_right (Hu.trans Hd) _))) hlower

#print axioms high_moments_contradict_bounded_approximation
end KiwiLean.P3a
