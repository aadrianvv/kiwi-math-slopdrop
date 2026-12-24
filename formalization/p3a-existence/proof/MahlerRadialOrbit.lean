import MahlerGeometricBound
import Mathlib.Analysis.Complex.Exponential

namespace KiwiLean.P3a
open Filter

noncomputable def mahlerRadialOrbit (β : ℕ) (ζ : ℂ) (n : ℕ) : ℂ :=
  ζ * (Real.exp (-((β:ℝ)⁻¹)^n) : ℂ)

theorem mahlerRadialOrbit_tendsto {β : ℕ} (hβ : 1 < β) (ζ : ℂ) :
    Tendsto (mahlerRadialOrbit β ζ) atTop (nhds ζ) := by
  have hb : 1 < (β : ℝ) := by exact_mod_cast hβ
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (β:ℝ)⁻¹ by positivity)
    (inv_lt_one_of_one_lt₀ hb)).neg
  have he := Real.continuous_exp.continuousAt.tendsto.comp h
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp he
  have hζ : Tendsto (fun _ : ℕ => ζ) atTop (nhds ζ) := tendsto_const_nhds
  unfold mahlerRadialOrbit
  simpa using hζ.mul hc

theorem mahlerRadialOrbit_pow {β : ℕ} {ζ : ℂ} (hβ : 0 < β) (hζ : ζ^β = ζ) (n : ℕ) :
    (mahlerRadialOrbit β ζ (n+1))^β = mahlerRadialOrbit β ζ n := by
  have hb : (β : ℝ) ≠ 0 := by exact_mod_cast hβ.ne'
  unfold mahlerRadialOrbit
  rw [mul_pow,hζ,←Complex.ofReal_pow,←Real.exp_nat_mul]
  congr 3
  rw [pow_succ]
  field_simp

theorem mahlerRadialOrbit_gap {β : ℕ} (hβ : 1 < β) {ζ : ℂ} (hζ : ‖ζ‖=1) (n : ℕ) :
    ‖mahlerRadialOrbit β ζ n‖ < 1 ∧ ((β : ℝ)⁻¹)^n/2 ≤ 1-‖mahlerRadialOrbit β ζ n‖ := by
  have hb : 1 < (β : ℝ) := by exact_mod_cast hβ
  let t := ((β : ℝ)⁻¹)^n
  have ht0 : 0 < t := pow_pos (by positivity) _
  have ht1 : t ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb.le)
  have he : ‖mahlerRadialOrbit β ζ n‖ = Real.exp (-t) := by
    rw [mahlerRadialOrbit,norm_mul,hζ,one_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  rw [he]
  refine ⟨Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0),?_⟩
  have hm := Real.add_one_le_exp t
  have hx : Real.exp (-t) ≤ (1+t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) (by linarith)
  have Hy : (1+t)⁻¹ ≤ 1-t/2 := by
    rw [inv_eq_one_div,div_le_iff₀ (by positivity : 0 < 1+t)]
    nlinarith [mul_nonneg ht0.le (sub_nonneg.mpr ht1)]
  linarith

#print axioms mahlerRadialOrbit_tendsto
#print axioms mahlerRadialOrbit_pow
#print axioms mahlerRadialOrbit_gap
end KiwiLean.P3a
