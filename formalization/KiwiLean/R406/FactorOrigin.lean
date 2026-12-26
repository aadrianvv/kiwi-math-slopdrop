import KiwiLean.R406.Phase
import KiwiLean.R406.FactorProduct

/-! The positive root of the pentagon equation at the origin is incompatible with a positive-zero product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

omit P in
theorem origin_roots : g 0 = ((-1 + Real.sqrt 5 : ℝ):ℂ)/2 ∨
    g 0 = ((-1 - Real.sqrt 5 : ℝ):ℂ)/2 := by
  simp only [←sub_eq_zero (a := g 0),←mul_eq_zero]
  push_cast
  have s : (Real.sqrt 5:ℂ)^2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  linear_combination h.at_zero - s/4

theorem reflect (z : ℂ) : g (conj z) = conj (g z) := by
  have e : g 0 = conj (g 0) := by
    have tt : conj (2:ℂ) = 2 := by rw [←one_add_one_eq_two,map_add,map_one]
    rcases origin_roots h with a|a <;> rw [a,map_div₀,tt,Complex.conj_ofReal]
  have a : HasProd (fun i => 1 - conj z / (E i:ℂ)) (conj (g z) / g 0) := by
    simpa [Function.comp_def,←e] using (P.prod z).map (starRingEnd ℂ) Complex.continuous_conj
  exact (div_left_inj' h.nonzero).mp ((P.prod _).unique a)

theorem real_upper (t : ℝ) : (g t).re ≤ 1 := by
  have a := h (t:ℂ)
  have e := P.reflect h (ω * (t:ℂ))
  rw [map_mul,Complex.conj_ofReal] at e
  rw [e,Complex.mul_conj] at a
  have b : 0 ≤ (1 - g t).re := by
    rw [←a, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  simpa using b

omit h in
theorem neg_three : 3 ≤ (g (↑(-(2 * E 0))) / g 0).re := by
  let z : ℂ := ↑(-(2 * E 0))
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp
    (show Tendsto (fun s : Finset ℕ => ∏ i ∈ s, (1 - z / (E i:ℂ))) atTop _ from P.prod z))
  filter_upwards [eventually_ge_atTop ({0}:Finset ℕ)] with s hs
  let F := fun i => 1 + (2 * E 0) / E i
  have eq : ∀ i, 1 - z / (E i:ℂ) = (F i:ℂ) := by
    intro i
    simp [F,z,neg_div]
  simp only [Function.comp_apply,eq,← Complex.ofReal_prod,Complex.ofReal_re]
  have p := P.pos 0
  have one : ∀ i, 1 ≤ F i := fun i => le_add_of_nonneg_right
    (div_nonneg (by positivity) (P.pos i).le)
  calc
    (3:ℝ) = ∏ i ∈ ({0} : Finset ℕ), F i := by
      rw [Finset.prod_singleton]; unfold F; field_simp; ring
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀ hs
      (fun i _ => zero_le_one.trans (one i)) (fun i _ _ => one i)

theorem origin_value : g 0 = ↑(-(1 + Real.sqrt 5)/2 : ℝ) := by
  rcases origin_roots h with a|a
  · have bd := P.neg_three
    have le := P.real_upper h (-(2 * E 0))
    let c := (-1 + Real.sqrt 5)/2
    have e : g 0 = (c:ℂ) := by rw [a]; simp [c]
    have cp : 1/2 < c := by
      unfold c
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
    rw [e, Complex.div_ofReal_re] at bd
    linarith [(le_div_iff₀ (by linarith : 0 < c)).mp bd]
  · rw [a]
    push_cast
    ring

end PositiveProduct
end KiwiLean.R406
