import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite product error against the Gaussian characteristic function -/

noncomputable section
set_option autoImplicit false
open Finset
open scoped BigOperators

namespace KiwiLean.R404

theorem norm_prod_sub_prod_unit_le {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i)-(∏ i ∈ s, g i)‖ ≤ ∑ i ∈ s, ‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hTail : ‖∏ j ∈ s, g j‖ ≤ 1 := by
      rw [Complex.norm_prod]
      exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j hj => hg j (mem_insert_of_mem hj))
    have hI : ‖f i‖ ≤ 1 := hf i (mem_insert_self _ _)
    have hSub := ih (fun j hj => hf j (mem_insert_of_mem hj))
      (fun j hj => hg j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    rw [show f i*(∏ j ∈ s, f j)-g i*(∏ j ∈ s, g j) =
        (f i-g i)*(∏ j ∈ s, g j)+f i*((∏ j ∈ s, f j)-(∏ j ∈ s, g j)) by ring]
    refine (norm_add_le ..).trans ?_
    rw [Complex.norm_mul,Complex.norm_mul]
    exact add_le_add (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hTail (norm_nonneg _))
      (by simpa only [one_mul] using mul_le_mul hI hSub (norm_nonneg _) zero_le_one)

theorem gaussian_product_error {ι : Type*} (s : Finset ι) (f : ι → ℂ) (v err : ι → ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hv0 : ∀ i ∈ s, 0 ≤ v i) (hv1 : ∀ i ∈ s, v i ≤ 1)
    (hApprox : ∀ i ∈ s, ‖f i - ((1-v i : ℝ):ℂ)‖ ≤ err i) :
    ‖(∏ i ∈ s, f i) - (Real.exp (-(∑ i ∈ s, v i)):ℂ)‖ ≤
      ∑ i ∈ s, (err i+(v i)^2) := by
  let g (i : ι) : ℂ := (Real.exp (-v i):ℝ)
  have hg (i : ι) (hi : i ∈ s) : ‖g i‖ ≤ 1 := by
    dsimp [g]
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact neg_nonpos.mpr (hv0 i hi)
  have hh : (∏ i ∈ s, g i) = (Real.exp (-(∑ i ∈ s, v i)):ℂ) := by
    dsimp [g]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.sum_neg_distrib]
  rw [← hh]
  refine (norm_prod_sub_prod_unit_le s f g hf hg).trans (sum_le_sum fun i hi => ?_)
  rw [show f i - g i = (f i-((1-v i:ℝ):ℂ)) + (((1-v i:ℝ):ℂ)-g i) by ring]
  apply (norm_add_le ..).trans
  apply add_le_add (hApprox i hi)
  have H := Real.norm_exp_sub_one_sub_id_le (x := -v i) (by
    simpa [Real.norm_eq_abs,abs_of_nonneg (hv0 i hi)] using hv1 i hi)
  dsimp [g]
  rw [← Complex.ofReal_sub,Complex.norm_real,norm_sub_rev]
  convert H using 1
  · ring_nf
  · simp [Real.norm_eq_abs,abs_of_nonneg (hv0 i hi)]

open Filter
open scoped Topology

/-- Summable Taylor error and variance-square budget give the Gaussian limit
for the centered product, with arbitrarily varying finite arrays. -/
theorem gaussian_product_tendsto {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (f : ∀ n, ι n → ℂ) (v err : ∀ n, ι n → ℝ) (x : ℝ)
    (hf : ∀ n i, ‖f n i‖ ≤ 1) (hv0 : ∀ n i, 0 ≤ v n i)
    (hs : ∀ n, ∑ i, v n i = x)
    (hApprox : ∀ n i, ‖f n i-((1-v n i:ℝ):ℂ)‖ ≤ err n i)
    (hErr : Tendsto (fun n => ∑ i, err n i) atTop (𝓝 0))
    (hSq : Tendsto (fun n => ∑ i, (v n i)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∏ i, f n i) atTop (𝓝 (Real.exp (-x):ℂ)) := by
  classical
  have huge : ∀ᶠ n in atTop, ∀ i, v n i ≤ 1 := by
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hSq 1 zero_lt_one
    refine eventually_atTop.mpr ⟨N,fun n hn i => ?_⟩
    have H := hN n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)] at H
    have hi : (v n i)^2 ≤ ∑ j, (v n j)^2 :=
      single_le_sum (fun j _ => sq_nonneg (v n j)) (mem_univ i)
    nlinarith only [sq_nonneg (v n i-1), H, hi]
  have hErr' : Tendsto (fun n => ∑ i, (err n i+(v n i)^2)) atTop (𝓝 0) := by
    simpa only [sum_add_distrib,add_zero] using hErr.add hSq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hErr' ε hε
  filter_upwards [huge,eventually_ge_atTop N] with n hv hn
  have H := gaussian_product_error univ (f n) (v n) (err n)
    (fun i _ => hf n i) (fun i _ => hv0 n i) (fun i _ => hv i) (fun i _ => hApprox n i)
  rw [hs n] at H
  rw [dist_eq_norm]
  exact H.trans_lt ((le_abs_self _).trans_lt (by simpa only [Real.dist_eq,sub_zero] using hN n hn))

#print axioms norm_prod_sub_prod_unit_le
#print axioms gaussian_product_error
#print axioms gaussian_product_tendsto

end KiwiLean.R404
