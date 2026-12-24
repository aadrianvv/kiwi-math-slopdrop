import KiwiLean.R007.PartitionSmoothness
import KiwiLean.R007.PairComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! The diagonal tie has superpolynomially small probability; an exact
leading equivalent for the ordered comparison therefore gives twice
the leading coefficient for genuine comparability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionSmooth
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology
theorem superpolynomial_ties (a:ℝ):Tendsto (fun n:ℕ=>(n:ℝ)^a/total n) atTop (𝓝 0):=by
  obtain ⟨k,hk⟩:=exists_nat_gt a
  let h:=2*k+1
  have Q:=tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ) |>.comp sqrt_diverges
  apply squeeze_zero' (Eventually.of_forall fun n=>div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (total_pos n).le) ?_ Q
  filter_upwards [sqrt_diverges.eventually_ge_atTop (h*(h+1)),eventually_ge_atTop 1] with n hn np
  let t:=n.sqrt+1
  have small:n≤t^2:=(Nat.sqrt_lt'.mp (Nat.lt_succ_self _)).le
  have U: n^k*t≤Nat.card (Nat.Partition n):=by
    calc n^k*t≤(t^2)^k*t:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left small _)
         _=t^h:=by rw [←pow_mul];exact (pow_succ _ _).symm
         _≤_:=dense_count h n hn
  have R:(n:ℝ)^a≤(n:ℝ)^k:=by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast np) hk.le
  change _≤1/((n.sqrt:ℝ)+1)
  apply (div_le_div_iff₀ (total_pos n) (by positivity)).mpr
  rw [one_mul]
  have V:(n:ℝ)^k*((n.sqrt:ℝ)+1)≤total n:=by unfold total;exact_mod_cast U
  exact (mul_le_mul_of_nonneg_right R (by positivity)).trans V

theorem true_compare_linear (n:ℕ):
    (comparableProbability n).toReal=2*(orderedProbability n).toReal-1/total n:=by
  have H:=congrArg ENNReal.toReal (comparison_tie_correction n)
  have f:(Fintype.card (Nat.Partition n):ℝ≥0∞)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have c:comparableProbability n≠⊤:=measure_ne_top _ _
  rw [ENNReal.toReal_add c (by simp),ENNReal.toReal_inv,ENNReal.toReal_natCast,
      ENNReal.toReal_mul,ENNReal.toReal_ofNat] at H
  rw [total,Nat.card_eq_fintype_card,one_div]
  linarith only [H]

theorem ordered_to_comparable (a C:ℝ)
    (E:Tendsto (fun n:ℕ=>(n:ℝ)^a*(orderedProbability n).toReal) atTop (𝓝 C)):
    Tendsto (fun n:ℕ=>(n:ℝ)^a*(comparableProbability n).toReal) atTop (𝓝 (2*C)):=by
  have H:=(E.const_mul 2).sub (superpolynomial_ties a)
  rw [sub_zero] at H
  apply H.congr';filter_upwards with n
  rw [true_compare_linear];ring
#print axioms ordered_to_comparable
end KiwiLean.R007.PartitionSmooth
