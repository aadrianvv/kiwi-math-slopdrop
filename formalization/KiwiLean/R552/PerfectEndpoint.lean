import KiwiLean.R552.StrictOccupancy
import Mathlib.Topology.Algebra.Order.Field

/-! # The strict perfect endpoint from the actual occupancy inequality

The manuscript excludes the perfect endpoint using strict positive
discrepancy. Normalizing the finite matching polynomial by its largest
possible power exposes exactly the perfect-matching coefficient.
-/

set_option autoImplicit false

open Set Finset Filter SimpleGraph
open scoped BigOperators Polynomial Topology
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

private def reversedValue (y : ℝ) : ℝ :=
  ∑ t ∈ range (matchLimit V+1), (matchingCount G t : ℝ) * y^(matchLimit V-t)

private theorem reversedValue_zero : reversedValue G 0 = (matchingCount G (matchLimit V) : ℝ) := by
  rw [reversedValue,Finset.sum_eq_single (matchLimit V)]
  · simp
  · intro t ht hn
    have H : 0 < matchLimit V-t := by
      simp only [Finset.mem_range] at ht
      omega
    rw [zero_pow H.ne',mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

theorem normalized_matchValue_tendsto :
    Tendsto (fun x : ℝ => matchValue G x / x^(matchLimit V)) atTop
      (𝓝 (matchingCount G (matchLimit V) : ℝ)) := by
  have hc : Continuous (reversedValue G) := by unfold reversedValue; fun_prop
  have H := hc.continuousAt.tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [reversedValue_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  change reversedValue G x⁻¹ = matchValue G x / x^(matchLimit V)
  rw [reversedValue,matchValue_sum, div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  have h : t ≤ matchLimit V := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using ht
  rw [inv_pow,pow_sub₀ x hx.ne' h]
  field_simp [hx.ne']

private theorem block_limit (q d : ℕ) : matchLimit (BlockVertices q d) = q*d := by
  simp only [matchLimit,BlockVertices,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]
  rw [show q*(d+d) = (q*d)*2 by ring]
  omega

theorem perfect_blockCount_pos (q d : ℕ) :
    0 < matchingCount (blockGraph q d) (q*d) := by
  rw [matchingCount_blockGraph]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ,Polynomial.coeff_mul]
    have hm : (q*d,d) ∈ Finset.antidiagonal ((q+1)*d) := by
      rw [Finset.mem_antidiagonal]
      ring
    have he := Finset.single_le_sum (s := Finset.antidiagonal ((q+1)*d))
      (f := fun z => ((blockPolynomial d)^q).coeff z.1 * (blockPolynomial d).coeff z.2)
      (fun z _ => Nat.zero_le _) hm
    have hpos : 0 < (blockPolynomial d).coeff d := by
      simp [Nat.factorial_pos]
    exact (Nat.mul_pos ih hpos).trans_le he

variable [DecidableEq V] [DecidableRel G.Adj]

/-- At the perfect endpoint the comparison is strict unless the graph
is the block union. This is the classical endpoint, not the uniform
near-perfect range. -/
theorem perfect_matching_strict {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) :
    matchingCount G (q*d) < matchingCount (blockGraph q d) (q*d) := by
  let H := blockGraph q d
  let c := Real.exp (-logDiscrepancy G q d 1)
  have hc : c < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr
    (logDiscrepancy_pos G hd hn hr hg (by norm_num)))
  have he : matchLimit V = q*d := by
    rw [matchLimit,hn,show 2*q*d = (q*d)*2 by ring]
    omega
  have H₁ := normalized_matchValue_tendsto G
  have H₂ := (normalized_matchValue_tendsto H).const_mul c
  rw [he] at H₁
  rw [block_limit] at H₂
  have hlim : (matchingCount G (q*d) : ℝ) ≤ c * (matchingCount H (q*d) : ℝ) := by
    apply le_of_tendsto_of_tendsto H₁ H₂
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hD := logDiscrepancy_mono G hd hn hr
      (show (1:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hx'.le) hx
    have hh : Real.log (matchValue G x) ≤ Real.log (matchValue H x) + (-logDiscrepancy G q d 1) := by
      change logDiscrepancy G q d 1 ≤ Real.log (matchValue H x) - Real.log (matchValue G x) at hD
      linarith
    have h := Real.exp_le_exp.mpr hh
    rw [Real.exp_log (matchValue_pos G hx'.le),Real.exp_add,
      Real.exp_log (matchValue_pos H hx'.le),mul_comm] at h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (pow_nonneg hx'.le _)
  have hpos : 0 < (matchingCount H (q*d) : ℝ) := by exact_mod_cast perfect_blockCount_pos q d
  have hlt : c * (matchingCount H (q*d) : ℝ) < matchingCount H (q*d) := by
    simpa using mul_lt_mul_of_pos_right hc hpos
  exact_mod_cast hlim.trans_lt hlt

#print axioms perfect_matching_strict
end KiwiLean.R552
