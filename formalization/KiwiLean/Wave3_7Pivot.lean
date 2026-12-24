import KiwiLean.Wave3_7CapPair
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Polynomial.Basic

/-! The two cap formulas give opposite signs for the same top divisor
coefficient after uniform residue averaging. -/

namespace KiwiLean.Wave3_7
open Finset Nat Polynomial ArithmeticFunction
open scoped Moebius zeta
noncomputable section

/-- Average a polynomial over the grid of order `q`. -/
def gridMean (q : ℕ) (f : ℚ → ℚ) : ℚ :=
  (∑ r ∈ range q, f ((r:ℚ)/q))/q

/-- At `k = p/q`, the divisor-invariant average has argument grid `q`.
This Möbius transform extracts the coefficient of `1_{p∣k}`. -/
def gridPivot (p : ℕ) (f : ℚ → ℚ) : ℚ :=
  ∑ q ∈ p.divisors, (μ q : ℚ)*gridMean q f

private theorem gridMean_bernoulli (j q : ℕ) (hq : q ≠ 0) :
    gridMean q (Polynomial.bernoulli j).eval = _root_.bernoulli j / (q:ℚ)^j := by
  have h := bernoulliFun_mul j hq 0
  have hqR : (q:ℝ) ≠ 0 := by exact_mod_cast hq
  simp only [mul_zero,zero_add] at h
  have h' : (bernoulliFun j 0) / (q:ℝ)^j = (∑ i ∈ range q, bernoulliFun j ((i:ℝ)/q))/q := by
    field_simp [hqR] at h ⊢
    linarith
  symm
  apply Rat.cast_injective (α := ℝ)
  push_cast [gridMean]
  have eval_cast (x : ℚ) :
      bernoulliFun j (x:ℝ) = (((Polynomial.bernoulli j).eval x : ℚ) : ℝ) :=
    by
      unfold bernoulliFun
      rw [← show Rat.castHom ℝ = algebraMap ℚ ℝ by rfl]
      exact eval_map_apply (Rat.castHom ℝ) x
  have ez := eval_cast (0:ℚ)
  rw [Rat.cast_zero,Polynomial.bernoulli_eval_zero] at ez
  rw [ez] at h'
  rw [h']
  congr 1
  apply sum_congr rfl
  intro i _
  have ei := eval_cast ((i:ℚ)/q)
  push_cast at ei
  exact ei

private theorem moebius_power (j p : ℕ) :
    ∑ q ∈ p.divisors, (μ q : ℚ) * ((q:ℚ)^j)⁻¹ =
      if p = 0 then 0 else ∏ s ∈ p.primeFactors, (1-((s:ℚ)^j)⁻¹) := by
  let f : ArithmeticFunction ℚ := ⟨fun q => (μ q : ℚ) * ((q:ℚ)^j)⁻¹, by simp⟩
  have fm : f.IsMultiplicative := IsMultiplicative.iff_ne_zero.mpr ⟨by simp [f], by
    intro m n hm hn hmn
    simp only [f, coe_mk, isMultiplicative_moebius.map_mul_of_coprime hmn, Int.cast_mul,
      Nat.cast_mul,mul_pow,mul_inv]
    ring⟩
  have zm := (isMultiplicative_zeta.natCast.mul fm : ((ζ : ArithmeticFunction ℚ) * f).IsMultiplicative)
  change (∑ q ∈ p.divisors, f q) = _
  rw [← coe_zeta_mul_apply]
  induction p using recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [zm.map_one]
  | prime_pow p n hp hn =>
    rw [coe_zeta_mul_apply, sum_divisors_prime_pow hp, ite_eq_right (pow_ne_zero _ hp.ne_zero),
      primeFactors_prime_pow hn.ne' hp, prod_singleton, sum_range_succ']
    simp only [pow_zero,f,coe_mk, moebius_apply_one, Int.cast_one, Nat.cast_one, one_pow, inv_one,
      mul_one]
    rw [sum_eq_single 0]
    · simp [moebius_apply_prime hp]
      ring
    · intro k _ hk
      simp [moebius_apply_prime_pow hp (Nat.succ_ne_zero k),hk]
    · simp [hn.ne']
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [zm.map_mul_of_coprime hab, iha, ihb, ite_eq_right ha0, ite_eq_right hb0,
      ite_eq_right (mul_ne_zero ha0 hb0), primeFactors_mul ha0 hb0, prod_union]
    exact hab.disjoint_primeFactors

/-- Möbius inversion of the Bernoulli multiplication formula. -/
theorem gridPivot_bernoulli (p j : ℕ) (hp : 0 < p) :
    gridPivot p (Polynomial.bernoulli j).eval =
      _root_.bernoulli j * ∏ s ∈ p.primeFactors, (1-((s:ℚ)^j)⁻¹) := by
  unfold gridPivot
  have hm := moebius_power j p
  rw [ite_eq_right hp.ne'] at hm
  rw [← hm,mul_sum]
  apply sum_congr rfl
  intro q hq
  rw [gridMean_bernoulli j q (pos_of_mem_divisors hq).ne']
  ring

private theorem quadratic_pivot_pos (p : ℕ) (hp : 0 < p) :
    0 < gridPivot p (Polynomial.bernoulli 2).eval := by
  rw [gridPivot_bernoulli p 2 hp,bernoulli_two]
  refine mul_pos (by norm_num) (prod_pos fun q hq => ?_)
  have hq' : (1:ℚ) < q := by exact_mod_cast (prime_of_mem_primeFactors hq).one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq' (by decide)))

private theorem hilbert_step (n : ℕ) :
    preHilbertPoly ℚ (n+1) 0 =
      C ((n+1:ℚ)⁻¹) * ((X + C (n+1:ℚ)) * preHilbertPoly ℚ n 0) := by
  simp only [preHilbertPoly,ascPochhammer_succ_right,Nat.factorial_succ,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one,Nat.cast_zero,C_0,sub_zero,mul_comp,add_comp,X_comp,
    natCast_comp,smul_eq_C_mul,mul_inv]
  rw [map_mul,map_add,← C_eq_natCast,C_1]
  ring

theorem hilbert_coeff_pos (n j : ℕ) (hj : j ≤ n) :
    0 < (preHilbertPoly ℚ n 0).coeff j := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [coeff_preHilbertPoly_self]
    norm_num
  | succ n ih =>
    by_cases h : j=n+1
    · subst j
      rw [coeff_preHilbertPoly_self]
      positivity
    · have h' : j ≤ n := by omega
      rw [hilbert_step,add_mul,coeff_C_mul,coeff_add,coeff_C_mul]
      refine mul_pos (by positivity) (add_pos_of_nonneg_of_pos ?_ (mul_pos (by positivity) (ih _ h')))
      cases j with
      | zero => simp
      | succ j => rw [coeff_X_mul]; exact (ih _ (by omega)).le

private theorem hilbert_delta_pos (n j : ℕ) (hj : 0<j) (hjn : j ≤ n+1) :
    0 < (preHilbertPoly ℚ (n+1) 0).coeff j - (preHilbertPoly ℚ n 0).coeff j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [hilbert_step,add_mul,coeff_C_mul,coeff_add,coeff_C_mul,coeff_X_mul]
  have h : (0:ℚ)<n+1 := by positivity
  have heq : (n+1:ℚ)⁻¹ * ((preHilbertPoly ℚ n 0).coeff j +
      (n+1) * (preHilbertPoly ℚ n 0).coeff (j+1)) - (preHilbertPoly ℚ n 0).coeff (j+1) =
      (n+1:ℚ)⁻¹ * (preHilbertPoly ℚ n 0).coeff j := by field_simp; ring
  rw [heq]
  exact mul_pos (inv_pos.mpr h) (hilbert_coeff_pos n j (by omega))
/-- Residue functions of the two cap counts. The argument `x` equals
`(k % p) / p`, and the scale `P` equals `p * U`. -/
def capResiduePlus (n : ℕ) (P x : ℚ) : ℚ := -primitiveValue (n+1) P x

/-- The complementary cap's residue function uses the same argument grid. -/
def capResidueMinus (n : ℕ) (P x : ℚ) : ℚ :=
  primitiveValue (n+1) P x - primitiveValue n P x

private def pivotWeight (p j : ℕ) :=
  gridPivot p (Polynomial.bernoulli (j+1)).eval / (j+1:ℚ)

/-- Polynomial obtained by weighting each Bernoulli index in the cap formula. -/
def weightedPrimitivePoly (n : ℕ) (w : ℕ → ℚ) : ℚ[X] :=
  ∑ j ∈ range (n+1), monomial j ((preHilbertPoly ℚ n 0).coeff j * w j)

private theorem coeff_weightedPrimitivePoly (n : ℕ) (w : ℕ → ℚ) (j : ℕ) :
    (weightedPrimitivePoly n w).coeff j = (preHilbertPoly ℚ n 0).coeff j * w j := by
  classical
  unfold weightedPrimitivePoly
  rw [finsetSum_coeff]
  by_cases hj : j < n+1
  · rw [sum_eq_single_of_mem j (mem_range.mpr hj) (fun k _ hk => coeff_monomial_of_ne _ hk.symm),coeff_monomial_same]
  · have hb : n < j := by omega
    rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_preHilbertPoly]),zero_mul]
    exact sum_eq_zero fun k hk => coeff_monomial_of_ne _ (by have := mem_range.mp hk; omega)

private def primitivePivotPoly (n p : ℕ) : ℚ[X] := weightedPrimitivePoly n (pivotWeight p)

private theorem eval_primitivePivotPoly (n p : ℕ) (P : ℚ) :
    (primitivePivotPoly n p).eval P = gridPivot p (primitiveValue n P) := by
  simp only [primitivePivotPoly,weightedPrimitivePoly,eval_finsetSum,eval_monomial,gridPivot,pivotWeight,
    gridMean,primitiveValue,mul_sum,div_eq_mul_inv,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm (s := range (n+1)) (t := range q)]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro j _
  ring

private theorem gridPivot_sub (p : ℕ) (f g : ℚ → ℚ) :
    gridPivot p (fun x => f x-g x) = gridPivot p f-gridPivot p g := by
  simp only [gridPivot,gridMean,sum_sub_distrib,sub_div,mul_sub]

/-- The top divisor coefficients of the residue averages, as polynomials
in `P = p * U`. -/
def capPivotPlus (n p : ℕ) : ℚ[X] := -primitivePivotPoly (n+1) p

/-- The exact complementary cap's pivot, with the same divisor transform. -/
def capPivotMinus (n p : ℕ) : ℚ[X] :=
  primitivePivotPoly (n+1) p - primitivePivotPoly n p

theorem capPivotPlus_eval (n p : ℕ) (P : ℚ) :
    (capPivotPlus n p).eval P = gridPivot p (capResiduePlus n P) := by
  simp only [capPivotPlus,eval_neg,eval_primitivePivotPoly]
  unfold capResiduePlus
  have h := gridPivot_sub p (fun _ => 0) (primitiveValue (n+1) P)
  simpa [gridPivot,gridMean] using h.symm

theorem capPivotMinus_eval (n p : ℕ) (P : ℚ) :
    (capPivotMinus n p).eval P = gridPivot p (capResidueMinus n P) := by
  unfold capResidueMinus
  rw [capPivotMinus,eval_sub,eval_primitivePivotPoly,eval_primitivePivotPoly,gridPivot_sub]

/-- Plus-cap polynomial for a general weight on the Bernoulli indices. -/
def weightedCapPlus (n : ℕ) (w : ℕ → ℚ) : ℚ[X] := -weightedPrimitivePoly (n+1) w

/-- Complementary cap polynomial with the same weights. -/
def weightedCapMinus (n : ℕ) (w : ℕ → ℚ) : ℚ[X] :=
  weightedPrimitivePoly (n+1) w - weightedPrimitivePoly n w

private theorem weightedCapPlus_coeff (n : ℕ) (w : ℕ → ℚ) (j : ℕ) :
    (weightedCapPlus n w).coeff j = -(preHilbertPoly ℚ (n+1) 0).coeff j * w j := by
  rw [weightedCapPlus,coeff_neg,coeff_weightedPrimitivePoly,neg_mul]

private theorem weightedCapMinus_coeff (n : ℕ) (w : ℕ → ℚ) (j : ℕ) :
    (weightedCapMinus n w).coeff j = ((preHilbertPoly ℚ (n+1) 0).coeff j -
      (preHilbertPoly ℚ n 0).coeff j) * w j := by
  rw [weightedCapMinus,coeff_sub,coeff_weightedPrimitivePoly,coeff_weightedPrimitivePoly,sub_mul]

/-- In every positive degree, the two complementary cap pivot polynomials
have identical support and, on their support, strictly opposite signs. -/
theorem weightedCap_coeff_sign (n : ℕ) (w : ℕ → ℚ) (j : ℕ) (hj : 0<j) :
    ((weightedCapPlus n w).coeff j = 0 ∧ (weightedCapMinus n w).coeff j = 0) ∨
    (weightedCapPlus n w).coeff j * (weightedCapMinus n w).coeff j < 0 := by
  rw [weightedCapPlus_coeff,weightedCapMinus_coeff]
  by_cases h : j ≤ n+1
  · have a := hilbert_coeff_pos (n+1) j h
    have b := hilbert_delta_pos n j hj h
    by_cases hw : w j = 0
    · simp [hw]
    · right
      rw [show -(preHilbertPoly ℚ (n+1) 0).coeff j * w j *
          (((preHilbertPoly ℚ (n+1) 0).coeff j - (preHilbertPoly ℚ n 0).coeff j) *
          w j) =
          -((preHilbertPoly ℚ (n+1) 0).coeff j *
          ((preHilbertPoly ℚ (n+1) 0).coeff j - (preHilbertPoly ℚ n 0).coeff j) *
          w j ^ 2) by ring]
      exact neg_neg_of_pos (mul_pos (mul_pos a b) (sq_pos_of_ne_zero hw))
  · have big : (preHilbertPoly ℚ (n+1) 0).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_preHilbertPoly]; omega)
    have small : (preHilbertPoly ℚ n 0).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_preHilbertPoly]; omega)
    simp [big,small]

/-- The leading nonzero coefficients have strictly opposite signs and the
two polynomials have the same positive degree. -/
theorem weightedCap_leading_sign (n : ℕ) (w : ℕ → ℚ) (hw : w 1 ≠ 0) :
    0 < (weightedCapPlus n w).natDegree ∧
    (weightedCapPlus n w).natDegree = (weightedCapMinus n w).natDegree ∧
    (weightedCapPlus n w).leadingCoeff * (weightedCapMinus n w).leadingCoeff < 0 := by
  have plus1 : (weightedCapPlus n w).coeff 1 ≠ 0 := by
    rw [weightedCapPlus_coeff]
    exact mul_ne_zero (neg_ne_zero.mpr (hilbert_coeff_pos (n+1) 1 (by omega)).ne') hw
  have minus1 : (weightedCapMinus n w).coeff 1 ≠ 0 := by
    rw [weightedCapMinus_coeff]
    exact mul_ne_zero (hilbert_delta_pos n 1 (by omega) (by omega)).ne' hw
  let j := (weightedCapPlus n w).natDegree
  let k := (weightedCapMinus n w).natDegree
  have hj : 0 < j := Nat.zero_lt_of_lt (le_natDegree_of_ne_zero plus1)
  have hk : 0 < k := Nat.zero_lt_of_lt (le_natDegree_of_ne_zero minus1)
  have hj' : (weightedCapPlus n w).coeff j ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hj)
  have hk' : (weightedCapMinus n w).coeff k ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hk)
  have hpj := (weightedCap_coeff_sign n w j hj).resolve_left (fun h => hj' h.1)
  have hpk := (weightedCap_coeff_sign n w k hk).resolve_left (fun h => hk' h.2)
  have hle : j ≤ k := le_natDegree_of_ne_zero (right_ne_zero_of_mul (ne_of_lt hpj))
  have hge : k ≤ j := le_natDegree_of_ne_zero (left_ne_zero_of_mul (ne_of_lt hpk))
  have hjk : j = k := le_antisymm hle hge
  refine ⟨hj,hjk,?_⟩
  change (weightedCapPlus n w).coeff j * (weightedCapMinus n w).coeff k < 0
  rwa [← hjk]
/-- A common positive integer dilation gives opposite nonzero pivots
for the exact two cap residues. -/
theorem weightedCaps_opposite (n p : ℕ) (w : ℕ → ℚ) (hp : 2 ≤ p) (hw : w 1 ≠ 0) :
    ∃ U : ℕ, 0 < U ∧
      (weightedCapPlus n w).eval ((p:ℚ)*U) * (weightedCapMinus n w).eval ((p:ℚ)*U) < 0 := by
  obtain ⟨hd,hde,hc⟩ := weightedCap_leading_sign n w hw
  let F := weightedCapPlus n w * weightedCapMinus n w
  have hd' : 0 < F.degree := by
    apply natDegree_pos_iff_degree_pos.mp
    have hm : 0 < (weightedCapMinus n w).natDegree := hde ▸ hd
    dsimp only [F]
    rw [natDegree_mul (ne_zero_of_natDegree_gt hd) (ne_zero_of_natDegree_gt hm)]
    omega
  have hc' : F.leadingCoeff ≤ 0 := by
    dsimp only [F]
    rw [leadingCoeff_mul]
    exact hc.le
  have ev : ∀ᶠ P in Filter.atTop, F.eval P < 0 :=
    (F.tendsto_atBot_of_leadingCoeff_nonpos hd' hc').eventually_lt_atBot 0
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp ev
  obtain ⟨V,hV⟩ := exists_nat_gt (max B (0:ℚ))
  have hVp : 0 < V := by exact_mod_cast (le_max_right B (0:ℚ)).trans_lt hV
  have hlarge : B ≤ (p:ℚ)*V := by
    have hp1 : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hV0 : (0:ℚ) ≤ (V:ℚ) := by positivity
    calc
      B ≤ V := (le_max_left B (0:ℚ)).trans hV.le
      _ = 1*(V:ℚ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hp1 hV0
  refine ⟨V,hVp,?_⟩
  have h := hB _ hlarge
  dsimp only [F] at h
  rwa [eval_mul] at h

/-- The divisor transform is one instance of the weighted sign argument. -/
theorem capPivot_coeff_sign (n p j : ℕ) (hj : 0<j) :
    ((capPivotPlus n p).coeff j = 0 ∧ (capPivotMinus n p).coeff j = 0) ∨
    (capPivotPlus n p).coeff j * (capPivotMinus n p).coeff j < 0 :=
  weightedCap_coeff_sign n (pivotWeight p) j hj

/-- The two divisor pivots have opposite leading signs. -/
theorem capPivot_leading_sign (n p : ℕ) (hp : 0 < p) :
    0 < (capPivotPlus n p).natDegree ∧
    (capPivotPlus n p).natDegree = (capPivotMinus n p).natDegree ∧
    (capPivotPlus n p).leadingCoeff * (capPivotMinus n p).leadingCoeff < 0 :=
  weightedCap_leading_sign n (pivotWeight p)
    (div_pos (quadratic_pivot_pos p hp) (by norm_num)).ne'

/-- The actual divisor pivots have opposite signs at a common integer scale. -/
theorem cap_opposite_pivots (n p : ℕ) (hp : 2 ≤ p) :
    ∃ U : ℕ, 0 < U ∧
      gridPivot p (capResiduePlus n (p*U)) * gridPivot p (capResidueMinus n (p*U)) < 0 := by
  obtain ⟨U, hU, h⟩ := weightedCaps_opposite n p (pivotWeight p) hp
    (div_pos (quadratic_pivot_pos p (by omega)) (by norm_num)).ne'
  change (capPivotPlus n p).eval ((p:ℚ)*U) * (capPivotMinus n p).eval ((p:ℚ)*U) < 0 at h
  exact ⟨U, hU, by simpa only [capPivotPlus_eval, capPivotMinus_eval] using h⟩

#print axioms weightedCaps_opposite
#print axioms gridPivot_bernoulli
#print axioms capPivot_leading_sign
#print axioms cap_opposite_pivots
end
end KiwiLean.Wave3_7
