import KiwiLean.R552.Matching
import KiwiLean.R552.BlockLimit

/-!
# Exact reversal of the matching polynomial of balanced bipartite blocks

Work in the variable `z=q*t²` of the fixed-block transfer. Thus the
activity is `d/t²` and the coefficient scale at defect `s` is
`1/((d!)^q d^s)`.
-/

set_option autoImplicit false
noncomputable section
open Finset Polynomial
open scoped Nat
namespace KiwiLean.R552.Profile

def value (P : ℕ[X]) (x : ℝ) : ℝ := P.eval₂ (Nat.castRingHom ℝ) x

def normalized (q d : ℕ) (P : ℕ[X]) (t : ℝ) : ℝ :=
  (t^2 / d)^(q*d) * value P (d/t^2) / (d ! : ℝ)^q

def normalizedCoeff (q d s : ℕ) (P : ℕ[X]) : ℝ :=
  (P.coeff (q*d-s) : ℝ) / (d ! : ℝ)^q / (d : ℝ)^s

private def raw (d j : ℕ) : ℕ := (d.choose j)^2 * (d-j)!

private lemma reversed_block (d : ℕ) :
    blockPolynomial d = ∑ j ∈ range (d+1), monomial (d-j) (raw d j) := by
  rw [blockPolynomial, ← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have h : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.choose_symm h, raw]

private lemma raw_scaled {d j : ℕ} (hj : j ≤ d) :
    (raw d j : ℝ) / (d ! : ℝ) / (d : ℝ)^j = scaled d j := by
  have h : (d.choose j : ℝ) * (j ! : ℝ) * ((d-j)! : ℝ) = d ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  rw [scaled,raw,Nat.cast_mul,Nat.cast_pow]
  have h' : (d.choose j : ℝ)^2 * ((d-j)! : ℝ) / (d ! : ℝ) =
      (d.choose j : ℝ) / (j ! : ℝ) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← h]
    ring
  rw [h',div_right_comm]

private lemma reversed_term {d j : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) (hj : j ≤ d) :
    (t^2 / d)^d * ((raw d j : ℝ) * (d/t^2)^(d-j)) / (d ! : ℝ) =
      scaled d j * t^(2*j) := by
  have he : (t^2 / d)^d * (d/t^2)^(d-j) = (t^2 / d)^j := by
    have hg : (t^2 / d : ℝ) ≠ 0 := by positivity
    rw [show (d : ℝ)/t^2 = (t^2 / (d : ℝ))⁻¹ from (inv_div _ _).symm,
      inv_pow,← pow_sub₀ _ hg (Nat.sub_le d j),
      Nat.sub_sub_self hj]
  rw [mul_left_comm,he,← raw_scaled hj,pow_mul,div_pow]
  ring

theorem normalized_block {d : ℕ} (hd : 0 < d) (q : ℕ) {t : ℝ} (ht : 0 < t) :
    normalized q d (blockPolynomial d ^ q) t = series d t ^ q := by
  have h : (t^2 / d)^d * value (blockPolynomial d) (d/t^2) / (d ! : ℝ) = series d t := by
    rw [reversed_block,value,eval₂_finsetSum,mul_sum,sum_div]
    refine sum_congr rfl fun j hj => ?_
    rw [eval₂_monomial]
    exact reversed_term hd ht (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [normalized, value, eval₂_pow, Nat.mul_comm q, pow_mul,
    ← mul_pow, ← div_pow]
  exact congrArg (· ^ q) h

private lemma prod_monomial {ι : Type*} (s : Finset ι) (k c : ι → ℕ) :
    (∏ i ∈ s, monomial (k i) (c i)) = monomial (∑ i ∈ s, k i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi,ih,monomial_mul_monomial]

private lemma raw_product (q d s : ℕ) (hs : s ≤ q*d) :
    (blockPolynomial d ^ q).coeff (q*d-s) =
      ∑ j ∈ (Fintype.piFinset (fun _ : Fin q => range (d+1))).filter
        (fun j => ∑ i, j i = s), ∏ i, raw d (j i) := by
  rw [reversed_block,sum_pow', finsetSum_coeff,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have h : ∀ i ∈ (univ : Finset (Fin q)), j i ≤ d :=
    fun i _ => Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp hj i))
  have hle : ∑ i, j i ≤ q*d := by
    simpa using sum_le_sum h
  rw [prod_monomial _ (fun i => d - j i) (fun i => raw d (j i)),
    coeff_monomial,sum_tsub_distrib univ h,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  simp only [tsub_right_inj hle hs]

theorem normalizedCoeff_block (q d s : ℕ) (hs : s ≤ q*d) :
    normalizedCoeff q d s (blockPolynomial d ^ q) = blockMass q d s := by
  let T := (Fintype.piFinset (fun _ : Fin q => range (d+1))).filter (fun j => ∑ i, j i = s)
  have he : T ⊆ piAntidiag univ s := fun j hj =>
    mem_piAntidiag.mpr ⟨(mem_filter.mp hj).2, fun _ _ => mem_univ _⟩
  rw [normalizedCoeff,raw_product q d s hs,Nat.cast_sum,sum_div,sum_div]
  trans ∑ j ∈ T, ∏ i, scaled d (j i)
  · refine sum_congr rfl fun j hj => ?_
    have h := mem_filter.mp hj
    have h1 (i) := Nat.le_of_lt_succ (mem_range.mp (Fintype.mem_piFinset.mp h.1 i))
    simp only [← raw_scaled (h1 _),Nat.cast_prod,prod_div_distrib,prod_const,
      card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,h.2]
  · apply sum_subset he
    intro j hj hnot
    have h : ∃ i, d < j i := by
      by_contra! h
      exact hnot (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr
        (Nat.lt_succ_of_le (h i)),(mem_piAntidiag.mp hj).1⟩)
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [scaled,Nat.choose_eq_zero_of_lt hi])

#print axioms normalized_block
#print axioms normalizedCoeff_block
end KiwiLean.R552.Profile
