import KiwiLean.R552.SingleLoss
import KiwiLean.R552.InsertionTail
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Comparing the linear loss to both quadratic errors

We use a coarser geometric bound than the exponential remainder in SPARSE §3.
It more than suffices for the stated constant 4096.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Sparse

variable {q d k s R : ℕ}

theorem block_pos (hk : k ≤ q*d) : 0 < matchingCount (blockGraph q d) k := by
  obtain ⟨j,hj,hk'⟩ := Profile.split_sum (l := fun _ : Fin q => d) (p := k)
    (by simpa using hk)
  rw [← completions_zero,completions]
  refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_piAntidiag.mpr ⟨hk',fun i _ => mem_univ i⟩,?_⟩
  apply prod_pos
  intro i _
  have hp := Nat.choose_pos (show j i ≤ d from hj i)
  simpa only [rect,Pi.zero_apply,Nat.sub_zero] using
    Nat.mul_pos (Nat.mul_pos hp hp) (Nat.factorial_pos (j i))

private lemma crude_term (R d j : ℕ) :
    (R.choose j : ℝ) * (Real.exp 1 / d)^j ≤ (3 * ((R : ℝ) / d))^j := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (R.choose j : ℝ) ≤ (R : ℝ)^j by exact_mod_cast Nat.choose_le_pow R j) (by positivity)) ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_div_assoc,← mul_div_assoc,mul_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (by positivity)) (by positivity)

lemma quadratic_remainder (h : (R : ℝ) / d ≤ 1 / 4096) :
    (R.choose 2 : ℝ) * (Real.exp 1 / d)^2 + tail R d 1 ≤ 27 * ((R : ℝ) / d)^2 := by
  let x := 3 * ((R : ℝ) / d)
  have hx : 0 ≤ x := by unfold x; positivity
  have hh : x ≤ 1/2 := by unfold x; linarith
  have ht : tail R d 1 ≤ x^2 * 2 := by
    refine le_trans (sum_le_sum (fun j (_ : j ∈ Ico (1+1) (R+1)) => crude_term R d j)) ?_
    change (∑ j ∈ Ico 2 (R+1), x^j) ≤ _
    rw [sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hlt : x < 1 := by linarith
    refine le_trans ((summable_geometric_of_lt_one hx hlt).sum_le_tsum _ (fun _ _ => by positivity)) ?_
    rw [tsum_geometric_of_lt_one hx hlt, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  refine le_trans (add_le_add (crude_term R d 2) ht) ?_
  unfold x
  exact le_of_eq (by ring)

/-- Hypothesis (1), with the actual number of differing edges on either side. -/
def Regime (q d s R : ℕ) : Prop :=
  0 < (R : ℝ) / d ∧ (R : ℝ) / d ≤ 1 / (4096 * (1 + (s : ℝ) / q))

lemma Regime.small (h : Regime q d s R) : (R : ℝ) / d ≤ 1 / 4096 := by
  apply le_trans h.2
  exact one_div_le_one_div_of_le (by norm_num)
    (by linarith [show (0 : ℝ) ≤ s / (q : ℝ) by positivity])

lemma Regime.degree (h : Regime q d s R) : 4096 ≤ d := by
  have hR : 0 < R := by by_contra! hR; have := h.1; simp [Nat.eq_zero_of_le_zero hR] at this
  have hd : 0 < d := by by_contra! hd; have := h.1; simp [Nat.eq_zero_of_le_zero hd] at this
  have h' := (div_le_div_iff₀ (by positivity) (by norm_num)).mp h.small
  have hx : (1 : ℝ) ≤ R := by exact_mod_cast hR
  exact_mod_cast (show (4096 : ℝ) ≤ d by linarith)

theorem advantage (hq : 0 < q) (hk : k+s = q*d) (hs : 3*s ≤ q*d)
    (h : Regime q d s R) :
    ((R.choose 2 : ℝ) * (Real.exp 1 / d)^2 + tail R d 1) * matchingCount (blockGraph q d) k <
      R * edgeCount q d k * loss q s := by
  have hd : 0 < d := by have := h.degree; omega
  have hp : (0 : ℝ) < matchingCount (blockGraph q d) k := by
    exact_mod_cast block_pos (show k ≤ q*d by omega)
  have he : 2 * (q : ℝ) * d ≤ 3 * (k : ℝ) := by
    have hk' : (k : ℝ)+s = q*(d : ℝ) := by exact_mod_cast hk
    have hs' : 3*(s : ℝ) ≤ q*(d : ℝ) := by exact_mod_cast hs
    linarith
  have hbig : 27 * ((R : ℝ)/d) < (2/3) * loss q s := by
    have hdiv := (le_div_iff₀ (by positivity)).mp h.2
    rw [loss,← mul_div_assoc (2/3 : ℝ) 1,lt_div_iff₀ (by positivity)]
    linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (quadratic_remainder h.small) hp.le) ?_
  calc
    _ = (27 * ((R : ℝ)/d)) * (((R : ℝ)/d) * matchingCount (blockGraph q d) k) := by ring
    _ < (2/3 * loss q s) * (((R : ℝ)/d) * matchingCount (blockGraph q d) k) :=
      mul_lt_mul_of_pos_right hbig (mul_pos h.1 hp)
    _ = (2 * q * (d : ℝ)) * ((R : ℝ) / (3*q*(d : ℝ)^2) *
          matchingCount (blockGraph q d) k * loss q s) := by field_simp
    _ ≤ (3 * (k : ℝ)) * ((R : ℝ) / (3*q*(d : ℝ)^2) *
          matchingCount (blockGraph q d) k * loss q s) :=
      mul_le_mul_of_nonneg_right he (by unfold loss; positivity)
    _ = R * edgeCount q d k * loss q s := by rw [edgeCount]; field_simp

#print axioms block_pos
#print axioms quadratic_remainder
#print axioms advantage
end KiwiLean.R552.Sparse
