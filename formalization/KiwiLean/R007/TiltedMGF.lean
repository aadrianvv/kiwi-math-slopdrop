import KiwiLean.R007.TiltedMoment
import KiwiLean.R007.WindowTest

/-! # A sub-Gaussian bound on signed linear forms at exact area -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Pressure
open Filter Finset Real SideCLT
open scoped Classical

theorem paid_product {M P : ℝ} (h : Paid M P (fun _ => 1))
    {d : ℕ} (a : Fin d → ℝ) (ha : ∀ i, |a i| ≤ 1/2) (S : Finset (Fin d)) :
    Paid M (P * exp (momentCost * ∑ i ∈ S, a i^2))
      (fun u => ∏ i ∈ S, cosh (a i * signal M i.val u)) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    have h0 : Ignores i.val (fun u => ∏ j ∈ S, cosh (a j * signal M j.val u)) := by
      intro u v _ huv
      apply prod_congr rfl
      intro j hj
      rw [signal_val,signal_val,huv _ (fun he => hi ((Fin.ext he : j=i) ▸ hj))]
    have hh := paid_cosh ih h0 (ha i)
    simp only [prod_insert hi,sum_insert hi,mul_add,exp_add]
    simpa only [mul_assoc,mul_comm,mul_left_comm] using hh

theorem signed_mgf {d : ℕ} (x : Fin d → ℝ) :
    (∑ b, exp (bitSum x b)) = 2^d * ∏ i, cosh (x i) := by
  induction d with
  | zero => simp [bitSum]
  | succ d ih =>
    let t (i : Fin d) := x i.succ
    have H (b : Fin d → Bool) (c : Bool) :
        bitSum x ((splitBits d).symm (c,b)) = (if c then x 0 else -x 0) + bitSum t b := by
      simp only [splitBits,bitSum,Fin.sum_univ_succ,t]
      rfl
    rw [← (splitBits d).symm.sum_comp (fun b => exp (bitSum x b)),
      Fintype.sum_prod_type,Fintype.sum_bool,Fin.prod_univ_succ]
    simp only [H,exp_add,← mul_sum,ih t,Real.cosh_eq,Bool.false_eq_true,↓reduceIte,t]
    ring

def gap {n : ℕ} (u : atArea n) (k : ℕ) :=
  ((cappedMass k u.val.counts.2 : ℝ) - cappedMass k u.val.counts.1) / temperature n

def linear {n : ℕ} (u : atArea n) (b : Bits n.sqrt) (w : ℕ → ℝ) :=
  bitSum (fun i : Fin n.sqrt => w i.val * signal (temperature n) i.val u.val) b

theorem gap_shuffle {n : ℕ} (u : atArea n) (b : Bits n.sqrt) (k : ℕ) :
    gap (shuffle b u) k = linear u b (cutW k) := by
  change gap (scramble b u) _ = _
  rw [gap,weighted_cuts,linear,bitSum,sum_div]
  apply sum_congr rfl
  intro i _
  rw [signal_val]
  cases h : b i <;> simp [contrastAt,cutW,signStep,weightedStep] <;> ring

theorem linear_as_sum {n : ℕ} (u : atArea n) (b : Bits n.sqrt) (w : ℕ → ℝ) :
    linear u b w = ∑ i : Fin n.sqrt, w i.val *
      (if b i then signal (temperature n) i.val u.val else -signal (temperature n) i.val u.val) := by
  simp [linear,bitSum,mul_ite]

theorem sum_permuted {n : ℕ} (F : atArea n → ℝ) :
    (∑ u, ∑ b, F (shuffle b u)) = 2^n.sqrt * ∑ u, F u := by
  rw [sum_comm]
  simp only [Equiv.sum_comp _ F,sum_const,card_univ,nsmul_eq_mul,
    show (Fintype.card (Fin n.sqrt → Bool):ℝ) = 2^n.sqrt by simp]

theorem linear_mgf {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C)
    (F : atArea n → ℝ) (w : ℕ → ℝ) (hw : ∀ i, |w i| ≤ 1/2)
    (he : ∀ u b, F (shuffle b u) = linear u b w) :
    (∑ u, exp (F u)) ≤ C * partCount n * exp (momentCost * ∑ i : Fin n.sqrt, w i.val^2) := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^n.sqrt by positivity)
  rw [← sum_permuted (fun u => exp (F u))]
  simp only [he,linear,signed_mgf,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht := (paid_product (initial hc h) (fun i : Fin n.sqrt => w i.val) (fun i => hw _) univ).price n
  apply ht.trans_eq
  rw [mul_right_comm _ (exp (momentCost*_)),mul_assoc _ (exp _),← exp_add,
    neg_div,mul_assoc,← exp_add,← add_assoc,neg_add_cancel,zero_add]

#print axioms linear_mgf
end KiwiLean.R007.Switch.Pressure
