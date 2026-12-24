import KiwiLean.R411.NearNodal
import Mathlib.Algebra.BigOperators.Field

/-! # Comparison of the nodal product at two different times

A pointwise supporting line for the reciprocal, followed by AM–GM,
gives the exact power decay from any earlier point. This also handles
the end of the interval without estimating a logarithmic derivative
of the full remainder.
-/

noncomputable section
namespace KiwiLean.R411.Nodes
open Real Finset

variable {ι : Type*} [Fintype ι] {u : ι → ℝ} {B t s : ℝ}

theorem psi_lower (mean : ∑ i, u i = Fintype.card ι * B)
    (hu : ∀ i, t < u i) (hB : t < B) :
    (Fintype.card ι:ℝ)/(B-t) ≤ psi u t := by
  have tang (i : ι) : 1/(B-t) + (B-u i)/(B-t)^2 ≤ 1/(u i-t) := by
    have d := sub_pos.mpr hB
    have e := sub_pos.mpr (hu i)
    field_simp
    nlinarith [sq_nonneg (u i-B)]
  refine le_trans ?_ (Finset.sum_le_sum (s := univ) (fun i _ => tang i))
  rw [sum_add_distrib,sum_const,← sum_div,sum_sub_distrib,mean,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem psi_mono (hu : ∀ i, t < u i) (h : s ≤ t) : psi u s ≤ psi u t :=
  Finset.sum_le_sum fun i _ =>
    one_div_le_one_div_of_le (sub_pos.mpr (hu i)) (sub_le_sub_left h _)

private theorem prod_arith (x : ι → ℝ) (xp : ∀ i, 0 ≤ x i) {b : ℝ} (bp : 0 < b)
    (sum : ∑ i, x i ≤ Fintype.card ι * b) : ∏ i, x i ≤ b^Fintype.card ι := by
  have h : ∑ i, (x i/b-1) ≤ 0 := by
    rw [sum_sub_distrib,← sum_div, sum_const,card_univ,nsmul_eq_mul,mul_one,sub_nonpos]
    exact (div_le_iff₀ bp).mpr sum
  have e := exp_le_one_iff.mpr h
  rw [exp_sum] at e
  have p := Finset.prod_le_prod₀ (s := univ) (f := fun i => x i/b)
    (fun i _ => div_nonneg (xp i) bp.le) (fun i _ => by
      exact show x i/b ≤ exp (x i/b-1) by linarith [Real.add_one_le_exp (x i/b-1)])
  rw [prod_div_distrib,prod_const,card_univ] at p
  exact (div_le_one (by positivity)).mp (p.trans e)

theorem Q_decay (mean : ∑ i, u i = Fintype.card ι * B) (hs : 0 ≤ s)
    (st : s ≤ t) (hu : ∀ i, t < u i) (hB : t < B) :
    Q u t ≤ Q u s * ((B-t)/(B-s))^Fintype.card ι := by
  have hbs := sub_pos.mpr (st.trans_lt hB)
  have hbt := sub_pos.mpr hB
  have ht := hs.trans st
  have lower := psi_lower mean (fun i => st.trans_lt (hu i)) (st.trans_lt hB)
  let x (i : ι) := 1 - (t-s) * (1/(u i-s))
  have eq (i : ι) : x i = (u i-t)/(u i-s) := by
    have h := sub_pos.mpr (st.trans_lt (hu i))
    unfold x
    field_simp
    ring
  have xp (i : ι) : 0 ≤ x i := by
    rw [eq]
    exact div_nonneg (sub_nonneg.mpr (hu i).le) (sub_nonneg.mpr (st.trans (hu i).le))
  have sum : ∑ i, x i ≤ Fintype.card ι * ((B-t)/(B-s)) := by
    unfold x
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
    unfold psi at lower
    refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left lower (sub_nonneg.mpr st)) _) ?_
    exact le_of_eq (by field_simp; ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prod_arith x xp (div_pos hbt hbs) sum)
    (positive hs (fun i => st.trans_lt (hu i))).le)
  unfold Q
  rw [← prod_mul_distrib]
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  have p := ht.trans_lt (hu i)
  have q := sub_pos.mpr (st.trans_lt (hu i))
  rw [eq]
  field_simp

#print axioms Q_decay
end KiwiLean.R411.Nodes
