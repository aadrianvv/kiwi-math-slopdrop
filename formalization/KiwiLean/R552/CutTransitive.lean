import KiwiLean.R552.RowCut

/-!
# Transitivity of the majority codegree relation

For every w in the majority cut of a, the distance d−c(a,b) of
a related pair is bounded by the two rounding errors at w. This
works even if w is outside the cut of b: then c(a,b) itself is
bounded by those errors. It avoids auxiliary choices of witnesses.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ}

lemma common_triangle (hr : G.IsRegularOfDegree d) (a b w : V) :
    common G a w + common G b w ≤ d + common G a b := by
  have he : (d:ℝ) = ∑ z, if G.Adj w z then 1 else 0 := by
    have hu : univ.filter (G.Adj w) = G.neighborFinset w := by ext; simp
    rw [sum_boole,hu,G.card_neighborFinset_eq_degree,hr.degree_eq]
  rw [common_ite,common_ite,common_ite,he,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases ha : G.Adj a z <;> by_cases hb : G.Adj b z <;> by_cases hw : G.Adj w z <;>
    norm_num [ha,hb,hw]

lemma cut_self (hr : G.IsRegularOfDegree d) (hd : 0 < (d:ℝ)) (a : V) : a ∈ cut G d a := by
  rw [mem_cut,common,inter_self,G.card_neighborFinset_eq_degree,hr.degree_eq]
  linarith

lemma pair_loss (hr : G.IsRegularOfDegree d) {a b w : V} (hab : b ∈ cut G d a)
    (haw : w ∈ cut G d a) : d - common G a b ≤ loss G d a w + loss G d b w := by
  rw [loss,ite_eq_left haw,loss]
  by_cases h : w ∈ cut G d b
  · rw [ite_eq_left h]
    linarith [common_triangle G hr a b w]
  · rw [ite_eq_right h]
    have he := common_triangle G hr b w a
    rw [common_symm G a b,common_symm G a w] at he
    linarith [(mem_cut G).mp hab]

theorem cut_close (hr : G.IsRegularOfDegree d) (hd : 0 < (d:ℝ))
    {a b : V} (ha : Good G d a) (hb : Good G d b) (hab : b ∈ cut G d a) :
    99 * d ≤ (100:ℝ) * common G a b := by
  have hh : ((cut G d a).card : ℝ) * (d - common G a b) ≤ rowLoss G d a + rowLoss G d b := by
    have hi := sum_le_sum (s := cut G d a) fun _ hw => pair_loss G hr hab hw
    rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hi
    exact hi.trans (add_le_add
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => loss_nonneg G hr a w)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => loss_nonneg G hr b w))
  have hs := mul_le_mul_of_nonneg_right (good_cut G hr hd ha).1
    (sub_nonneg.mpr (common_le G hr a b))
  apply le_of_mul_le_mul_left _ hd
  linarith [good_loss G hr hd ha,good_loss G hr hd hb,sq_nonneg (d:ℝ)]

theorem cut_trans (hr : G.IsRegularOfDegree d) (hd : 0 < (d:ℝ))
    {a b w : V} (ha : Good G d a) (hb : Good G d b) (hw : Good G d w)
    (hab : b ∈ cut G d a) (hbw : w ∈ cut G d b) : w ∈ cut G d a := by
  have h := common_triangle G hr a w b
  rw [common_symm G b w] at h
  rw [mem_cut]
  linarith [cut_close G hr hd ha hb hab,cut_close G hr hd hb hw hbw]

#print axioms cut_close
#print axioms cut_trans
end KiwiLean.R552.Rounding
