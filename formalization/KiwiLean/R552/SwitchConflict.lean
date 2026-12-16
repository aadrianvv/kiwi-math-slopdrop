import KiwiLean.R552.ScaledConflict
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A finite obstruction on the actual Gibbs law

After a minimum-edit relabeling and choice of high activity, isolated
vacancies and bounded-gap pairs cannot both be scarce if the log
discrepancy is small relative to the edit count.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Rounding

variable {q d : ℕ} {G : SimpleGraph (Vert q d)} [DecidableRel G.Adj]
    {B : Finset (Vert q d)} {K : ℕ} {ε x P I : ℝ}

omit [DecidableRel G.Adj] in
lemma wrong_as_edits (G : SimpleGraph (Vert q d)) (hd : 0 < d) :
    ((wrong G).card:ℝ) = edits G*d :=
  (div_mul_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity)).symm

lemma free_load_le (hr : G.IsRegularOfDegree d) (hd : 0 < d) (hx : 0 < x)
    (hi : gibbsMean G x (isolatedFreeCount G) ≤ I) :
    gibbsMean G x (freeLoad G) ≤ 2*(edits G*d)/x + d*I := by
  have hh := gibbsMean_weightedFree_le G hx (load G) (load_nonneg G) (load_le G hr)
  rw [load_sum,wrong_as_edits G hd] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity)) _)

omit [DecidableRel G.Adj] in
lemma selected_small (hd : 0 < d) (hx : 0 < x)
    (hD : logDiscrepancy G q d x ≤ edits G) :
    gibbsMean G x (selectedCount G) ≤ 10*edits G := by
  have he : Real.exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    exact (mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
      (Real.exp_pos _).le (by norm_num)).trans (by norm_num)
  have hn : 0 ≤ edits G := by unfold edits; positivity
  linarith only [mul_le_mul_of_nonneg_right he hn,hD,mean_selected G hd hx.le]

theorem switch_conflict (hr : G.IsRegularOfDegree d) (hm : minimizes G (Equiv.refl _))
    (s : Scale d (edits G) P x K B.card I)
    (he : 0 ≤ ε) (he' : 1000000*ε ≤ 1) (hb : 10000*ε*B.card ≤ edits G)
    (hg : ∀ a ∉ B, load G a ≤ ε*d)
    (hD : logDiscrepancy G q d x ≤ edits G)
    (hi : gibbsMean G x (isolatedFreeCount G) ≤ I)
    (hu : gibbsMean G x (boundedGapCount G (K+3)) * P^9 ≤ 1) : False := by
  have hx := s.activity
  have hd : 0 < d := by exact_mod_cast s.degree
  have hk : 0 < K := by exact_mod_cast s.cap_pos
  have hv (S : Finset (Vert q d)) : vacancyMean G x S ≤ (S.card:ℝ)/x + I :=
    (vacancyMean_le_isolated G hx S).trans (add_le_add_right hi _)
  have hy (S : Finset (Vert q d)) (hs : S.card ≤ 2*d) : vacancyMean G x S ≤ 3*P := by
    have hc : (S.card:ℝ) ≤ 2*d := by exact_mod_cast hs
    have hh := div_le_div_of_nonneg_right hc hx.le
    rw [mul_div_assoc] at hh
    have ht := s.pow_iso (show 0 ≤ 20 by decide)
    rw [pow_zero,mul_one] at ht
    linarith only [ht,s.one,hh,s.inv_activity,hv S]
  have hB : 2*B.card ≤ d := by exact_mod_cast s.bad_size
  have hs := skew_budget hr hm hd hB hx.le K
  have ht := local_mean hr hx.le s.cap_pos (mul_nonneg (by norm_num) s.pos.le) hy B
  rw [wrong_as_edits G hd] at ht hs
  have hl := loss_mean hr he hg hx.le hk (L := 3*P) (fun a =>
    hy (G.neighborFinset a) (by rw [G.card_neighborFinset_eq_degree,hr.degree_eq]; omega))
  have hm₀ : 0 ≤ vacancyMean G x B :=
    gibbsMean_nonneg G hx.le (fun _ => vacancy_nonneg _ _)
  have hu₀ : 0 ≤ gibbsMean G x (boundedGapCount G (K+3)) :=
    gibbsMean_nonneg G hx.le (fun _ => Nat.cast_nonneg _)
  have hp₀ : 0 ≤ gibbsMean G x (skewTest K) :=
    gibbsMean_nonneg G hx.le (fun _ => skew_nonneg _ _)
  exact s.conflict hm₀ (hv B) (free_load_le hr hd hx hi) (selected_small hd hx hD)
    he he' hb hu₀ hu hp₀ (detect_skew hr hx.le K) hl ht hs

#print axioms switch_conflict
end KiwiLean.R552.High
