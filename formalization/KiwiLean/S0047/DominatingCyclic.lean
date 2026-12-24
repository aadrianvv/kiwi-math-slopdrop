import KiwiLean.S0047.SignedHorizontalCut
import KiwiLean.S0047.StaircaseOrdinary

/-! Every label dominating the staircase itself is supplied by the actual symmetric
cyclic span. In particular every one- or two-row target is in the positive cyclic
sector, at every nonzero level. This proves a uniform boundary family. -/
namespace KiwiLean.S0047.Cut
noncomputable section
open OAI.Saxl

private lemma stair_prefix_shift (m k : ℕ) :
    rowPrefix (staircase (m+1)) (k+1) = m+1+rowPrefix (staircase m) k := by
  induction k with
  | zero => simp [rowPrefix,staircase_rowLen]
  | succ k ih =>
    rw [rowPrefix_succ,ih,rowPrefix_succ (staircase m)]
    simp only [staircase_rowLen]
    omega

private lemma stair_prefix_mono (m k : ℕ) : rowPrefix (staircase m) k ≤ rowPrefix (staircase (m+1)) k := by
  apply Finset.sum_le_sum
  intro i _
  simp only [staircase_rowLen]
  omega

private theorem dominating_remove (m : ℕ) (μ : YoungDiagram) (hd : Dominates μ (staircase (m+1))) :
    m+1 ≤ μ.rowLen 0 ∧ Dominates (stripRemove μ (m+1)) (staircase m) := by
  have hw := hd 1
  simp only [rowPrefix,Finset.sum_range_one,staircase_rowLen,Nat.sub_zero] at hw
  refine ⟨hw,?_⟩
  intro k
  have hr := stripRemove_prefix μ (m+1) k
  rw [min_eq_left hw] at hr
  have h₀ := (stair_prefix_mono m k).trans (hd k)
  have h₁ := hd (k+1)
  rw [stair_prefix_shift,rowPrefix_succ] at h₁
  omega

theorem dominating_symmetric_cyclic (m : ℕ) (hm : 1 ≤ m) {μ : YoungDiagram}
    (t : Tableau (staircase m).card μ) (hd : Dominates μ (staircase m)) : HasSignedCyclic t true := by
  induction m generalizing μ with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      obtain h | h := every_staircase_cyclic_some_sign 1 (by decide) t
      · exact h
      · obtain ⟨f,hf⟩ := h
        exfalso; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext
        intro x; apply Subtype.ext
        have hprod : (staircase 1).colLen 0 * (staircase 1).colLen 0 = 1 := by simp [staircase_colLen]
        have e : pairFlip _ _ (f x).val = (f x).val := by
          funext w; change (f x).val (swapWord w) = (f x).val w
          apply congrArg (fun w => (f x).val w); funext i; apply Fin.ext
          have a := (swapWord w i).isLt; have b := (w i).isLt
          omega
        have E := Module.End.mem_eigenspace_iff.mp (f x).property.2
        change pairFlip _ _ (f x).val = flipSign ℂ false • (f x).val at E
        rw [e] at E
        funext w
        have D := congrFun E w
        change (f x).val w = 0
        simp only [flipSign,Bool.false_eq_true,ite_false,neg_one_smul,Pi.neg_apply] at D
        linear_combination D/2
    · obtain ⟨hw,hν⟩ := dominating_remove m μ hd
      have hμ : μ.card = (staircase (m+1)).card := by
        simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr t).symm
      have hc := stripRemove_card μ (m+1)
      rw [min_eq_left hw,hμ,staircase_card_succ] at hc
      let r := canonicalTableau _ (show (stripRemove μ (m+1)).card = (staircase m).card by omega)
      exact signed_horizontal_cut m t r (stripRemove_horizontal _ _) true (ih (by omega) r hν)

theorem two_row_symmetric_cyclic (m : ℕ) (hm : 1 ≤ m) {μ : YoungDiagram}
    (t : Tableau (staircase m).card μ) (h₂ : μ.colLen 0 ≤ 2) : HasSignedCyclic t true := by
  apply dominating_symmetric_cyclic m hm t
  have hμ : μ.card = (staircase m).card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr t).symm
  have hw : m ≤ μ.rowLen 0 := by
    have H := rowPrefix_eq_card μ h₂
    simp only [rowPrefix,Finset.sum_range_succ,Finset.sum_range_zero,zero_add] at H
    have J := μ.rowLen_anti 0 1 (by decide)
    have N := staircase_card_double m
    by_contra he
    have h : 4*m ≤ m*(m+1)+2 := by
      cases m with
      | zero => decide
      | succ m => cases m with
        | zero => decide
        | succ m => nlinarith
    omega
  intro k
  rcases k with _ | k
  · simp [rowPrefix]
  rcases k with _ | k
  · change rowPrefix (staircase m) 1 ≤ rowPrefix μ 1
    simpa only [rowPrefix,Finset.sum_range_one,staircase_rowLen,Nat.sub_zero] using hw
  · rw [rowPrefix_eq_card μ (by omega),hμ]
    exact rowPrefix_le_card _ _

#print axioms dominating_symmetric_cyclic
#print axioms two_row_symmetric_cyclic
end
end KiwiLean.S0047.Cut
