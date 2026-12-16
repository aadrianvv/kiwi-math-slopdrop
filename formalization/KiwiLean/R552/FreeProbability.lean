import KiwiLean.R552.GibbsSums
import KiwiLean.R552.CubicLocalSlack

/-! # Lower vacancy probabilities from actual finite matching insertions

Conditioning on a prescribed free set preserves the same one-edge
insertion relation. No independence of free vertices is asserted.
-/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
def freeTest (A : Finset V) (M : Finset (Sym2 V)) : ℝ := if A ⊆ free M then 1 else 0

omit [DecidableRel G.Adj] in
def freeProbability (x : ℝ) (A : Finset V) : ℝ := gibbsMean G x (freeTest A)

omit [DecidableRel G.Adj] in
theorem freeProbability_nonneg {x : ℝ} (hx : 0 ≤ x) (A : Finset V) :
    0 ≤ freeProbability G x A :=
  gibbsMean_nonneg G hx fun _ => by unfold freeTest; split <;> norm_num

omit [DecidableRel G.Adj] in
@[simp] theorem freeProbability_empty {x : ℝ} (hx : 0 ≤ x) :
    freeProbability G x ∅ = 1 := by
  unfold freeProbability
  rw [show (freeTest (V := V) ∅) = (fun _ => 1) by funext M; simp [freeTest]]
  exact gibbsMean_one G hx

private theorem tested_free_partition (M : Matching G) (A : Finset V) (u : V) :
    freeTest A M.1 =
      freeTest (insert u A) M.1 +
        ∑ v ∈ G.neighborFinset u, (if s(u,v) ∈ M.1 then freeTest A M.1 else 0) := by
  have hins : (insert u A) ⊆ free M.1 ↔ u ∈ free M.1 ∧ A ⊆ free M.1 :=
    Finset.insert_subset_iff
  by_cases ha : A ⊆ free M.1
  · by_cases hu : u ∈ free M.1
    · have hno (v : V) : s(u,v) ∉ M.1 :=
        fun hv => mem_free.mp hu _ hv (Sym2.mem_iff.mpr (Or.inl rfl))
      simp only [freeTest,hins,ha,hu,hno,true_and,ite_true,ite_false,Finset.sum_const_zero,add_zero]
    · have hcv : u ∈ covered M.1 := by
        simpa [free] using hu
      obtain ⟨e,he,huE⟩ := mem_covered.mp hcv
      obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp huE
      have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (M.2.1 _ he)
      have hsum : ∑ w ∈ G.neighborFinset u, (if s(u,w) ∈ M.1 then freeTest A M.1 else 0) =
          freeTest A M.1 := calc
        _ = (if s(u,v) ∈ M.1 then freeTest A M.1 else 0) := by
          apply Finset.sum_eq_single v
          · intro w _ hvw
            have hno : s(u,w) ∉ M.1 := by
              intro hw
              have hh := M.2.eq_of_incident hw he (v := u)
                (Sym2.mem_iff.mpr (Or.inl rfl)) (Sym2.mem_iff.mpr (Or.inl rfl))
              rcases Sym2.eq_iff.mp hh with hh | hh
              · exact hvw hh.2
              · exact hvw (hh.2.trans hh.1)
            simp [hno]
          · exact fun h => (h hv).elim
        _ = _ := by simp [he]
      rw [hsum]
      simp only [freeTest,hins,hu,false_and,ite_false,zero_add]
  · have hn : ¬ insert u A ⊆ free M.1 := fun h => ha ((hins.mp h).2)
    simp only [freeTest,ha,hn,ite_false,ite_self,Finset.sum_const_zero,add_zero]

theorem freeProbability_conditioning_identity (x : ℝ) (A : Finset V) (u : V) :
    freeProbability G x A = freeProbability G x (insert u A) +
      ∑ v ∈ G.neighborFinset u,
        gibbsMean G x (fun M => if s(u,v) ∈ M then freeTest A M else 0) := by
  unfold freeProbability
  rw [← gibbsMean_sum,← gibbsMean_add]
  exact gibbsMean_congr G x (fun M => tested_free_partition G M A u)

private theorem addfree_test_le (A : Finset V) (u v : V)
    (M : Finset (Sym2 V)) :
    (if u ∈ free M ∧ v ∈ free M then freeTest A (insert s(u,v) M) else 0) ≤
      freeTest (insert u A) M := by
  have hn : 0 ≤ freeTest (insert u A) M := by unfold freeTest; split <;> norm_num
  by_cases huv : u ∈ free M ∧ v ∈ free M
  · simp only [huv.1,huv.2,true_and,ite_true]
    by_cases hA : A ⊆ free (insert s(u,v) M)
    · have he : insert u A ⊆ free M :=
        Finset.insert_subset_iff.mpr ⟨huv.1,hA.trans (by rw [free_insert]; exact Finset.sdiff_subset)⟩
      simp only [freeTest,hA,he,ite_true,le_refl]
    · rw [show freeTest A (insert s(u,v) M) = 0 from by simp only [freeTest,hA,ite_false]]
      exact hn
  · simp only [huv,ite_false]
    exact hn

/-- Adding a prescribed vacant vertex costs at most 1+x times its degree. -/
theorem freeProbability_add_vertex {x : ℝ} (hx : 0 ≤ x) (A : Finset V) (u : V) :
    freeProbability G x A ≤ (1+x*(G.degree u : ℝ)) * freeProbability G x (insert u A) := by
  have hsum : ∑ v ∈ G.neighborFinset u,
        gibbsMean G x (fun M => if s(u,v) ∈ M then freeTest A M else 0) ≤
      ∑ _v ∈ G.neighborFinset u, x * freeProbability G x (insert u A) := by
    refine Finset.sum_le_sum fun v hv => ?_
    rw [gibbsMean_insert G ((G.mem_neighborFinset u v).mp hv) x (freeTest A)]
    exact mul_le_mul_of_nonneg_left (gibbsMean_mono G hx (fun M => addfree_test_le A u v M.1)) hx
  rw [Finset.sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree] at hsum
  rw [freeProbability_conditioning_identity G x A u]
  linarith

/-- The probability that a fixed set of b vertices is free is at least
(1+x d)^(-b), for an actual graph with maximum degree at most d. -/
theorem freeProbability_ge {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hD : ∀ u, G.degree u ≤ d)
    (A : Finset V) :
    ((1+x*d)⁻¹)^A.card ≤ freeProbability G x A := by
  let c : ℝ := 1+x*d
  have hc : 0 < c := by dsimp [c]; positivity
  change c⁻¹ ^ A.card ≤ _
  induction A using Finset.induction_on with
  | empty => simp [freeProbability_empty G hx]
  | insert u A hu ih =>
    rw [Finset.card_insert_of_notMem hu,pow_succ']
    have hv := freeProbability_add_vertex G hx A u
    have H : (1+x*(G.degree u:ℝ)) ≤ c := by
      dsimp [c]
      have hd' : (G.degree u:ℝ) ≤ d := by exact_mod_cast hD u
      exact add_le_add_right (mul_le_mul_of_nonneg_left hd' hx) _
    have hb := hv.trans (mul_le_mul_of_nonneg_right H (freeProbability_nonneg G hx _))
    exact (mul_le_mul_of_nonneg_left (ih.trans hb) (inv_nonneg.mpr hc.le)).trans_eq (by
      rw [← mul_assoc,inv_mul_cancel₀ hc.ne',one_mul])

#print axioms freeProbability_ge

end KiwiLean.R552
