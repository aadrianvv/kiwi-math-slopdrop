import KiwiLean.S0012.SpineHighVisitAE
import KiwiLean.S0012.FlowProductBundle

/-! Literal forward nonterminal defect count and reverse high-weight count
are tied to the same legal path and the same subtree addresses. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem reverseWeights_getD_take (w : Tree→ℝ) (T : Tree) (v : Address) (j : ℕ)
    (hj : j≤v.length) : (reverseWeights w T v).getD j 0=w (below T (v.take (v.length-j))) := by
  induction v generalizing T j with
  | nil =>
    have he : j=0 := by simpa using hj
    subst j
    simp [reverseWeights]
  | cons i v ih =>
    by_cases h : j≤v.length
    · rw [reverseWeights,List.getD_append _ _ _ _ (by simp; omega),ih (below T [i]) j h,below_below]
      have e : (i::v).length-j=(v.length-j)+1 := by simp; omega
      rw [e]
      rfl
    · have e : j=(i::v).length := by simp at hj; simp; omega
      subst j
      rw [reverseWeights_last,Nat.sub_self,List.take_zero,below_nil]

theorem defectCount_take (D : Address→Prop) (v : Address) :
    defectCount D v=∑ k∈Finset.range v.length,if D (v.take k) then 1 else 0 := by
  induction v generalizing D with
  | nil => simp [defectCount]
  | cons i v ih =>
    rw [defectCount,ih,List.length_cons,Finset.sum_range_succ']
    simp only [List.take_zero,List.take_succ_cons]
    ac_rfl

theorem forward_high_count_le_reverse (w : Tree→ℝ) (R : ℝ) (T : Tree) (v : Address) :
    (∑ k∈Finset.range v.length,if R<w (below T (v.take k)) then 1 else 0)≤
      ((Finset.range (v.length+1)).filter (fun j=>R<(reverseWeights w T v).getD j 0)).card := by
  have hSum : (∑ k∈Finset.range (v.length+1),if R<w (below T (v.take k)) then (1:ℕ) else 0)=
    ∑ j∈Finset.range (v.length+1),if R<(reverseWeights w T v).getD j 0 then (1:ℕ) else 0 := by
    apply Finset.sum_bij (fun k _=>v.length-k)
    · intro k hk; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb he; have ha':=Finset.mem_range.mp ha; have hb':=Finset.mem_range.mp hb; omega
    · intro j hj
      refine ⟨v.length-j,Finset.mem_range.mpr (by omega),?_⟩
      have hh:=Finset.mem_range.mp hj
      omega
    · intro k hk
      have hh:=Finset.mem_range.mp hk
      rw [reverseWeights_getD_take w T v _ (by omega)]
      have ee : v.length-(v.length-k)=k := by omega
      rw [ee]
  rw [Finset.sum_boole (fun j=>R<(reverseWeights w T v).getD j 0) (Finset.range (v.length+1))] at hSum
  change (∑ k∈Finset.range (v.length+1),if R<w (below T (v.take k)) then (1:ℕ) else 0)=((Finset.range (v.length+1)).filter (fun j=>R<(reverseWeights w T v).getD j 0)).card at hSum
  rw [←hSum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) (fun _ _ _=>Nat.zero_le _)

theorem low_good_implies_low_outside (A : Set Tree) (w : Tree→ℝ) (R : ℝ)
    (T : Tree) (v : Address) :
    (∑ k∈Finset.range v.length, if below T (v.take k)∈({U|w U≤R}∩Aᶜ) then (0:ℕ) else 1) ≤
      defectCount (fun u=>below T u∈A) v+((Finset.range (v.length+1)).filter (fun j=>R<(reverseWeights w T v).getD j 0)).card := by
  rw [defectCount_take]
  refine le_trans ?_ (Nat.add_le_add_left (forward_high_count_le_reverse w R T v) _)
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  by_cases h : below T (v.take k)∈A <;> by_cases hw : R<w (below T (v.take k)) <;> simp [h,hw,not_lt.mp,not_le.mpr]

#print axioms reverseWeights_getD_take
#print axioms defectCount_take
#print axioms forward_high_count_le_reverse
#print axioms low_good_implies_low_outside
end
end KiwiLean.S0012
