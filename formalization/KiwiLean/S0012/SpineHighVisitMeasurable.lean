import KiwiLean.S0012.SpineHighVisitRate
import KiwiLean.S0012.SpineExponentialAE
import Mathlib.Tactic.FunProp

/-! The finite high-state visit mass is actually a measurable function of
the iid Ulam table, so its annealed rate is an almost-sure rate. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem measurable_reverseWeight_getD (w : Tree→ℝ) (hw : Measurable w)
    (v : Address) (j : ℕ) : Measurable (fun T=> (reverseWeights w T v).getD j 0) := by
  induction v generalizing j with
  | nil =>
    cases j with
    | zero => simpa [reverseWeights] using hw
    | succ j => simp [reverseWeights,List.getD_eq_getElem?_getD]
  | cons i v ih =>
    by_cases hj : j<v.length+1
    · have E (T : Tree) : (reverseWeights w T (i::v)).getD j 0=(reverseWeights w (below T [i]) v).getD j 0 := by
        rw [reverseWeights,List.getD_append _ _ _ _ (by simpa using hj)]
      simp_rw [E]
      exact (ih j).comp (measurable_below [i])
    · have E (T : Tree) : (reverseWeights w T (i::v)).getD j 0=if j=v.length+1 then w T else 0 := by
        rw [reverseWeights,List.getD_append_right _ _ _ _ (by simpa using le_of_not_gt hj),reverseWeights_length]
        by_cases h : j=v.length+1
        · simp [h]
        · have hh : 0<j-(v.length+1) := Nat.sub_pos_of_lt (lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm h))
          obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hh.ne'
          simp [h,hk,List.getD_eq_getElem?_getD]
      simp_rw [E]
      by_cases h : j=v.length+1 <;> simp [h,hw]

theorem measurable_spinePathMass (w : Tree→ℝ) (hw : Measurable w) (m : ℝ≥0∞)
    (v : Address) : Measurable (fun T=>spinePathMass w m T v) := by
  induction v with
  | nil => simp [spinePathMass]
  | cons i v ih =>
    unfold spinePathMass
    exact (((hw.comp (measurable_below [i])).ennreal_ofReal.div (measurable_const.mul hw.ennreal_ofReal)).mul
      (ih.comp (measurable_below [i])))

theorem measurable_highVisitMass (w : Tree→ℝ) (hw : Measurable w)
    (m R u : ℝ) (n : ℕ) : Measurable (highVisitMass w m R u n) := by
  let E (v : Address) (T : Tree) : Prop :=
    u*((n+1:ℕ):ℝ)≤(((Finset.range (n+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card:ℝ)
  let cnt (v : Address) (T : Tree) : ℝ := ((Finset.range (n+1)).filter fun i=>R<(reverseWeights w T v).getD i 0).card
  have hc (v : Address) : Measurable (cnt v) := by
    have H (T : Tree) : cnt v T=∑ i∈Finset.range (n+1),if R<(reverseWeights w T v).getD i 0 then (1:ℝ) else 0 := by
      unfold cnt
      rw [Finset.sum_boole]
    rw [show cnt v=(fun T=>∑ i∈Finset.range (n+1),if R<(reverseWeights w T v).getD i 0 then (1:ℝ) else 0) from funext H]
    exact Finset.measurable_sum _ fun i _=>measurable_const.ite (measurableSet_lt measurable_const (measurable_reverseWeight_getD w hw v i)) measurable_const
  have hE (v : Address) : MeasurableSet {T|E v T} := measurableSet_le measurable_const (hc v)
  let K (A : Finset Address) (T : Tree) := ∑ v∈A,if E v T then spinePathMass w (ENNReal.ofReal m) T v else 0
  have Kmeas (A : Finset Address) : Measurable (K A) := Finset.measurable_sum _ fun v _=>
    (measurable_spinePathMass w hw _ v).ite (hE v) measurable_const
  have eq (T : Tree) : highVisitMass w m R u n T=K (level T n) T := by
    unfold highVisitMass K
    rw [Finset.sum_filter]
  intro S hS
  have eqPre : highVisitMass w m R u n ⁻¹' S=⋃ A : Finset Address,{T|level T n=A}∩{T|K A T∈S} := by
    ext T
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq,eq]
    exact ⟨fun h=>⟨level T n,rfl,h⟩,fun ⟨A,hA,hK⟩=>hA.symm ▸ hK⟩
  rw [eqPre]
  exact MeasurableSet.iUnion fun A=>(measurableSet_level_eq n A).inter (Kmeas A hS)

#print axioms measurable_highVisitMass
end
end KiwiLean.S0012
