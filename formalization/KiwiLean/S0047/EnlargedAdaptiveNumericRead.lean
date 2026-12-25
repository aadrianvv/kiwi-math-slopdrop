import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Read geometric construction data and actual subset demand inequalities
from the bounded arithmetic code; the latter does not enumerate subsets.
For every subset of t colors, one common threshold majorizes its sum. -/
namespace KiwiLean.S0047.Adaptive
open OAI.Saxl ShortTail Finset
open scoped BigOperators

lemma sum_subset_upper (ds:List ℕ) (T:Finset (Fin ds.length)):
    (∑i∈T,ds.get i)≤prefixBound ds T.card:=by
  let b:=(heightsSorted ds).getD (T.card-1) 0
  have H:(∑i∈T,ds.get i)≤∑i∈T,(b+(ds.get i-b)):=Finset.sum_le_sum (fun i _=>by omega)
  rw [Finset.sum_add_distrib] at H
  have A:(∑i∈T,(ds.get i-b))≤∑i:Fin ds.length,(ds.get i-b):=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>Nat.zero_le _)
  have E:(∑i:Fin ds.length,(ds.get i-b))=(ds.map (·-b)).sum:=by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map ds (·-b))
  have C:(∑_i∈T,b)=b*T.card:=by simp [Nat.mul_comm]
  change (∑i∈T,ds.get i)≤b*T.card+(ds.map (·-b)).sum
  rw [C] at H;omega

lemma index_geometry_checked {m r d:ℕ} (good:numericM m=true) (rp:0<r) (ru:r≤radiusAll m)
    (dp:0<d) (du:d≤4):numericD m r d=true:=by
  have U:=List.all_eq_true.mp good (r-1) (List.mem_range.mpr (by omega))
  rw [show r-1+1=r by omega] at U
  have V:=List.all_eq_true.mp U (d-1) (List.mem_range.mpr (by omega))
  simpa only [show d-1+1=d by omega] using V

lemma q_geometry_checked {m r d q:ℕ} (good:numericD m r d=true)
    (rem:¬(1<d ∧ boundCols m r d+2*m+3<degree m r ∧
       (2*m+3)*boundCols m r d<(d-1)*chosenDepth m d*degree m r))
    (qp:0<q) (qu:q≤boundCols m r d/chosenDepth m d):
    3≤chosenDepth m d ∧ boundCols m r d<degree m r ∧ numericQ m r d q=true:=by
  unfold numericD at good
  simp only [ite_eq_right rem,Bool.and_eq_true,decide_eq_true_eq] at good
  have E:=List.all_eq_true.mp good.2 q (List.mem_range.mpr (by omega))
  exact ⟨good.1.1,good.1.2,by simpa only [ite_eq_right qp.ne'] using E⟩

lemma scalar_data {m r d q:ℕ} (good:numericQ m r d q=true):
    let k:=pivot m r d q;let a:=borrow m r d q;let j:=chosenDepth m d;let S:=boundCols m r d
    8≤k ∧ k≤m-2 ∧ 2*k+max (q+4) (S+5-2*m-(j-2)*q)≤triangle k ∧
    (r-a+4)*max 4 q≤4*(degree m r-S-r%2*q) ∧ (a=0 ∨ (4≤q ∧ 4≤j)):=by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp good).1

lemma actual_subset_cuts {m r d q:ℕ} (good:numericQ m r d q=true)
    (T:Finset (Fin (Demand.palette m (pivot m r d q) r).length)):
    let ds:=Demand.palette m (pivot m r d q) r
    upperWaste m r d q T.card≤∑i∈Tᶜ,ds.get i ∧
      (0<T.card→T.card≤q→(∑i∈T,ds.get i)≤lowerCut m r d q T.card):=by
  let ds:=Demand.palette m (pivot m r d q) r
  have th:T.card≤ds.length:=by simpa using T.card_le_univ
  have H:=Bool.and_eq_true_iff.mp good
  have R:=List.all_eq_true.mp H.2 T.card (List.mem_range.mpr (show T.card<ds.length+1 by omega))
  have rule:prefixBound ds T.card+upperWaste m r d q T.card≤ds.sum ∧
    (T.card=0 ∨ q<T.card ∨ prefixBound ds T.card≤lowerCut m r d q T.card):=of_decide_eq_true R
  have upper:=sum_subset_upper ds T
  have parts:=T.sum_add_sum_compl ds.get
  have full:(∑i:Fin ds.length,ds.get i)=ds.sum:=Demand.palette_as_fin ..
  rw [full] at parts
  constructor
  · change upperWaste m r d q T.card≤∑i∈Tᶜ,ds.get i
    exact Nat.le_of_add_le_add_left ((Nat.add_le_add_right upper _).trans (rule.1.trans_eq parts.symm))
  · intro nonempty short;exact upper.trans (by omega)
#print axioms actual_subset_cuts
end KiwiLean.S0047.Adaptive
