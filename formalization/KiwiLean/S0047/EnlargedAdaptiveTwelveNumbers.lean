import KiwiLean.S0047.EnlargedAdaptiveTwelveCheck01
import KiwiLean.S0047.EnlargedAdaptiveTwelveCheck04
import KiwiLean.S0047.EnlargedAdaptiveTwelveCheck07
import KiwiLean.S0047.EnlargedAdaptiveTwelveCheck10
import KiwiLean.S0047.EnlargedAdaptiveTwelveCheck13
import KiwiLean.S0047.EnlargedAdaptiveTwelveCheck16
import KiwiLean.S0047.EnlargedAdaptiveTwelveCheck19
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 2000000 in
theorem twelve_data (small:Bool) {r d:ℕ} (rp:0<r) (ru:r≤20) (dp:0<d) (du:d≤4):
    let j:=chosenDepth 12 d;let S:=boundCols 12 r d
    2≤j ∧ S<degree 12 r ∧ ∀q:ℕ,0<q→q≤S/j→
      obstructionTwelve small r d q=true ∨ allowTwelve small r d q=true ∨ numericQ 12 r d q=true:=by
  have B:(checkTwelveR false r && checkTwelveR true r)=true:=by
    by_cases h:r≤3
    · exact twelve_checks_1_3 r (by omega) h
    by_cases h:r≤6
    · exact twelve_checks_4_6 r (by omega) h
    by_cases h:r≤9
    · exact twelve_checks_7_9 r (by omega) h
    by_cases h:r≤12
    · exact twelve_checks_10_12 r (by omega) h
    by_cases h:r≤15
    · exact twelve_checks_13_15 r (by omega) h
    by_cases h:r≤18
    · exact twelve_checks_16_18 r (by omega) h
    exact twelve_checks_19_20 r (by omega) ru
  obtain ⟨bf,bt⟩:=Bool.and_eq_true_iff.mp B
  have C:checkTwelveR small r=true:=by
    cases small with
    | false=>exact bf
    | true=>exact bt
  have D:=List.all_eq_true.mp C (d-1) (List.mem_range.mpr (by omega))
  simp only [show d-1+1=d by omega,Bool.and_eq_true,decide_eq_true_eq] at D
  refine ⟨D.1.1,D.1.2,?_⟩
  intro q qp b
  have E:=List.all_eq_true.mp D.2 q (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true,decide_eq_true_eq] at E
  rcases E with ((h|h)|h)|h
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
#print axioms twelve_data
end KiwiLean.S0047.Adaptive
