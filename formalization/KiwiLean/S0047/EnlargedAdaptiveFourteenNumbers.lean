import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck01
import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck04
import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck07
import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck10
import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck13
import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck16
import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck19
import KiwiLean.S0047.EnlargedAdaptiveFourteenCheck22
namespace KiwiLean.S0047.Adaptive
set_option maxHeartbeats 2000000 in
theorem fourteen_data (small:Bool) {r d:ℕ} (rp:0<r) (ru:r≤23) (dp:0<d) (du:d≤4):
    let j:=chosenDepth 14 d;let S:=boundCols 14 r d
    2≤j ∧ S<degree 14 r ∧ ∀q:ℕ,0<q→q≤S/j→
      obstructionFourteen small r d q=true ∨ allowFourteen small r d q=true ∨ numericQ 14 r d q=true:=by
  have B:(checkFourteenR false r && checkFourteenR true r)=true:=by
    by_cases h:r≤3
    · exact fourteen_checks_1_3 r (by omega) h
    by_cases h:r≤6
    · exact fourteen_checks_4_6 r (by omega) h
    by_cases h:r≤9
    · exact fourteen_checks_7_9 r (by omega) h
    by_cases h:r≤12
    · exact fourteen_checks_10_12 r (by omega) h
    by_cases h:r≤15
    · exact fourteen_checks_13_15 r (by omega) h
    by_cases h:r≤18
    · exact fourteen_checks_16_18 r (by omega) h
    by_cases h:r≤21
    · exact fourteen_checks_19_21 r (by omega) h
    exact fourteen_checks_22_23 r (by omega) ru
  obtain ⟨bf,bt⟩:=Bool.and_eq_true_iff.mp B
  have C:checkFourteenR small r=true:=by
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
#print axioms fourteen_data
end KiwiLean.S0047.Adaptive
