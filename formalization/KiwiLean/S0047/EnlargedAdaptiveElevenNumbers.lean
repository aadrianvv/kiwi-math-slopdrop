import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! The two exact m=11 finite arithmetic passes. The second pass
requires lower loss from the two actual tall reserved columns. The
only exceptional scalar triple that still needs a physical proof
is r=5, d=3, q=8. -/
namespace KiwiLean.S0047.Adaptive
def capEleven (small:Bool):ℕ:=if small then 20 else 25
def allowEleven (small:Bool) (r d q:ℕ):Bool:=
  if small then decide (r=5 ∧ d=3 ∧ q=8) else decide (7≤q)
def obstructionEleven (small:Bool) (r d q:ℕ):Bool:=
  let a:=d-1; let A:=capEleven small;let j:=chosenDepth 11 d;let S:=boundCols 11 r d;let n:=degree 11 r
  decide (0<a ∧ ((S+A<n ∧ A*S<a*j*n) ∨ S+A+(q-a)*(A/a)<n+j*q))
def checkElevenR (small:Bool) (r:ℕ):Bool:=
  (List.range 4).all fun d0=>
    let d:=d0+1;let j:=chosenDepth 11 d;let S:=boundCols 11 r d
    decide (2≤j ∧ S<degree 11 r) &&
      (List.range (S/j+1)).all fun q=>decide (q=0) || obstructionEleven small r d q ||
        allowEleven small r d q || numericQ 11 r d q
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem eleven_receipt : (List.range 5).all (fun t=>checkElevenR false (t+1) && checkElevenR true (t+1))=true:=by
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem eleven_data (small:Bool) {r d:ℕ} (rp:0<r) (ru:r≤5) (dp:0<d) (du:d≤4):
    let j:=chosenDepth 11 d;let S:=boundCols 11 r d
    2≤j ∧ S<degree 11 r ∧ ∀q:ℕ,0<q→q≤S/j→
      obstructionEleven small r d q=true ∨ allowEleven small r d q=true ∨ numericQ 11 r d q=true:=by
  have B:=List.all_eq_true.mp eleven_receipt (r-1) (List.mem_range.mpr (by omega))
  rw [show r-1+1=r by omega] at B
  change (checkElevenR false r && checkElevenR true r)=true at B
  obtain ⟨bf,bt⟩:=Bool.and_eq_true_iff.mp B
  have C:checkElevenR small r=true:=by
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
#print axioms eleven_data
end KiwiLean.S0047.Adaptive
