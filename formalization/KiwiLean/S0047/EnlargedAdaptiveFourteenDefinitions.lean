import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! The two exact m=14 finite arithmetic passes. The second pass
requires lower loss from the two actual tall reserved columns. The
only exceptional scalar triple that still needs a physical proof
has d=3; the six active columns handle this case uniformly. -/
namespace KiwiLean.S0047.Adaptive
def capFourteen (small:Bool):ℕ:=if small then 26 else 31
def allowFourteen (small:Bool) (_r d q:ℕ):Bool:=
  if small then decide (d=3) else decide (7≤q)
def obstructionFourteen (small:Bool) (r d q:ℕ):Bool:=
  let a:=d-1; let A:=capFourteen small;let j:=chosenDepth 14 d;let S:=boundCols 14 r d;let n:=degree 14 r
  decide (0<a ∧ ((S+A<n ∧ A*S<a*j*n) ∨ S+A+(q-a)*(A/a)<n+j*q))
def checkFourteenR (small:Bool) (r:ℕ):Bool:=
  (List.range 4).all fun d0=>
    let d:=d0+1;let j:=chosenDepth 14 d;let S:=boundCols 14 r d
    decide (2≤j ∧ S<degree 14 r) &&
      (List.range (S/j+1)).all fun q=>decide (q=0) || obstructionFourteen small r d q ||
        allowFourteen small r d q || numericQ 14 r d q
end KiwiLean.S0047.Adaptive
