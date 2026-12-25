import KiwiLean.S0047.EnlargedAdaptiveNumbers
/-! Two exact scalar tests for the index-twelve nonhook band, retaining the actual fourth-column height at the second crossing. -/
namespace KiwiLean.S0047.Adaptive
def capTwelve (small:Bool):ℕ:=if small then 22 else 27
def twelveCritical : List (ℕ×ℕ) := [(11,10),(12,10),(13,9),(13,10),(13,11),(14,9),(14,10),(14,11),(15,9),(15,10),(15,11),(15,12),(16,9),(16,10),(16,11),(16,12),(17,9),(17,10),(17,11),(17,12),(17,13),(18,9),(18,10),(18,11),(18,12),(18,13),(19,9),(19,10),(19,11),(19,12),(19,13),(19,14),(20,9),(20,10),(20,11),(20,12),(20,13),(20,14)]
def allowTwelve (small:Bool) (r d q:ℕ):Bool:=
  if small then decide ((d=4 ∧ 14≤r) ∨ (d=3 ∧ (r,q)∈twelveCritical)) else decide (7≤q)
theorem critical_radius (r q:ℕ) (H:(r,q)∈twelveCritical):11≤r:=by
  have B:∀p∈twelveCritical,11≤p.1:=by decide
  exact B _ H
def obstructionTwelve (small:Bool) (r d q:ℕ):Bool:=
  let a:=d-1; let A:=capTwelve small;let j:=chosenDepth 12 d;let S:=boundCols 12 r d;let n:=degree 12 r
  decide (0<a ∧ ((S+A<n ∧ A*S<a*j*n) ∨ S+A+(q-a)*(A/a)<n+j*q))
def checkTwelveR (small:Bool) (r:ℕ):Bool:=
  (List.range 4).all fun d0=>
    let d:=d0+1;let j:=chosenDepth 12 d;let S:=boundCols 12 r d
    decide (2≤j ∧ S<degree 12 r) &&
      (List.range (S/j+1)).all fun q=>decide (q=0) || obstructionTwelve small r d q ||
        allowTwelve small r d q || numericQ 12 r d q
end KiwiLean.S0047.Adaptive
