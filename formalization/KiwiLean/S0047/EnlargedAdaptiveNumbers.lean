import KiwiLean.S0047.EnlargedDemandPalette
/-! Exact scalar checks used only for the intermediate high-four-row
fallback. These are bounds, not a purported test of target partitions.
The physical allocation is a separate theorem. -/
namespace KiwiLean.S0047.Adaptive
open OAI.Saxl ShortTail
def insertHeight (x:ℕ):List ℕ→List ℕ
  | []=>[x]
  | y::v=>if y≤x then x::y::v else y::insertHeight x v
def heightsSorted:List ℕ→List ℕ
  | []=>[]
  | x::v=>insertHeight x (heightsSorted v)
def prefixBound (ds:List ℕ) (t:ℕ):ℕ:=
  let b:=(heightsSorted ds).getD (t-1) 0
  b*t+(ds.map (·-b)).sum
def chosenDepth (m d:ℕ):ℕ:=min 8 ((2*m-1-7-d)/d)
def boundCols (m r d:ℕ):ℕ:=2*r+3+chosenDepth m d*(d+1)
def degree (m r:ℕ):ℕ:=triangle m+2*r
def pivot (m r d q:ℕ):ℕ:=
  ((List.range (m+1)).find? (fun k=>8≤k ∧
    2*k+max (q+4) (boundCols m r d+5-2*m-(chosenDepth m d-2)*q)≤triangle k)).getD (m+1)
def borrow (m r d q:ℕ):ℕ:=
  if (r+4)*max 4 q≤4*(degree m r-boundCols m r d-r%2*q) then 0 else min r 8
def lowerCut (m r d q t:ℕ):ℕ:=
  let S:=boundCols m r d;let j:=chosenDepth m d;let a:=borrow m r d q
  let A:=triangle m+r+a-S-r%2*q
  let lead:=if a=0 then 0 else 2
  A/q*t+min t (A%q)+(j-2-lead)*t+min t (q-3)+min t (q-2)+
    (if a=0 then 0 else min t (q-a/2)+min t (q-(a+1)/2))
def upperWaste (m r d q t:ℕ):ℕ:=
  let S:=boundCols m r d;let j:=chosenDepth m d;let a:=borrow m r d q
  let odd:=r%2
  (if t+1<q then (r-a)/4*(q-4-t)+(2-odd)*(q-1-t)+(if t<4 then 6*(1-odd) else 0) else 0)+
  (if a=0 then 0 else (S-(j-1)*q-a/2-t)+(q-(a+1)/2-t))
def numericQ (m r d q:ℕ):Bool:=
  let k:=pivot m r d q;let a:=borrow m r d q;let ds:=Demand.palette m k r
  let S:=boundCols m r d;let j:=chosenDepth m d;let den:=max 4 q
  decide (8≤k ∧ k≤m-2 ∧ 2*k+max (q+4) (S+5-2*m-(j-2)*q)≤triangle k ∧
     (r-a+4)*den≤4*(degree m r-S-r%2*q) ∧ (a=0 ∨ (4≤q ∧ 4≤j))) &&
   (List.range (ds.length+1)).all fun t=>
     let P:=prefixBound ds t
     decide (P+upperWaste m r d q t≤ds.sum ∧ (t=0 ∨ q<t ∨ P≤lowerCut m r d q t))
def numericD (m r d:ℕ):Bool:=
  let j:=chosenDepth m d;let S:=boundCols m r d;let n:=degree m r
  decide (3≤j ∧ S<n) &&
    (if 1<d ∧ S+2*m+3<n ∧ (2*m+3)*S<(d-1)*j*n then true else
      (List.range (S/j+1)).all fun q=>if q=0 then true else numericQ m r d q)
def radiusAll (m:ℕ):ℕ:=if m%2=1 then (m-1)/2 else 3*m/2+2
def numericR (m r:ℕ):Bool:=(List.range 4).all fun d=>numericD m r (d+1)
def numericM (m:ℕ):Bool:=(List.range (radiusAll m)).all fun r=>numericR m (r+1)
end KiwiLean.S0047.Adaptive
