import KiwiLean.S0047.EnlargedDemandPalette

/-! Compact finite arithmetic in the medium-index regime, specific to the
Bessenrodt–Bowman enlarged witness. The bottom k is the explicit
floor(m/4)+10; it is not necessary to certify a minimization. A six-full-
column lower bound settles all but 15 of the positive (m,r) pairs.
Only (22,35) uses the precise sorted palette instead of (m-2)t.
The certificate is evaluated in Lean's kernel, not by native_decide. -/
namespace KiwiLean.S0047.ShortTail.Medium
open OAI.Saxl

def radius (m:ℕ) := if m%2=0 then (3*m+4)/2 else (m-1)/2
def bottom (m:ℕ) := m/4+10
def heightBound (r:ℕ) := (2*r+43)/8
def colours (m:ℕ) := 2*m-2*bottom m-(m-bottom m-2)%2
def sorted22 : List ℕ := [20,19,19,19,16,10,10,10,9,9,9,9,8]

theorem explicit22 : Demand.palette 22 (bottom 22) 35 = [10,10,10,9,9,9,9,8,16,20,19,19,19] :=by decide +kernel

def demandBound (m r t:ℕ) := if m=22 ∧ r=35 then (sorted22.take t).sum else (m-2)*t
def upperWaste (r p t:ℕ) := r/4*(p-4-t)+(2-r%2)*(p-1-t)+6*(1-r%2)
def ceilDiv (n d:ℕ) := (n+d-1)/d
def boundMass (m r:ℕ) := triangle m-r-43
def fast (m r:ℕ) := (m-8+r%2)*heightBound r ≤ boundMass m r
instance (m r:ℕ) : Decidable (fast m r) := inferInstanceAs (Decidable (_≤_))

def nearCap (m r t:ℕ) :=
  ceilDiv (t*boundMass m r) (min (heightBound r) (t+2))-r%2*t +6*t+(t-3)+(t-2)
def farCap (m r t:ℕ) :=
  ceilDiv (t*boundMass m r) (heightBound r)-r%2*t+8*t

def shortFit (m r t:ℕ) : Bool := decide (upperWaste r (heightBound r) t≤(bottom m+1)/2*(colours m-t))
def realFit (m r t:ℕ) : Bool := decide (t=0 ∨ colours m<t ∨
  (demandBound m r t≤nearCap m r t ∧ (t+3≤heightBound r→demandBound m r t≤farCap m r t)))

def good (m r:ℕ) : Bool :=
  let p:=heightBound r;let k:=bottom m;let D:=colours m
  decide (8≤k ∧ k≤m-2 ∧ p+4≤triangle k-2*k ∧ 2*r+43+p+5≤triangle k-2*k+2*m ∧
    4≤p ∧ p≤D+1) && shortFit m r 0 && shortFit m r (p-4) && shortFit m r (p-2) &&
    (decide (fast m r) || (List.range (p+1)).all (realFit m r))

def row (m:ℕ) : Bool := (List.range (radius m+1)).all (good m)
def segment (s len:ℕ) : Bool := ((List.range len).map (fun i=>s+i)).all row

set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

theorem A : segment 22 20=true:=by decide +kernel
theorem B : segment 42 20=true:=by decide +kernel
theorem C : segment 62 20=true:=by decide +kernel
theorem D : segment 82 19=true:=by decide +kernel

lemma of_segment {s len m:ℕ} (ok:segment s len=true) (l:s≤m) (u:m<s+len) : row m=true:=by
  apply List.all_eq_true.mp ok m
  apply List.mem_map.mpr
  exact ⟨m-s,List.mem_range.mpr (by omega),by omega⟩

theorem every_parameter {m r:ℕ} (lo:22≤m) (hi:m≤100) (R:r≤radius m):good m r=true:=by
  have H:row m=true:=by
    by_cases a:m<42
    · exact of_segment A lo (by omega)
    by_cases b:m<62
    · exact of_segment B (by omega) (by omega)
    by_cases c:m<82
    · exact of_segment C (by omega) (by omega)
    exact of_segment D (by omega) (by omega)
  exact List.all_eq_true.mp H r (List.mem_range.mpr (by omega))

#print axioms every_parameter
end KiwiLean.S0047.ShortTail.Medium
