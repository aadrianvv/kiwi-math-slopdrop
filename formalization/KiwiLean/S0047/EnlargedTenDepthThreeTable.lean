import KiwiLean.S0047.EnlargedTenFifthRow

/-! Compact endpoint checks for the depth-three branch. The first
four rows available to the short arm all have size at least four.
At a cut of size t, the worst leading lengths are either the common
floor w, eight, or the initial run of nines. -/
namespace KiwiLean.S0047.TenWide.Third
open Adaptive ShortTail TwelveResidual

def loadY (r : ℕ) := if r = 10 then 3 else 4
def loadZ (r : ℕ) := if r = 12 then 2 else if r = 13 ∨ r = 15 then 4 else 3
def loadW (r : ℕ) := r-4-loadY r-loadZ r

def ask (r t : ℕ) :=
  let p := 2*(r/2)
  match t with
  | 0 => 0
  | 1 => if r < 14 then 8 else 9
  | 2 => p/2+10
  | 3 => if p=10 then 22 else if p=12 then 24 else if p=14 then 25 else 27
  | 4 => p+19
  | 5 => p+26
  | 6 => p+29
  | _ => p+31

def clip (q t m : ℕ) := if t ≤ q then concentrated q t m else m

def edges (b w : ℕ) : List ℕ :=
  if w = 9 then [9] else if b = 9 then [9,8,w] else [8,w]

def first (b : ℕ) := if b=9 then 3 else 1
def budget (b : ℕ) := if b=9 then 45 else 42

def quoteCut (r t b x y z w : ℕ) :=
  min t (first b) + 3*t + min t (x-4) + min t (y-loadY r) +
    min t (z-loadZ r) + min t (w-loadW r) +
    clip w t (55+2*r-budget b-x-y-z-w)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem requests : ∀ i : Fin 8, ∀ a : Fin 5, ∀ k : Fin 10,
    let r := i.val+10
    let t := a.val+k.val
    let d := bound (Demand.marked 10 r) (Demand.marked 10 r) a +
      bound (Demand.other 10) [8,4,3,3,3,3,2,2,2] k
    (t ≤ 7 → d ≤ ask r t + min k.val 6) ∧
    (t = 8 → d ≤ clip 9 t (40+r) + min k.val 6) ∧
    (9 ≤ t → d ≤ 49+r-r%2-(9-r%2-k.val)) := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem vertex_check : ∀ i : Fin 6, ∀ j : Fin 2, ∀ s : Fin 6, ∀ t : Fin 8,
    let r := i.val+10
    let b := j.val+8
    let w := s.val+4
    w ≤ b → ∀ x ∈ edges b w, ∀ y ∈ edges x w, ∀ z ∈ edges y w,
      ask r t ≤ quoteCut r t b x y z w := by decide +kernel

#print axioms requests
#print axioms vertex_check
end KiwiLean.S0047.TenWide.Third
