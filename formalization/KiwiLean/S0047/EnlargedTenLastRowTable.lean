import KiwiLean.S0047.EnlargedTenDepthThreeTable

/-! The two largest radii need a fifth slot. At radius sixteen give
two loads of two to the fourth and fifth slots if both can take two.
At seventeen, put the last unit in the fifth slot. -/
namespace KiwiLean.S0047.TenWide.Third

def penultimate (r h : ℕ) := if r = 16 ∧ 2 ≤ h then 2 else 4
def lastLoad (r h : ℕ) := r-12-penultimate r h

def lastQuote (r t b x y z w h : ℕ) :=
  min t (first b) + 3*t + min t (x-4) + min t (y-4) +
    min t (z-4) + min t (w-penultimate r h) + min t (h-lastLoad r h) +
    clip (max 4 h) t (55+2*r-budget b-x-y-z-w-h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem last_check : ∀ i j : Fin 2, ∀ s : Fin 9, ∀ t : Fin 8,
    let r := i.val+16
    let b := j.val+8
    let h := s.val+1
    let u := max 4 h
    h ≤ b → ∀ x ∈ edges b u, ∀ y ∈ edges x u, ∀ z ∈ edges y u, ∀ w ∈ edges z u,
      ask r t ≤ lastQuote r t b x y z w h := by decide +kernel

#print axioms last_check
end KiwiLean.S0047.TenWide.Third
