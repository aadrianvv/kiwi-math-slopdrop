import KiwiLean.R412.SearchTapeDigitalPowers
/-! Full single-exponent bound on the real rescaling loop, over every
ordinary input matrix whether feasible or not. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
theorem digitalCost_polynomial {α : Type} {n m R N s E : α→ℕ}
    (hm : Growth n m) (hr : Growth n R) (hN : Growth n N)
    (hs : Growth n s) (he : Growth n E) :
    Growth n (fun i=>digitalBill (m i) (R i) (N i) (s i) (E i)) :=
  (DigitalGrowth.bound_digitalBill ⟨m,hm⟩ ⟨R,hr⟩ ⟨N,hN⟩ ⟨s,hs⟩ ⟨E,he⟩).bound
#print axioms digitalDecision_work
#print axioms digitalCost_polynomial
end KiwiLean.R412.BitWork
