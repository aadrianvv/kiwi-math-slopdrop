import KiwiLean.R412.SearchRulerData

/-! Explicitly specialized equality transport for rail index types.
This keeps the graph construction outside the equality eliminator. -/
set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.Ruler
variable {X : Type*} {n m : ℕ} {D : ℝ}
def fromIndex (h : n=m) (b : Ruler X m D) : Ruler X n D := h.symm ▸ b

@[simp] theorem fromIndex_rfl (b : Ruler X n D) : fromIndex rfl b=b := rfl
end KiwiLean.R412.Adaptive.Ruler
