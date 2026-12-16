import KiwiLean.R412.UsedSubdiagram

/-! Any orientation of an incidence subdiagram extends to an
orientation of the containing diagram, by leaving unused edges
unaltered. Both named incidence equations are preserved. -/

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
namespace Diagram.IncidenceEmbedding

variable {V E V' E' : Type*} {H : Diagram V E} {K : Diagram V' E'}
    (a : H.IncidenceEmbedding K)

def extendBits (b : E → Bool) (e : E') : Bool :=
  if h : ∃ f, a.edge f=e then b h.choose else false

@[simp] theorem extendBits_apply (b : E → Bool) (e : E) :
    a.extendBits b (a.edge e)=b e := by
  let h : ∃ f, a.edge f=a.edge e := ⟨e,rfl⟩
  rw [extendBits,dite_eq_left h,a.edge.injective h.choose_spec]

theorem extendBits_off (b : E → Bool) {e : E'} (h : e∉Set.range a.edge) :
    a.extendBits b e=false := by
  change ¬ (∃ f, a.edge f=e) at h
  rw [extendBits,dite_eq_right h]

def turnInside (b : E → Bool) :
    (H.turn b).IncidenceEmbedding (K.turn (a.extendBits b)) where
  vertex := a.vertex
  edge := a.edge
  src e := by cases h : b e <;> simp [Diagram.turn,h,a.src,a.dst]
  dst e := by cases h : b e <;> simp [Diagram.turn,h,a.src,a.dst]

#print axioms turnInside

end Diagram.IncidenceEmbedding
end KiwiLean.R412.Routing

