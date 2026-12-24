import KiwiLean.R412.SearchMetadataPageMeta
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
open ForestMeter
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} {z:SerialCell h (Fin n)} {s:z.2.key.Script}
omit [Fintype V] [Fintype E] in
theorem changeFive (v:PageMeta H z s) (j l w N bits:ℕ) (Q:v.head.j=j ∧ v.head.l=l ∧ v.head.w=w ∧ v.head.N=N ∧ v.head.bits=bits):
    v={v with head:=⟨j,l,w,N,bits⟩}:=by
  rcases Q with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rfl
#print axioms changeFive
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PageMeta
