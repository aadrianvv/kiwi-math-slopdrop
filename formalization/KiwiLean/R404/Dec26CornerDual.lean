import KiwiLean.R404.Dec26CornerPaths
import KiwiLean.R404.Dec26RectangleExact
import KiwiLean.R404.Dec26TwoWireTrim
/-! Mixed-color equivalence for literal west and adjacent horizontal
ports in a triangular-lattice rectangle. Both corner angles are covered;
no forbidden coordinate reflection or recoloring on the original board. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.Corner
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Corner)(u:Bool)(U:Set Site)

theorem blue_faces:
    across (f.blue u U) {z|z.1=f.a-1} {z|z.1=f.b+1} ↔
      across (U∩f.room) f.west (f.side u):=by
  have E:=f.exact_faces u U
  trans across (f.blue u U) f.W (f.E u)
  · apply across_faces E.1 E.2.1
    · intro z inc
      exact ⟨z,inc.1,Walk.refl (Or.inr inc)⟩
    intro z inc
    obtain ⟨v,x,w⟩:=f.E_reaches u z inc
    exact ⟨v,x,w.mono (show f.E u⊆f.blue u U from subset_union_right.trans subset_union_left)⟩
  exact (two_wire_trim (f.blue_off u) (f.blue_apart u)).trans
    (across_replace_inside inter_subset_right (fun z hz=>(f.shores u z hz).1)
      (fun z hz=>(f.shores u z hz).2.1))

theorem red_faces:
    across (f.red u U) {z|z.2=f.kFace u} {z|z.2=f.oFace u} ↔
      across (Uᶜ∩f.room) (f.shortArc u) (f.longArc u):=by
  have E:=f.exact_faces u U
  trans across (f.red u U) (f.K u) (f.O u)
  · apply across_faces E.2.2.1 E.2.2.2
    · intro z inc
      obtain ⟨v,x,w⟩:=f.K_reaches u z inc
      exact ⟨v,x,w.mono (show f.K u⊆f.red u U from subset_union_right)⟩
    intro z inc
    obtain ⟨v,x,w⟩:=f.O_reaches u z inc
    exact ⟨v,x,w.mono (show f.O u⊆f.red u U from subset_union_right.trans subset_union_left)⟩
  exact (two_wire_trim (f.red_off u) (f.red_apart u)).trans
    (across_replace_inside inter_subset_right (fun z hz=>(f.shores u z hz).2.2.1)
      (fun z hz=>(f.shores u z hz).2.2.2))

private theorem reverse_read {W A B:Set Site}:
    across W A B→across W B A:=by
  rintro ⟨x,p,y,q,w⟩
  exact ⟨y,q,x,p,w.symm⟩

theorem mixed_corner:
    (¬across (U∩f.room) f.west (f.side u)) ↔
      across (Uᶜ∩f.room) (f.shortArc u) (f.longArc u):=by
  rw [←f.blue_faces,←f.red_faces]
  have wide:f.a-1<f.b+1:=by have:=f.wide;omega
  have tall:f.bottom u<f.top u:=by have:=f.tall;cases u <;>simp only [top,bottom,
      Bool.false_eq_true,ite_true,ite_false] <;>omega
  have red:(f.blue u U)ᶜ∩f.large u=f.red u U:=(inter_comm ..).trans (f.red_exact u U)
  have blue:f.blue u U∩f.large u=f.blue u U:=inter_eq_left.mpr (f.blue_sub u U)
  have H:=rectangle_duality _ _ _ _ wide tall (f.blue u U)
  change (¬across (f.blue u U∩f.large u) _ _)↔across ((f.blue u U)ᶜ∩f.large u) _ _ at H
  rw [blue,red] at H
  refine H.trans ?_
  cases u
  · rfl
  exact ⟨reverse_read,reverse_read⟩

#print axioms mixed_corner
end
end KiwiLean.R404.Triangular.Drive.BankDual.Corner

