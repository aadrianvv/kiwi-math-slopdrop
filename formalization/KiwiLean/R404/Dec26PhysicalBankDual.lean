import KiwiLean.R404.Dec26DualFrameWires
import KiwiLean.R404.Dec26AnyRectangleHex
import KiwiLean.R404.Dec23PerpendicularRecords

/-! Exact critical-configuration adapter with no probability hypotheses:
a missing blue path between two specified opposite-wall intervals is
equivalent to a positive path of the other color between the two
complementary unions of original boundary segments. The field inside
the rectangle is never resampled or recolored. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.Frame
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Frame)(U:Set Site)

theorem blue_faces :
    across (f.blue U) {z|z.1=f.a-1} {z|z.1=f.b+1} ↔ across (U∩f.room) f.west f.east:=by
  trans across (f.blue U) f.WL f.ER
  · apply across_faces (fun _ => f.west_exact) (fun _ => f.east_exact)
    · intro z inc
      exact ⟨z,inc.1,Walk.refl (Or.inr inc)⟩
    intro z inc
    exact ⟨z,inc.1,Walk.refl (Or.inl (Or.inr inc))⟩
  exact (two_wire_trim f.blue_off f.blue_apart).trans
    (across_replace_inside inter_subset_right f.west_shore f.east_shore)

theorem red_faces :
    across (f.red U) {z|z.2=f.l-1} {z|z.2=f.h+1} ↔ across (Uᶜ∩f.room) f.bottom f.top:=by
  trans across (f.red U) f.BL f.TR
  · apply across_faces (fun _ => f.bottom_exact) (fun _ => f.top_exact)
    · intro z inc
      obtain ⟨v,hit,w⟩:=f.bottom_extends z inc
      exact ⟨v,hit,w.mono (show f.BL⊆f.red U from subset_union_right)⟩
    intro z inc
    obtain ⟨v,hit,w⟩:=f.top_extends z inc
    exact ⟨v,hit,w.mono (show f.TR⊆f.red U from subset_union_right.trans subset_union_left)⟩
  exact (two_wire_trim f.red_off f.red_apart).trans
    (across_replace_inside inter_subset_right f.bottom_shore f.top_shore)

theorem lower_upper_complement :
    (¬across (U∩f.room) f.west f.east) ↔ across (Uᶜ∩f.room) f.bottom f.top:=by
  rw [←f.blue_faces,←f.red_faces]
  have wide:f.a-1<f.b+1:=by have:=f.wide;omega
  have tall:f.l-1<f.h+1:=by have:=f.tall;omega
  have X:f.blue U∩f.big=f.blue U:=inter_eq_left.mpr (f.blue_sub U)
  have Y:(f.blue U)ᶜ∩f.big=f.red U:=(inter_comm ..).trans (f.red_exact U)
  constructor
  · intro no
    have both:=rectangle_color_choice (f.a-1) (f.b+1) (f.l-1) (f.h+1) wide tall (f.blue U)
    change across (f.blue U∩f.big) _ _ ∨ across ((f.blue U)ᶜ∩f.big) _ _ at both
    rw [X,Y] at both
    exact both.resolve_left no
  rintro ⟨u,bot,v,top,r⟩ ⟨x,left,y,right,b⟩
  have bx:Walk (f.blue U∩f.big) x y:=X.symm ▸ b
  have ry:Walk ((f.blue U)ᶜ∩f.big) u v:=Y.symm ▸ r
  obtain ⟨z,zb,zr⟩:=recordRectangleCrossingsIntersect _ _ _ _ (f.blue U) (f.blue U)ᶜ
    x y u v wide tall left right bot top bx ry
  exact zr.target_mem.1 zb.target_mem.1

#print axioms lower_upper_complement
end
end KiwiLean.R404.Triangular.Drive.BankDual.Frame
