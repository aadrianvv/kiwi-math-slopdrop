import KiwiLean.R404.Dec26SameWestPaths
import KiwiLean.R404.Dec26RectangleExact
import KiwiLean.R404.Dec26TwoWireTrim
/-! Exact mixed-to-open reduction for disjoint intervals on ONE west
edge. Only an ordinary rectangle two extra columns wider is used;
its exterior wires do not change a single site inside the original board. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SameWest
open Set RimRead
open scoped Classical
noncomputable section
variable (f:Frame)(gap:f.p<f.t)(U:Set Site)
include gap

theorem blue_faces:
    across (blue f U) {z|z.2=f.l-1} {z|z.2=f.h+1} ↔
      across (U∩f.room) (bank f.a f.s f.p) (bank f.a f.t f.q):=by
  have E:=exact_faces f U gap
  trans across (blue f U) (lo f) (hi f)
  · apply across_faces E.1 E.2.1
    · intro z inc
      obtain ⟨v,x,w⟩:=lo_reaches f z inc
      exact ⟨v,x,w.mono (show lo f⊆blue f U from subset_union_right)⟩
    intro z inc
    obtain ⟨v,x,w⟩:=hi_reaches f z inc
    exact ⟨v,x,w.mono (show hi f⊆blue f U from subset_union_right.trans subset_union_left)⟩
  exact (two_wire_trim (lo_hi_off f gap) (lo_hi_apart f gap)).trans
    (across_replace_inside inter_subset_right (fun z hz=>(shores f gap z hz).1)
      (fun z hz=>(shores f gap z hz).2.1))

theorem red_faces:
    across (red f U) {z|z.1=f.a-2} {z|z.1=f.b+1} ↔
      across (Uᶜ∩f.room) (bank f.a f.p f.t) (perimeter f):=by
  have E:=exact_faces f U gap
  trans across (red f U) (mid f) (around f)
  · apply across_faces E.2.2.1 E.2.2.2
    · intro z inc
      obtain ⟨v,x,w⟩:=mid_reaches f z inc
      exact ⟨v,x,w.mono (show mid f⊆red f U from subset_union_right)⟩
    intro z inc
    obtain ⟨v,x,w⟩:=around_reaches f z inc
    exact ⟨v,x,w.mono (show around f⊆red f U from subset_union_right.trans subset_union_left)⟩
  exact (two_wire_trim (mid_around_off f) (mid_around_apart f)).trans
    (across_replace_inside inter_subset_right (fun z hz=>(shores f gap z hz).2.2.1)
      (fun z hz=>(shores f gap z hz).2.2.2))

theorem mixed_same_west:
    (¬across (U∩f.room) (bank f.a f.s f.p) (bank f.a f.t f.q)) ↔
      across (Uᶜ∩f.room) (bank f.a f.p f.t) (perimeter f):=by
  rw [←blue_faces f gap U,←red_faces f gap U]
  have wide:f.a-2<f.b+1:=by have:=f.wide;omega
  have tall:f.l-1<f.h+1:=by have:=f.tall;omega
  have r:red f U∩large f=red f U:=inter_eq_left.mpr (by rw [←red_exact f gap U];exact inter_subset_left)
  have b:(red f U)ᶜ∩large f=blue f U:=by
    rw [←red_exact f gap U]
    ext x
    have sub:=blue_sub f U
    simp only [mem_inter_iff,mem_compl_iff]
    exact ⟨fun h=>by by_contra v;exact h.1 ⟨h.2,v⟩,fun h=>⟨fun j=>j.2 h,sub h⟩⟩
  have H:=rectangle_duality _ _ _ _ wide tall (red f U)
  change (¬across (red f U∩large f) _ _)↔across ((red f U)ᶜ∩large f) _ _ at H
  rw [r,b] at H
  tauto

#print axioms mixed_same_west
end
end KiwiLean.R404.Triangular.Drive.BankDual.SameWest
