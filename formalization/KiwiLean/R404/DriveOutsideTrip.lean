import KiwiLean.R404.DriveOutsideContacts

/-! A full passage between exterior terminals either stays outside
or is read by one alternating chain on the inner boundary. No
independence between different visits to the same cell is used. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Outside
variable {U V A B L S J K : Set Site}

theorem Trip.tail (h : Trip L U S A x) (e : adjacent x y) (m : y ∈ S) :
    Trip L U S A y := by
  cases h with
  | start p w => exact .start p (w.tail e m)
  | hop prev a w => exact .hop prev a (w.tail e m)

def current (L U S A : Set Site) (x : Site) :=
  (∃ a ∈ A, Walk L a x) ∨ Trip L U S A x ∨
    ∃ z i, Trip L U S A z ∧ adjacent z i ∧ Walk L i x

theorem follow (sub : S ⊆ U) (out : Disjoint A S) (a : x ∈ A)
    (w : Walk (L ∪ S) x y) : current L U S A y := by
  obtain ⟨m,path⟩ := w
  induction path with
  | refl => exact Or.inl ⟨x,a,Walk.refl (m.resolve_right (disjoint_left.mp out a))⟩
  | @tail y t _ edge ih =>
    obtain ⟨e,j⟩ := edge
    rcases ih with ⟨u,i,p⟩|h|⟨z,i,h,f,w⟩
    · rcases j with l|r
      · exact Or.inl ⟨u,i,p.tail e l⟩
      exact Or.inr (Or.inl (.start ⟨sub r,u,i,y,p,e⟩ (Walk.refl r)))
    · rcases j with l|r
      · exact Or.inr (Or.inr ⟨y,t,h,e,Walk.refl l⟩)
      exact Or.inr (Or.inl (h.tail e r))
    rcases j with l|r
    · exact Or.inr (Or.inr ⟨z,i,h,f,w.tail e l⟩)
    exact Or.inr (Or.inl (.hop h ⟨sub h.last,sub r,i,y,f,w,e⟩ (Walk.refl r)))

theorem alternating (sub : S ⊆ U) (off : Disjoint A S) (far : Disjoint B S) :
    across (L ∪ S) A B ↔ across L A B ∨ ∃ z ∈ port L U B, Trip L U S A z := by
  constructor
  · rintro ⟨x,a,y,b,w⟩
    rcases follow sub off a w with ⟨i,u,p⟩|h|⟨z,i,h,e,q⟩
    · exact Or.inl ⟨i,u,y,b,p⟩
    · exact False.elim (disjoint_left.mp far b h.last)
    exact Or.inr ⟨z,⟨sub h.last,y,b,i,walk_reverse q,adjacent_symm e⟩,h⟩
  rintro (⟨x,a,y,b,p⟩|⟨z,i,h⟩)
  · exact ⟨x,a,y,b,p.mono subset_union_left⟩
  obtain ⟨a,u,w⟩ := h.realize
  obtain ⟨b,v,q⟩ := port_extend i h.last
  exact ⟨a,u,b,v,w.trans (walk_reverse q)⟩

#print axioms alternating

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
