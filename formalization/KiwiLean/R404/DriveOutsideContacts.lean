import KiwiLean.R404.DriveCellTrace

/-! Expose an exterior wiring but leave the inside of one rhombus
fresh. Each incoming external component can use all of its ports
on the inside boundary. Repeated excursions remain possible. -/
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

def port (L U A : Set Site) := {x | x ∈ U ∧ ∃ a ∈ A, ∃ i, Walk L a i ∧ adjacent i x}

def neutral (L U : Set Site) (x y : Site) :=
  x ∈ U ∧ y ∈ U ∧ ∃ i j, adjacent x i ∧ Walk L i j ∧ adjacent j y

theorem port_extend (h : x ∈ port L U A) (p : x ∈ S) :
    ∃ a ∈ A, Walk (L ∪ S) a x := by
  obtain ⟨_,a,q,i,w,e⟩ := h
  exact ⟨a,q,(w.mono subset_union_left).tail e (Or.inr p)⟩

theorem neutral_extend (h : neutral L U x y) (a : x ∈ S) (b : y ∈ S) :
    Walk (L ∪ S) x y := by
  obtain ⟨_,_,i,j,e,w,t⟩ := h
  exact (((Walk.refl (U:=L ∪ S) (Or.inr a)).tail e (Or.inl w.1)).trans
    (w.mono subset_union_left)).tail t (Or.inr b)

theorem direct (w : across S (port L U A) (port L U B)) :
    across (L ∪ S) A B := by
  obtain ⟨x,p,y,q,w⟩ := w
  obtain ⟨a,i,path⟩ := port_extend p w.1
  obtain ⟨b,j,back⟩ := port_extend q w.target_mem
  exact ⟨a,i,b,j,(path.trans (w.mono subset_union_right)).trans (walk_reverse back)⟩

inductive Trip (L U S A : Set Site) : Site → Prop
  | start {x y : Site} (p : x ∈ port L U A) (w : Walk S x y) : Trip L U S A y
  | hop {x y z : Site} (prev : Trip L U S A x) (e : neutral L U x y)
      (w : Walk S y z) : Trip L U S A z

theorem Trip.last (h : Trip L U S A x) : x ∈ S := by
  cases h with
  | start _ w => exact w.target_mem
  | hop _ _ w => exact w.target_mem

theorem Trip.realize (h : Trip L U S A x) : ∃ a ∈ A, Walk (L ∪ S) a x := by
  induction h with
  | start p w =>
    obtain ⟨a,i,path⟩ := port_extend p w.1
    exact ⟨a,i,path.trans (w.mono subset_union_right)⟩
  | hop prev e w ih =>
    obtain ⟨a,i,path⟩ := ih
    exact ⟨a,i,(path.trans (neutral_extend e prev.last w.1)).trans (w.mono subset_union_right)⟩

#print axioms Trip.realize

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
