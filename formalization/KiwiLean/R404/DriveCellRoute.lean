import KiwiLean.R404.DriveCellRecord

/-! Routes on the boundary graph cost one hop for a true neighboring
edge or for any connection recorded within a cell contained in the board.
A route expands to a monochrome path in the assembled coloring. -/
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

variable {G : Records} {a : Sheets}

open Relation
variable {V : Set Site}

def hop (n : ℕ) (G : Records) (V : Set Site) (b : Bool) (x y : Site) :=
  y ∈ V ∧ entry n G b y ∧
    (adjacent x y ∨ ∃ c, tile n c ⊆ V ∧ through n G c b x y)

def route (n : ℕ) (G : Records) (V : Set Site) (b : Bool) (x y : Site) :=
  x ∈ V ∧ entry n G b x ∧ ReflTransGen (hop n G V b) x y

theorem route.refl (m : x ∈ V) (col : entry n G b x) : route n G V b x x :=
  ⟨m,col,.refl⟩

theorem route.edge (w : route n G V b x y) (e : adjacent y z) (m : z ∈ V)
    (col : entry n G b z) : route n G V b x z :=
  ⟨w.1,w.2.1,w.2.2.tail ⟨m,col,Or.inl e⟩⟩

theorem route.jump (w : route n G V b x y) (sub : tile n c ⊆ V) (h : through n G c b y z)
    (m : z ∈ V) (col : entry n G b z) : route n G V b x z :=
  ⟨w.1,w.2.1,w.2.2.tail ⟨m,col,Or.inr ⟨c,sub,h⟩⟩⟩

theorem expand (p : 0 < n) (w : route n (tables n a) V b x y) :
    Walk (V ∩ bit (sample n a) b) x y := by
  obtain ⟨m,h,w⟩ := w
  induction w with
  | refl => exact Walk.refl ⟨m,((entry_iff p).mp h).2⟩
  | @tail y z _ edge ih =>
    obtain ⟨v,j,e|⟨c,sub,t⟩⟩ := edge
    · exact ih.tail e ⟨v,((entry_iff p).mp j).2⟩
    exact ih.trans ((route_iff.mp t).2.2.mono (inter_subset_inter sub Subset.rfl))

#print axioms expand

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
