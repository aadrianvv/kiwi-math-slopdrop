import KiwiLean.R404.DriveCellRoute

/-! Collapse the part of a path between successive boundary visits.
The last unfinished piece always lies in one whole cell contained in
the board, even with arbitrary returns to previously visited cells. -/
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

def waiting (n : ℕ) (a : Sheets) (V : Set Site) (b : Bool) (x y : Site) :=
  y ∈ rim n ∧ route n (tables n a) V b x y ∨
    y ∉ rim n ∧ ∃ c z, tile n c ⊆ V ∧ z ∈ rim n ∧ route n (tables n a) V b x z ∧
      Walk (tile n c ∩ bit (sample n a) b) z y

theorem compress (fit : ∀ {x c : Site}, x ∈ tile n c → x ∈ V → x ∉ rim n → tile n c ⊆ V)
    (p : 0 < n) (source : x ∈ rim n) (target : y ∈ rim n)
    (w : Walk (V ∩ bit (sample n a) b) x y) :
    route n (tables n a) V b x y := by
  obtain ⟨m,path⟩ := w
  suffices h : waiting n a V b x y from (h.resolve_right (fun k => k.1 target)).2
  clear target
  induction path with
  | refl => exact Or.inl ⟨source,route.refl m.1 ((entry_iff p).mpr ⟨source,m.2⟩)⟩
  | @tail y t prev edge ih =>
    obtain ⟨e,ht,white⟩ := edge
    rcases ih with ⟨r,h⟩|⟨o,c,z,sub,r,h,old⟩
    · by_cases visible : t ∈ rim n
      · exact Or.inl ⟨visible,h.edge e ht ((entry_iff p).mpr ⟨visible,white⟩)⟩
      have hy := (show Walk (V ∩ bit (sample n a) b) x y from ⟨m,prev⟩).target_mem
      have mem := covers p t
      have u := neighbor mem visible (adjacent_symm e)
      refine Or.inr ⟨visible,index n t,y,fit mem ht visible,r,h,?_⟩
      exact (Walk.refl (U:=tile n (index n t) ∩ bit (sample n a) b) ⟨u,hy.2⟩).tail e ⟨mem,white⟩
    have piece := old.tail e ⟨neighbor old.target_mem.1 o e,white⟩
    by_cases visible : t ∈ rim n
    · exact Or.inl ⟨visible,h.jump sub (route_iff.mpr ⟨r,visible,piece⟩) ht
        ((entry_iff p).mpr ⟨visible,white⟩)⟩
    exact Or.inr ⟨visible,c,z,sub,r,h,piece⟩

theorem collapse (p : 0 < n) (source : x ∈ rim n) (target : y ∈ rim n)
    (w : Walk ((stretch D n).sites ∩ bit (sample n a) b) x y) :
    route n (tables n a) (stretch D n).sites b x y := by
  exact compress (fun {_ _} => tile_subset) p source target w

#print axioms collapse

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
