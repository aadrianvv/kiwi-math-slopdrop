import KiwiLean.R404.DriveInset

/-! Boundary relations on the inserted rhombi determine all excursions
inside them, even if a path visits the same rhombus many times. -/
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

namespace Inset
open White

variable {m w : ℕ}

open PivotalAngle Boundary KS.Hex RimDuality

def trace (n m w : ℕ) (ω : Config) (c : Site) :=
  record m (shiftConfig (corner n w c) ω)

theorem local_bit :
    -corner n w c + x ∈ square m ∩ bit (shiftConfig (corner n w c) ω) b ↔
      x ∈ hole n m w c ∩ bit ω b := by
  simp only [mem_inter_iff,hole,bit,shiftConfig,mem_ofPred_eq,add_neg_cancel_left]

theorem transport (l : below (trace n m w ω c b) (trace n m w ν c b)) :
    Link (hole n m w c) b ω ν := by
  have move {x y : Site} (e : Exposed (hole n m w c) x y) :
      Exposed (square m) (-corner n w c+x) (-corner n w c+y) :=
    ⟨e.inside,e.outside,(adjacent_add_left_iff _ _ _).mpr e.adj⟩
  intro x y i j s t p
  have old := p.add_left (-corner n w c) (V:=square m ∩ bit (shiftConfig (corner n w c) ω) b)
    (fun _ q => local_bit.mpr q)
  have new := (link_iff.mp l) (move s) (move t) old
  have back := new.add_left (corner n w c) (V:=hole n m w c ∩ bit ν b)
    (fun _ q => local_bit.mp (by rwa [neg_add_cancel_left]))
  rwa [add_neg_cancel_left,add_neg_cancel_left] at back

theorem outside (g : Gap n m w) (i : x ∈ hole n m w c) (e : adjacent x y)
    (o : y ∉ hole n m w c) : y ∈ seam n m w := by
  intro h
  obtain ⟨d,u⟩ := mem_iUnion.mp h
  have a : y ∈ tile n c := neighbor (included g i) (clear g i) e
  have eq := (locate (included g u)).symm.trans (locate a)
  exact o (eq ▸ u)

#print axioms transport

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
