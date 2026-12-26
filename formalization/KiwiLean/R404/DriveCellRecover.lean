import KiwiLean.R404.DriveCellWhite
import KiwiLean.R404.DriveCellReverse
import KiwiLean.R404.DriveCellExposed

/-! For actual percolation configurations the one-color decoding is
exact. It works even when a pair of boundary terminals coincide. -/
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

namespace White

variable {k : ℕ}

theorem link_iff :
    below (record n ω b) (record n ν b) ↔ RimDuality.Link (square n) b ω ν := by
  simp only [below,record,decide_eq_true_eq]
  constructor
  · intro l x y i j s t p
    have r : x ∈ rim n := Classical.byContradiction fun a => s.outside (neighbor s.inside a s.adj)
    have q : y ∈ rim n := Classical.byContradiction fun a => t.outside (neighbor t.inside a t.adj)
    exact (l ⟨r,q,p⟩).2.2
  rintro h x y ⟨r,q,p⟩
  obtain ⟨i,s⟩ := exposed p.1.1 r
  obtain ⟨j,t⟩ := exposed p.target_mem.1 q
  exact ⟨r,q,h s t p⟩

theorem reverse (h : below (record (odd k) ω true) (record (odd k) ν true)) :
    below (record (odd k) ν false) (record (odd k) ω false) :=
  link_iff.mpr ((link_iff.mp h).reverse (odd_domain k))

theorem recover (k : ℕ) (ω : Config) :
    decode (odd k) (record (odd k) ω true) = record (odd k) ω := by
  funext b x y
  cases b
  · apply Bool.eq_iff_iff.mpr
    simp only [decode,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    exact ⟨fun h => h ω (fun _ _ p => p),fun h _ l => reverse l h⟩
  rfl

#print axioms recover

end White

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
