import KiwiLean.R404.DriveForceArray
import KiwiLean.R404.Dec25CorridorClippedPaint

/-! Gluing at a gate by testing a single vote. A gate that cannot
possibly change that vote can transmit two connections even when
their chosen representatives inside the gate differ. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


open Mosaic (bit)
open Corridor

def road (D : Rect) (n : ℕ) (b : Bool) (ω : Config) :=
  (stretch D n).sites ∩ bit ω b

theorem clip {x y : Site} (hx : x ∈ (stretch D n).sites ∩ boxAround z r)
    (hy : y ∈ (stretch D n).sites ∩ boxAround z r) :
    Walk ((stretch D n).sites ∩ boxAround z r) x y := by
  apply walk_in_coordinate_interval
  intro u h
  refine ⟨?_,box_contains_between _ _ hx.2 hy.2 h⟩
  have a := hx.1
  have d := hy.1
  simp only [Rect.sites,Set.mem_ofPred_eq] at a d ⊢
  unfold coordBetween at h
  omega

theorem link_paint (w : across (road D n b ω) P.sites U)
    (p : across (road D n b ω) U Q.sites) (sub : U ⊆ boxAround z r) :
    across (road D n b (paint (boxAround z r) b ω)) P.sites Q.sites := by
  obtain ⟨x,h,i,u,path⟩ := w
  obtain ⟨j,v,y,q,last⟩ := p
  let L := road D n b (paint (boxAround z r) b ω)
  have old : road D n b ω ⊆ L := by
    rintro a ⟨m,e⟩
    exact ⟨m,by change paint _ _ _ a = b; simp [paint,show ω a = b from e]⟩
  have full : (stretch D n).sites ∩ boxAround z r ⊆ L :=
    fun a m => ⟨m.1,by change paint _ _ _ a = b;simp [paint,m.2]⟩
  have middle := clip (D:=D) (n:=n) (x:=i) (y:=j) (z:=z) (r:=r)
    ⟨path.target_mem.1,sub u⟩ ⟨last.1.1,sub v⟩
  exact ⟨x,h,y,q,((path.mono old).trans (middle.mono full)).trans (last.mono old)⟩

theorem relay {T : Query} (safe : ω ∉ switchable (T.vote n) (boxAround z r))
    (sub : U ⊆ boxAround z r)
    (w : across (road T.D n T.color ω) (stretch T.P n).sites U)
    (p : across (road T.D n T.color ω) U (stretch T.Q n).sites) :
    across (road T.D n T.color ω) (stretch T.P n).sites (stretch T.Q n).sites := by
  have more := link_paint (P:=stretch T.P n) (Q:=stretch T.Q n) w p sub
  have e : ω ∈ T.vote n ↔ paint (boxAround z r) T.color ω ∈ T.vote n :=
    by_contra fun h => safe (critical_box
      (fun i a => by simp [paint,show i ∉ boxAround z r from a]) h)
  obtain ⟨D,P,Q,b,_⟩ := T
  cases b
  · exact by_contra fun h => e.mp h more
  exact e.mpr more

#print axioms relay

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
