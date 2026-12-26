import KiwiLean.R404.DriveBlockFactor

/-! Translation of a complete family of tests with one common shift.
All votes in each finite sample retain their original dependence. -/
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


open KiwiLean.R404.GPSRoom.Signals

variable {H G : Set Query}

def place (z : Site) (R : Rect) : Rect :=
  ⟨R.xlo+z.1,R.xhi+z.1,R.ylo+z.2,R.yhi+z.2⟩

theorem place_mem (n : ℕ) (D : Rect) (z x : Site) :
    x ∈ (stretch (place z D) n).sites ↔ -Exact.dilate n z+x ∈ (stretch D n).sites := by
  simp only [stretch,place,Rect.sites,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,Exact.dilate,add_mul]
  omega

theorem place_geometry (z : Site) (h : Geometry D P Q) :
    Geometry (place z D) (place z P) (place z Q) := by
  have seg (R) (a : Exact.Segment R) : Exact.Segment (place z R) := by
    simpa [place,Exact.Segment] using a
  have inside (R : Rect) (a : R.inside D) : (place z R).inside (place z D) := by
    simpa [place,Rect.inside] using a
  refine ⟨⟨add_lt_add_left h.size.1 _,add_lt_add_left h.size.2 _⟩,inside _ h.first,inside _ h.last,
    seg _ h.src,seg _ h.dst,disjoint_left.mpr ?_⟩
  intro x a b
  have e (R : Rect) := place_mem 1 R z x
  have one (R : Rect) : stretch R 1 = R := by simp [stretch]
  simp only [one] at e
  exact disjoint_left.mp h.off ((e _).mp a) ((e _).mp b)

def position (z : Site) (T : Query) : Query := ⟨_,_,_,T.color,place_geometry z T.geometry⟩

theorem place_link (D P Q : Rect) (z : Site) (b : Bool) (n : ℕ) :
    Exact.link (place z D) (place z P) (place z Q) b n =
      shiftConfig (Exact.dilate n z) ⁻¹' Exact.link D P Q b n := by
  let c := Exact.dilate n z
  have s (R : Rect) (x : Site) :
      c+x ∈ (stretch (place z R) n).sites ↔ x ∈ (stretch R n).sites := by
    rw [place_mem,show -Exact.dilate n z+(c+x) = x from neg_add_cancel_left c x]
  ext ω
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    refine ⟨_,(place_mem ..).mp hx,_,(place_mem ..).mp hy,w.add_left (-c) ?_⟩
    rintro u ⟨a,t⟩
    exact ⟨(place_mem ..).mp a,by change ω (c+(-c+u)) = b; rwa [add_neg_cancel_left]⟩
  rintro ⟨x,hx,y,hy,w⟩
  refine ⟨_,(s P x).mpr hx,_,(s Q y).mpr hy,w.add_left c ?_⟩
  rintro u ⟨a,t⟩
  exact ⟨(s D _).mpr a,t⟩

theorem position_vote (T : Query) (z : Site) (n : ℕ) :
    (position z T).vote n = shiftConfig (Exact.dilate n z) ⁻¹' T.vote n := by
  obtain ⟨D,P,Q,b,h⟩ := T
  cases b
  · exact congrArg (fun E : Set Config => Eᶜ) (place_link D P Q z false n)
  exact place_link D P Q z true n

#print axioms position_vote

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
