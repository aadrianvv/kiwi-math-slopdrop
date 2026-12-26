import KiwiLean.R404.DriveBlockGuard
import KiwiLean.R404.DriveBlockHarris
import KiwiLean.R404.DriveReadArea

/-! Each vote admits the same two local circuit comparisons, including
the votes forbidding a closed path. -/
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


open Mosaic

private theorem color_off {i : Site} (h : ω i = b) : i ∉ bit ω (!b) := by
  simp [bit,h]

private theorem dark {i : Site} (m : i ∈ openSites (flipColors ω)) : ω i = false := by
  change (!ω i) = true at m
  simpa using m

theorem shields {T : Query} (h : Room T n z t) (ht : 20 ≤ t) :
    Shields (T.vote n) (boxAround z (t/4)) z t := by
  let L := boxAround z (t/4)
  have e (b ω) : EqOn ω (paint L b ω) Lᶜ := by
    intro x m
    simp [paint,show x ∉ L from m]
  obtain ⟨D,P,Q,b,_⟩ := T
  have move {ω ν : Config} {x y : Site} (C : AnnularCandidate z t) {b : Bool}
      (p : x ∈ (stretch P n).sites) (q : y ∈ (stretch Q n).sites)
      (a : EqOn ω ν Lᶜ) (w : Walk ((stretch D n).sites ∩ bit ω b) x y)
      (r : C.boundary ⊆ bit ν b ∨ Disjoint C.boundary (bit ω b)) :
      Walk ((stretch D n).sites ∩ bit ν b) x y :=
    bypass C ht h.board (disjoint_left.mp h.left p) (disjoint_left.mp h.right q) a w r
  cases b
  · constructor
    · rintro ω ⟨no,C,c⟩ ⟨x,p,y,q,w⟩
      exact no ⟨x,p,y,q,move (b:=false) C p q (e true ω) w
        (Or.inr (disjoint_left.mpr fun i m => color_off (b:=true) (c m)))⟩
    rintro ω ⟨no,C,c⟩ ⟨x,p,y,q,w⟩
    exact no ⟨x,p,y,q,move (b:=false) C p q (e false ω).symm w
      (Or.inl (fun _ m => dark (c m)))⟩
  constructor
  · rintro ω ⟨⟨x,p,y,q,w⟩,C,c⟩
    exact ⟨x,p,y,q,move (b:=true) C p q (e true ω).symm w (Or.inl c)⟩
  rintro ω ⟨⟨x,p,y,q,w⟩,C,c⟩
  exact ⟨x,p,y,q,move (b:=true) C p q (e false ω) w
    (Or.inr (disjoint_left.mpr fun i m => color_off (dark (c m))))⟩

theorem vote_harris {T : Query} (h : Room T n z t) (ht : 20 ≤ t) :
    loss (T.vote n) (boxAround z (t/4)) * Exact.mass (white z t) ≤
      Exact.mass (T.vote n ∩ white z t) - Exact.mass (T.vote n ∩ black z t) :=
  harris (fun _ _ l => vote_monotone T n l) (fun _ _ e => Query.vote_local T e)
    ((finite_boxAround ..).subset cover) (shields h ht)

#print axioms vote_harris

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
