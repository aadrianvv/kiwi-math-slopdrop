import KiwiLean.R404.DriveBlockUnion
import KiwiLean.R404.DriveBlockPlace
import KiwiLean.R404.DriveRimResult

/-! Translated, possibly adjacent rhombi support independent choices
of colour, terminal and western endpoint. All the within-board and
cross-board observations are made on a single sample. -/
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

theorem place_prices (z : Site) (pay : PositivePrices (Query.vote '' H)) :
    PositivePrices (Query.vote '' (position z '' H)) := by
  intro F sub
  have move (i : F) : ∃ T ∈ H, (position z T).vote = i.val := by
    obtain ⟨_,⟨T,m,rfl⟩,eq⟩ := sub _ i.property
    exact ⟨T,m,eq⟩
  choose T h e using move
  let R := Finset.univ.image fun i : F => (T i).vote
  obtain ⟨a,p⟩ := pay R (by
    intro E m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact ⟨_,h i,rfl⟩)
  have old : common R = Query.panel T := by
    ext n ω
    simp only [common,R,Query.panel,Set.mem_ofPred_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
  have new (n) : common F n = shiftConfig (Exact.dilate n z) ⁻¹' Query.panel T n := by
    ext ω
    simp only [common,Query.panel,Set.mem_ofPred_eq,Set.mem_preimage]
    constructor
    · intro a i
      have g := a _ i.property
      rw [← e i,position_vote] at g
      exact g
    intro a E m
    rw [← show (position z (T ⟨E,m⟩)).vote = E from e ⟨E,m⟩,position_vote]
    exact a ⟨E,m⟩
  rw [old] at p
  refine ⟨a,p.congr ?_⟩
  intro n
  rw [new,(measurePreserving_shiftConfig critical _).measureReal_preimage
    (Query.panel_ms T n).nullMeasurableSet]

open Rhombus Rhombus.ArcRead

theorem atlas [Fintype ι] (k : ι → ℕ) (d : ι → ℤ) (x z : ι → Site) (b : ι → Bool)
    (sep : ∀ i j, i ≠ j →
      Apart (place (z i) (board (k i))) (place (z j) (board (k j)))) :
    PositivePrices (Query.vote '' (⋃ i,
      position (z i) '' Margin.family (k i) (d i) (x i) (b i))) := by
  refine union_prices _ ?_ (fun i => place_prices _ (Margin.prices ..).2)
  rintro i j h _ ⟨T,⟨_,_,u,_⟩,rfl⟩ _ ⟨U,⟨_,_,v,_⟩,rfl⟩
  change Apart (place (z i) T.D) (place (z j) U.D)
  rw [u,v]
  exact sep i j h

#print axioms atlas

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
