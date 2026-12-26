import KiwiLean.R404.DriveReadThin
import KiwiLean.R404.DriveReadPanel

/-! A simultaneous seam stability theorem. Repainting a fixed number
of lines with a fresh critical field changes the whole panel with
probability vanishing in arithmetic mean. Positions and subsets on
each line may vary arbitrarily with scale. -/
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

theorem seams [Fintype ι] {κ : Type} [Fintype κ] (J : ι → Query)
    {L : κ → ℕ → Set Site} (thin : ∀ i n, Thin (L i n)) :
    Mean (fun n => loss (Query.panel J n) (⋃ i, L i n)) 0 := by
  refine finite_mean (fun i n => loss ((J i).vote n) (⋃ j, L j n))
    ?_ (fun _ => measureReal_nonneg) (fun n => panel_le J n _)
  intro i
  exact finite_mean (fun j n => loss ((J i).vote n) (L j n))
    (fun j => line _ (thin j)) (fun _ => measureReal_nonneg)
    (fun n => union_le (vote_search (J i) n).answer _)

theorem axes [Fintype ι] {κ : Type} [Fintype κ] (J : ι → Query)
    {L : κ → ℕ → Set Site} (along : ∀ i n, ∃ a : ℤ,
      (∀ x ∈ L i n, x.1 = a) ∨ (∀ x ∈ L i n, x.2 = a)) :
    Mean (fun n => loss (Query.panel J n) (⋃ i, L i n)) 0 := by
  apply seams
  intro i n
  obtain ⟨_,h|h⟩ := along i n
  · exact column h
  exact row h

#print axioms seams
#print axioms axes

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
