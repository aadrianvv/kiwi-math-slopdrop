import KiwiLean.R404.DriveOutsideSeparate
import KiwiLean.R404.DriveOutsideRead

/-! The passage in the untouched exterior plus a fresh interior is the
literal crossing on the spliced field. Either its two marked sides
connect, or the two complementary sides connect in the other colour. -/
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

open KiwiLean.R404.GPSRoom KiwiLean.R404.GPSRoom.Signals

open PivotalAngle Boundary KS.Hex
variable {J' K' A' B' L' : Set Site}

def exterior (V U : Set Site) (ω : Config) (b : Bool) :=
  (V \ U) ∩ bit ω b

theorem splice (sub : U ⊆ V) :
    exterior V U ν b ∪ (U ∩ bit ω b) = V ∩ bit (refresh U ν ω) b := by
  ext x
  by_cases m : x ∈ U
  · simp [exterior,m,sub m,bit,refresh_in m]
  simp [exterior,m,bit,refresh_out m]

theorem either (E : Pointed V) {p q r s : ℝ} (pq : p ≤ q) (qr : q ≤ r)
    (rs : r ≤ s) (sp : s ≤ p+2*π) (sub : U ⊆ V) :
    ω ∈ passage (exterior V U ν b) U (side E p q) (side E r s) b ∨
    ω ∈ passage (exterior V U ν (!b)) U (side E q r) (side E s (p+2*π)) (!b) := by
  simp only [passage,mem_ofPred_eq,splice sub,side_iff inter_subset_left]
  have cov := RimDuality.cover (refresh U ν ω) (!b) (V:=V)
  rw [Bool.not_not] at cov
  exact chart_hex E cov pq qr rs sp

#print axioms either

end Outside

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
