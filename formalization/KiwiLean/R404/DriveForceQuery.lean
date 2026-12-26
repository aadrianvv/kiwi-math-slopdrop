import KiwiLean.R404.DriveForceCharge
import KiwiLean.R404.DriveBlockSmall

/-! Every potentially decisive block must be examined by both
searches, even if it is incident to a board wall or terminal. -/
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


theorem queried_if (h : Search A W) (fin : U.Finite) :
    switchable A U ⊆ queried W U := by
  rintro ω ⟨yes,no⟩
  by_contra miss
  have one (b : Bool) : paint U b ω ∈ A ↔ ω ∈ A := by
    let V := {i ∈ U | ω i ≠ b}
    have s : V ⊆ U := fun _ h => h.1
    have eq : paint U b ω = invert V ω := by
      funext i
      by_cases a : i ∈ U
      · cases p : ω i <;> cases b <;> simp [invert,V,a,p,paint]
      simp [invert,V,a,paint]
    have off : ω ∉ queried W V := fun q => miss (member.mpr (by
      obtain ⟨i,m,l⟩ := member.mp q
      exact ⟨i,s m,l⟩))
    rw [eq]
    exact (unseen h (fin.subset s) off).1
  exact no ((one false).mpr ((one true).mp yes))

theorem single_switch {δ : ℝ} (p : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 20 ≤ t → ∀ n : ℕ, K*t ≤ n → ∀ (T : Query) (z : Site),
      Exact.mass (switchable (T.vote n) (boxAround z t)) ≤ δ := by
  obtain ⟨K,k,cost⟩ := low_search p
  refine ⟨K,k,?_⟩
  intro t ht n big T z
  rcases cost t ht n big T z with a|b
  · exact (measureReal_mono (queried_if (vote_search T n) (finite_boxAround ..))).trans a
  exact (measureReal_mono (queried_if (reverse_search T n) (finite_boxAround ..))).trans b

#print axioms single_switch

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
