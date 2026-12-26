import KiwiLean.R404.DriveForceCharge
import KiwiLean.R404.DriveBlockAll

/-! Uniform sublinear total cost of arbitrary interior recolorings.
The bound holds for the full range of lattice sizes, with no
hypothesis of a four-arm exponent or prior scaling limit. -/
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


theorem forced (T : Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, 80 ≤ t → ∀ n : ℕ, K*t ≤ n →
      ∀ R : ℕ, n ≤ R*t → ∀ F : Finset Site, Separated F t →
      (∀ z ∈ F, Room T n z (t/4)) →
        ∑ z ∈ F, Exact.mass (switchable (T.vote n) (boxAround z (t/16))) ≤ ε*R := by
  obtain ⟨q,qp,rsw⟩ := critical_centered_annularSearch
  obtain ⟨K,k,cost⟩ := all_blocks T (ε:=ε*q/2) (by positivity)
  refine ⟨K,k,?_⟩
  intro t ht n big R high F sep room
  apply le_of_mul_le_mul_right _ qp
  have sm : 20 ≤ t/4 := by omega
  have one (z) (m : z ∈ F) :
      Exact.mass (switchable (T.vote n) (boxAround z (t/16))) * q ≤
        2*loss (T.vote n) (boxAround z (t/4)) := by
    have d := charge (fun _ _ l => vote_monotone T n l) (fun _ _ e => Query.vote_local T e)
      ((finite_boxAround ..).subset cover) (shields (room z m) sm)
    rw [Nat.div_div_eq_div_mul,show 4*4 = 16 by rfl] at d
    exact (mul_le_mul_of_nonneg_left (rsw z _ sm) measureReal_nonneg).trans d
  rw [Finset.sum_mul]
  apply (Finset.sum_le_sum one).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (cost t ht n big R high F sep) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring)

theorem critical_box {T : Query} (a : EqOn ω ν Uᶜ)
    (h : ¬ (ω ∈ T.vote n ↔ ν ∈ T.vote n)) : ω ∈ switchable (T.vote n) U := by
  have up : IsUpperSet (T.vote n) := fun _ _ l => vote_monotone T n l
  obtain ⟨l,r⟩ := force_le a
  obtain ⟨left,right⟩ := nested up U
  refine ⟨?_,?_⟩
  · by_cases s : ω ∈ T.vote n
    · exact right s
    exact up r (by tauto)
  intro w
  exact h ⟨fun _ => up l w,fun _ => left w⟩

#print axioms forced

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
