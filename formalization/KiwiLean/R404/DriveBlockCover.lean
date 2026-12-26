import KiwiLean.R404.DriveBlockArray
import KiwiLean.R404.DriveBlockSubset

/-! An arbitrary subset of a translated array of inner squares may
be refilled at the combined cost of those squares. -/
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


def patches (F : Finset Site) (t : ℕ) := ⋃ z ∈ F, boxAround z (t/4)

theorem patches_loss (m : MeasurableSet A) (F : Finset Site) (t : ℕ) :
    loss A (patches F t) ≤ ∑ z ∈ F, loss A (boxAround z (t/4)) := by
  induction F using Finset.induction_on with
  | empty => simp [patches,loss,errors]
  | @insert x F no ih =>
    rw [Finset.sum_insert no,patches,Finset.set_biUnion_insert]
    exact (subadd m _ _).trans (add_le_add le_rfl ih)

theorem patches_moved (s : U ⊆ patches F t) (v : Site) :
    drag v U ⊆ patches (displaced F v) t := by
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨z,l⟩ := mem_iUnion.mp (s m)
  obtain ⟨q,a⟩ := mem_iUnion.mp l
  exact mem_iUnion.mpr ⟨v+z,mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ q,by
    change latticeDist (v+z) (v+x) ≤ t/4
    rwa [latticeDist_add_left]⟩⟩

theorem combined (m : MeasurableSet A) (s : U ⊆ patches F t) (h : Aligned F t)
    (p : 0 < t) (r : ℕ) :
    ∑ i ∈ Finset.range r, loss A (drag (shift t i) U) ≤
      2 * ∑ z ∈ (Finset.range r).biUnion (fun i => displaced F (shift t i)),
        loss A (boxAround z (t/4)) := by
  have dis : (Finset.range r : Set ℕ).PairwiseDisjoint (fun i => displaced F (shift t i)) := by
    intro i _ j _ e
    apply Finset.disjoint_left.mpr
    intro x a b
    have mem : x ∈ boxAround x t := by simp [boxAround,latticeDist_self]
    exact Set.disjoint_left.mp (diff h p i j e a b) mem mem
  rw [Finset.sum_biUnion dis,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (subset_loss m (patches_moved s _)).trans
      (mul_le_mul_of_nonneg_left (patches_loss m _ _) (by norm_num))

#print axioms combined

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
