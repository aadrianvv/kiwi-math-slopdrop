import KiwiLean.R404.DriveBlockStrips
import KiwiLean.R404.DriveBlockCover

/-! A bounded strip decomposes exactly into nine subsets of the
parallel arrays. We use only those blocks that actually meet it. -/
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


def split (b : Bool) (w : ℕ) (U : Set Site) (i : Fin 9) :=
  {x ∈ U | batch b w x = i}

theorem split_union (b : Bool) (w : ℕ) (U : Set Site) : ⋃ i, split b w U i = U := by
  ext x
  simp [split]

theorem split_array {a : ℤ} {w : ℕ} (p : 0 < w) (h : Strip b a w U) (fin : U.Finite)
    (i : Fin 9) : ∃ F, Aligned F (4*w) ∧ split b w U i ⊆ patches F (4*w) := by
  let G := fin.toFinset.filter (fun x => batch b w x = i)
  have pick (x) : x ∈ G ↔ x ∈ U ∧ batch b w x = i := by simp [G]
  refine ⟨G.image (spot b a w),⟨?_,b,a,?_⟩,?_⟩
  · intro x l y r d
    obtain ⟨u,m,rfl⟩ := Finset.mem_image.mp l
    obtain ⟨v,q,rfl⟩ := Finset.mem_image.mp r
    exact batch_sep p (((pick _).mp m).2.trans ((pick _).mp q).2.symm) d
  · intro x l
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp l
    exact transverse ..
  rintro x ⟨m,q⟩
  exact mem_iUnion.mpr ⟨spot b a w x,mem_iUnion.mpr
    ⟨Finset.mem_image_of_mem _ ((pick x).mpr ⟨m,q⟩),in_spot p (h x m)⟩⟩

#print axioms split_array

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
