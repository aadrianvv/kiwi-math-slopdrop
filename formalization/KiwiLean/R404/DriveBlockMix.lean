import KiwiLean.R404.DriveReadUnion

/-! An arbitrary event supported in the repainted region is
decorrelated from the panel up to the exact refill error. The bound
holds simultaneously over all events on the region. -/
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


theorem decorrelate (a : MeasurableSet A) (b : MeasurableSet B) (loc : SiteLocal U B) :
    |Exact.mass (A ∩ B)-Exact.mass A * Exact.mass B| ≤ loss A U := by
  let E := alt U (A ∩ B)
  let G := A ×ˢ B
  have eq : pairs.real E = Exact.mass (A ∩ B) :=
    (refresh_preserves U).measureReal_preimage (a.inter b).nullMeasurableSet
  have eq' : pairs.real G = Exact.mass A * Exact.mass B := measureReal_prod_prod ..
  have sub : errors E G ⊆ flips A U := by
    rintro ⟨ω,ν⟩
    have q : refresh U ω ν ∈ B ↔ ν ∈ B := loc fun _ h => refresh_in h _ _
    simp only [flips,errors,Set.mem_union,Set.mem_sdiff,E,G,alt,mem_preimage,mem_inter_iff,
      mem_prod,empty,q]
    tauto
  have l := measureReal_sdiff_add_inter (μ:=pairs) (s:=E) (a.prod b)
  have r := measureReal_sdiff_add_inter (μ:=pairs) (s:=G)
    (show MeasurableSet E from (refresh_preserves U).measurable (a.inter b))
  rw [inter_comm G] at r
  have high : pairs.real (E \ G) ≤ loss A U :=
    measureReal_mono (subset_union_left.trans sub)
  have low : pairs.real (G \ E) ≤ loss A U :=
    measureReal_mono (subset_union_right.trans sub)
  rw [← eq,← eq']
  change pairs.real (E \ G) + pairs.real (E ∩ G) = pairs.real E at l
  have s : 0 ≤ pairs.real (G \ E) := measureReal_nonneg
  have t : 0 ≤ pairs.real (E \ G) := measureReal_nonneg
  rw [abs_le]
  constructor <;> linarith

#print axioms decorrelate

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
