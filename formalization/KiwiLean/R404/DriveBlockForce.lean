import KiwiLean.R404.DriveReadUnion

/-! The oscillation under arbitrary changes in a finite patch is
bounded by the difference of the all-white and all-black prices.
The two tests stay increasing and read the same finite support. -/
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


def paint (U : Set Site) (b : Bool) (ω : Config) : Config := fun x => if x ∈ U then b else ω x
def force (U : Set Site) (b : Bool) (A : Set Config) := paint U b ⁻¹' A

theorem upper (up : IsUpperSet A) (U : Set Site) (b : Bool) : IsUpperSet (force U b A) := by
  intro ω ν le m
  refine up (show paint U b ω ≤ paint U b ν from ?_) m
  intro x
  by_cases q : x ∈ U <;> simp [paint,q,le x]

theorem local_force (loc : SiteLocal S A) (U : Set Site) (b : Bool) :
    SiteLocal S (force U b A) := by
  intro ω ν e
  apply loc
  intro x m
  simp [paint,e x m]

theorem force_le (e : EqOn ω ν Uᶜ) : paint U false ω ≤ ν ∧ ν ≤ paint U true ω := by
  constructor <;> intro i <;> by_cases q : i ∈ U
  · simp [paint,q]
  · simp [paint,q,e q]
  · simp [paint,q]
  simp [paint,q,e q]

theorem nested (up : IsUpperSet A) (U : Set Site) :
    force U false A ⊆ A ∧ A ⊆ force U true A :=
  ⟨fun ω h => up (force_le (U:=U) (ω:=ω) (ν:=ω) (fun _ _ => rfl)).1 h,fun ω h => up (force_le (U:=U) (ω:=ω) (ν:=ω) (fun _ _ => rfl)).2 h⟩

theorem oscillation (up : IsUpperSet A) (loc : SiteLocal S A) (fin : S.Finite) (U : Set Site) :
    loss A U ≤ Exact.mass (force U true A) - Exact.mass (force U false A) := by
  have sub : flips A U ⊆ alt ∅ (force U true A \ force U false A) := by
    rintro ⟨ω,ν⟩
    simp only [flips,errors,Set.mem_union,Set.mem_sdiff,alt,mem_preimage,empty]
    have same : EqOn ω (refresh U ω ν) Uᶜ := fun _ h => (refresh_out h ω ν).symm
    obtain ⟨l,r⟩ := force_le same
    have a := nested up U
    rintro (⟨p,q⟩|⟨p,q⟩)
    · exact ⟨a.2 p,fun m => q (up l m)⟩
    exact ⟨up r p,fun m => q (a.1 m)⟩
  have m (b) := (local_force loc U b).measurableSet fin
  refine (measureReal_mono (μ:=pairs) sub).trans ?_
  have eq := (refresh_preserves ∅).measureReal_preimage ((m true).diff (m false)).nullMeasurableSet
  exact eq.le.trans_eq (measureReal_sdiff ((nested up U).1.trans (nested up U).2) (m false))

#print axioms oscillation

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
