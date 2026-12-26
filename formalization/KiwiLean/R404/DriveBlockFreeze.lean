import KiwiLean.R404.DriveReadUnion

/-! One can choose a deterministic filling of the deleted strips
whose prediction error on the original coloring is no larger than
the disagreement probability under an independent refill. -/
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


def frozen (A : Set Config) (U : Set Site) (ν : Config) :=
  (fun ω => refresh U ω ν) ⁻¹' A

theorem frozen_meas (m : MeasurableSet A) (U : Set Site) (ν : Config) :
    MeasurableSet (frozen A U ν) :=
  ((refresh_preserves U).measurable.comp (measurable_id.prodMk measurable_const)) m

theorem frozen_off (A : Set Config) (U : Set Site) (ν : Config) :
    SiteLocal Uᶜ (frozen A U ν) := by
  intro ω ξ e
  have eq : refresh U ω ν = refresh U ξ ν := by
    funext x
    by_cases q : x ∈ U
    · rw [refresh_in q,refresh_in q]
    rw [refresh_out q,refresh_out q,e x q]
  simp only [frozen,mem_preimage,eq]

theorem freeze (m : MeasurableSet A) (U : Set Site) :
    ∃ ν, Exact.mass (errors A (frozen A U ν)) ≤ loss A U := by
  let f := (flips A U).indicator (fun _ => (1:ℝ))
  have a := flip_meas m U
  have h : Integrable f pairs := (integrable_const _).indicator a
  obtain ⟨ν,cost⟩ := exists_le_integral h.integral_prod_right
  refine ⟨ν,?_⟩
  have eq : (fun ω => f (ω,ν)) = yes (errors A (frozen A U ν)) := by
    funext ω
    simp only [f,flips,yes,indicator_apply,alt,errors,Set.mem_union,Set.mem_sdiff,
      mem_preimage,frozen,empty]
  have pay : (∫ ω, f (ω,ν) ∂crit) = Exact.mass (errors A (frozen A U ν)) := by
    rw [eq,yes,integral_indicator (error_meas m (frozen_meas m U ν)),setIntegral_const,
      smul_eq_mul,mul_one]
    rfl
  change (∫ ω, f (ω,ν) ∂crit) ≤ ∫ ξ, ∫ ω, f (ω,ξ) ∂crit ∂crit at cost
  rw [← integral_prod_symm f h,pay] at cost
  unfold f at cost
  rw [integral_indicator a,setIntegral_const,smul_eq_mul,mul_one] at cost
  exact cost

#print axioms freeze

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
