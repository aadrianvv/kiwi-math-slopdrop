import KiwiLean.R404.DriveReadUnion

/-! Any two critical samples agreeing off the seam have disagreement
cost at most twice that of an independent refill. Arbitrary dependence
between the two fields on and off the seam is allowed. -/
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

def different (A : Set Config) :=
  errors (Prod.fst ⁻¹' A) (Prod.snd ⁻¹' A : Set (Config × Config))

structure Coupled (U : Set Site) (μ : Measure (Config × Config)) : Prop where
  left : MeasurePreserving Prod.fst μ crit
  right : MeasurePreserving Prod.snd μ crit
  outside : ∀ᵐ p ∂μ, EqOn p.1 p.2 Uᶜ

theorem Coupled.bound {μ : Measure (Config × Config)} [IsProbabilityMeasure μ]
    (h : Coupled U μ) (m : MeasurableSet A) :
    μ.real (different A) ≤ 2*loss A U := by
  let f := Prod.map (Prod.fst (α:=Config) (β:=Config)) (id : Config → Config)
  let g := Prod.map (Prod.snd (α:=Config) (β:=Config)) (id : Config → Config)
  let ρ := μ.prod (crit)
  have p := h.left.prod (MeasurePreserving.id (crit))
  have q := h.right.prod (MeasurePreserving.id (crit))
  have t : MeasurePreserving Prod.fst ρ μ := measurePreserving_fst
  have sub : Prod.fst ⁻¹' different A ≤ᵐ[ρ] f ⁻¹' flips A U ∪ g ⁻¹' flips A U := by
    filter_upwards [t.quasiMeasurePreserving.ae h.outside] with y off
    have eq : refresh U y.1.1 y.2 = refresh U y.1.2 y.2 := by
      funext i
      by_cases a : i ∈ U
      · rw [refresh_in a,refresh_in a]
      rw [refresh_out a,refresh_out a]
      exact off a
    change y ∈ Prod.fst ⁻¹' different A → y ∈ f ⁻¹' flips A U ∪ g ⁻¹' flips A U
    rcases y with ⟨⟨ω,ν⟩,ξ⟩
    change refresh U ω ξ = refresh U ν ξ at eq
    simp only [different,flips,alt,f,g,mem_preimage,Prod.map_apply,id_eq,empty,
      errors,Set.mem_union,Set.mem_sdiff,eq]
    tauto
  have ms : MeasurableSet (different A) := by
    have a : MeasurableSet (Prod.fst ⁻¹' A : Set (Config × Config)) := measurable_fst m
    have b : MeasurableSet (Prod.snd ⁻¹' A : Set (Config × Config)) := measurable_snd m
    exact (a.diff b).union (b.diff a)
  have a : ρ.real (f ⁻¹' flips A U) = loss A U :=
    p.measureReal_preimage (flip_meas m U).nullMeasurableSet
  have b : ρ.real (g ⁻¹' flips A U) = loss A U :=
    q.measureReal_preimage (flip_meas m U).nullMeasurableSet
  rw [← t.measureReal_preimage ms.nullMeasurableSet,two_mul]
  exact (ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono_ae sub)).trans
    ((measureReal_union_le ..).trans (add_le_add a.le b.le))

#print axioms Coupled.bound

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
