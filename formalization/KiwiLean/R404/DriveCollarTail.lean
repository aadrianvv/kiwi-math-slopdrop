import KiwiLean.R404.DriveCollarDouble
import KiwiLean.R404.DriveArcRetained

/-! One exceptional set controls every simultaneous query and every
possible recoloring in the protected disk. Its relative radius can be
chosen independently of the shape, the number of boards and all marks. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

namespace Collar

variable {x y : Site}

open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)

variable {P Q U : Set Site}


open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {ι : Type} {n : ℕ} {T : Query}

theorem guard_tail {ε : ℝ} (ep : 0 < ε) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ U, Domain U → R ≤ radius U →
      ∃ E : Set Config, MeasurableSet E ∧ (crit).real E ≤ ε ∧
        ∀ ω ∉ E, disk (c * radius U) ⊆ guard U ω := by
  obtain ⟨c,R,cp,rp,est⟩ := radius_tail (half_pos ep)
  refine ⟨c/2048,R,by positivity,rp,?_⟩
  intro U d big
  obtain ⟨E,me,small,safe⟩ := est U d big
  have law : MeasurePreserving flipColors crit crit :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  have ok (ω : Config) (clear : ω ∉ E) : disk (c/2048 * radius U) ⊆ core U ω := by
    obtain ⟨D,s⟩ := safe ω clear _ disjoint_compl_right
    rw [full d] at D s
    intro x h
    by_contra miss
    have ub := radius_le_exterior_center D miss
    have pn : 0 ≤ euclideanRadius x := norm_nonneg _
    change euclideanRadius x ≤ _ at h
    linarith only [s,ub,mul_le_mul_of_nonneg_right pi_le_four pn,h,mul_pos cp (rp.trans_le big)]
  refine ⟨E ∪ flipColors ⁻¹' E,me.union (me.preimage measurable_flipColors),
    (measureReal_union_le ..).trans ?_,fun ω clear x hx =>
      ⟨ok _ (fun h => clear (Or.inl h)) hx,ok _ (fun h => clear (Or.inr h)) hx⟩⟩
  rw [law.measureReal_preimage me.nullMeasurableSet]
  exact (add_le_add small small).trans_eq (add_halves ε)

theorem simultaneous {ε : ℝ} (ep : 0 < ε) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ U, Domain U → R ≤ radius U →
      ∃ E : Set Config, MeasurableSet E ∧ (crit).real E ≤ ε ∧
        ∀ ω ∉ E, ∀ ν : Config, (∀ x ∉ disk (c * radius U), ω x = ν x) →
          ∀ (ι : Type) (F : ι → Query) (n : ℕ), Fits U F n → Apart U F n →
            ∀ i, ω ∈ (F i).vote n ↔ ν ∈ (F i).vote n := by
  obtain ⟨c,R,p,r,est⟩ := guard_tail ep
  refine ⟨c,R,p,r,?_⟩
  intro U d big
  obtain ⟨E,me,small,good⟩ := est U d big
  exact ⟨E,me,small,fun ω clear ν same _ _ _ loc off =>
    all_votes d loc off fun _ h => same _ fun m => h (good ω clear m)⟩

#print axioms simultaneous

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
