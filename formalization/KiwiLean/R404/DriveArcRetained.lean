import KiwiLean.R404.DriveArcFresh
import KiwiLean.R404.DriveReach

/-! All nested wired arcs on the same board retain genuine domains
of large radius outside one common small exceptional event. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

theorem radius_tail {η : ℝ} (p : 0 < η) :
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ V : Set Site, Domain V → R ≤ radius V →
      ∃ E : Set Config, MeasurableSet E ∧ (crit).real E ≤ η ∧
        ∀ ω ∉ E, ∀ W, Disjoint V W →
          Domain (region V W ω) ∧ c * radius V ≤ radius (region V W ω) := by
  obtain ⟨c,R,cp,rp,est⟩ := core_radius_tail p
  refine ⟨c,R,cp,rp,?_⟩
  intro V dom big
  obtain ⟨E,me,small,safe⟩ := est V dom big
  refine ⟨E,me,small,?_⟩
  intro ω clear W sep
  have pos := (mul_pos cp (rp.trans_le big)).trans_le (safe ω clear)
  have zero := Transform.zero_mem_of_crad pos
  have inc := tileRegion_mono (contains_core sep ω)
  have origin : 0 ∈ region V W ω := by
    by_contra miss
    have out : (0:ℂ) ∈ (tileRegion (region V W ω))ᶜ := by
      rw [outside_tiles]
      exact mem_union.mpr ⟨0,miss,origin_tile⟩
    exact out (inc zero)
  have d := region_domain dom sep origin
  obtain ⟨r,b⟩ := tileRegion_bound d.1
  exact ⟨d,(safe ω clear).trans (crad_mono zero inc b)⟩

#print axioms radius_tail

end Shadow

end
end KiwiLean.R404.Triangular.Drive
