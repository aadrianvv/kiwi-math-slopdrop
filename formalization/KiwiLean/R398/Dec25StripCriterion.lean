import KiwiLean.R398.Dec25StripBounds
import KiwiLean.R398.ArmMeasure
namespace KiwiLean.R398.Arm.RingRSW
open Set MeasureTheory KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

theorem allOpen_event_pos (S : Finset Site) :
    0 < (siteLaw critical).real ((S : Set Site).pi (fun _ => ({true} : Set Bool))) := by
  rw [all_open]
  exact pow_pos (by norm_num) _

theorem open_from_finiteBox {U : Set Site} (E : Set Config) (S : Finset Site)
    (hu : U.Finite) (hS : S = hu.toFinset)
    (hE : E = (S:Set Site).pi (fun _ => ({true}:Set Bool))) {w : Config} (hw : w∈E) :
    U ⊆ openSites w := by
  intro z hz
  have zs : z ∈ S := hS ▸ hu.mem_toFinset.mpr hz
  rw [hE] at hw
  exact hw z zs

/-- The actual, fixed-critical site law has the one ordinary
unconditioned strip crossing bound used by the earlier packet. -/
theorem assemble_stripRSW : ∃ p : ℝ, StripRSW p := by
  let μ := siteLaw critical
  let S := (finite_boxAround 0 26000).toFinset
  let E := (S : Set Site).pi (fun _ => ({true} : Set Bool))
  have pE : 0 < μ.real E := allOpen_event_pos S
  refine ⟨min (p0^40001) (μ.real E),lt_min (pow_pos p0_pos _) pE,?_⟩
  intro n _
  by_cases hn : 32 ≤ n
  · exact (min_le_left _ _).trans (big_strip_lower hn)
  · refine (min_le_right _ _).trans (measureReal_mono ?_)
    intro ω hw
    exact small_strip_from_opened_box (by omega)
      (open_from_finiteBox E S (finite_boxAround 0 26000) rfl rfl hw)

#print axioms assemble_stripRSW
end
end KiwiLean.R398.Arm.RingRSW
