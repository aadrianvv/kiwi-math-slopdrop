import KiwiLean.R404.Dec24GPSWiredBoxShields
import KiwiLean.R404.Dec24GPSScaledCentre
import KiwiLean.R404.Dec24GPSActualWiredSandwich
import KiwiLean.R404.TriangularShortcutGoodRadii

/-! A true wired block hit differs from an ordinary unrestricted
off-centre annulus crossing by at most one mesh step. This is a
samplewise inclusion, not a heuristic identification of endpoint
conventions. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real Metric MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Topology

theorem located_is_ordinary_disk {R :ℝ} (rp:0<R) (o:PhysicalPlane) (b:ℝ):
    locatedDisk R o b = gpsCenterDisk (R • asComplex o) (R*b) := by
  ext x
  change dist (scaledEquilateral R x) o≤b ↔ dist (center x) (R • asComplex o)≤R*b
  rw [←unscale_actual_center rp x,dist_smul₀,Real.norm_eq_abs,abs_of_pos rp,asComplex_dist]
  exact (mul_le_mul_iff_right₀ rp).symm

theorem offset_wired_sandwich {R r b:ℝ} (rp:0<R) (z o:PhysicalPlane)
    (room:r+dist z o≤b) (ω:Config) :
    (shortcutConnection R (closedBall z r) (shortcutClosedExterior o (b+R⁻¹)) ω →
      ω∈wiredMeets (locatedDisk R o b) (locatedDisk R z r)) ∧
    (ω∈wiredMeets (locatedDisk R o b) (locatedDisk R z r) →
      shortcutConnection R (closedBall z r) (shortcutClosedExterior o (b-R⁻¹)) ω) := by
  constructor
  · rintro ⟨x,y,hx,hy,W⟩
    have out:y∉locatedDisk R o b:=by
      change b+R⁻¹≤dist (scaledEquilateral R y) o at hy
      intro contra
      change dist (scaledEquilateral R y) o≤b at contra
      linarith only [hy,contra,inv_pos.mpr rp]
    exact ⟨x,hx,y,out,(walk_reverse W).mono subset_union_left⟩
  · rintro ⟨x,hx,y,hy,W⟩
    have ix:x∈locatedDisk R o b:=by
      change dist (scaledEquilateral R x) o≤b
      exact (dist_triangle _ z _).trans ((add_le_add
        (show dist (scaledEquilateral R x) z≤r from hx) (le_refl (dist z o))).trans room)
    obtain ⟨v,_,wp,w,out,e⟩:=walk_to_exit ix (walk_reverse W) hy
    have far : b<dist (scaledEquilateral R w) o:=lt_of_not_ge out
    have near:=adjacent_dist_scaledEquilateral_le rp o e
    refine ⟨x,v,hx,?_,wp.mono (fun _ q=>q.1.resolve_right (fun k=>k q.2))⟩
    change b-R⁻¹≤dist (scaledEquilateral R v) o
    linarith only [far,near]

#print axioms located_is_ordinary_disk
#print axioms offset_wired_sandwich
end KiwiLean.R404.GPSOccupation
end
