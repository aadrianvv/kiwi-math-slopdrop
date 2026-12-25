import KiwiLean.R398.Dec25StripMove
import KiwiLean.R398.MirrorGrowth
/-! Exact proof split from R398/StripRSWUnconditional; no new RSW assumption. -/
namespace KiwiLean.R398.Arm.RingRSW
open Set MeasureTheory KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

theorem grown_translated_lower {k : ℕ} (hk : 2 ≤ k) (x y : ℤ) :
    p0 ≤ (siteLaw critical).real (horizontalRect x y (16*k) (15*k)) :=
  (grown_crossing_lower hk).trans (horizontalRect_move_lower _ _ _ _ _ _)

theorem grown_vertical_lower {k : ℕ} (hk : 2 ≤ k) (x y : ℤ) :
    p0 ≤ (siteLaw critical).real (verticalRect x y (15*k) (15*k)) := by
  let μ := siteLaw critical
  let n := 15*k
  let H := horizontalRect 0 0 n n
  let V := verticalRect 0 0 n n
  have h1 : p0 ≤ μ.real H := (grown_translated_lower hk 0 0).trans
    (measureReal_mono (horizontalRect_shorten (by dsimp [n]; omega) (by dsimp [n]; omega) le_rfl))
  have mH := (local_horizontalRect 0 0 n n).measurableSet (axisRectangle_finite 0 0 n n)
  have eq := ((measurePreserving_orientConfig true false critical).measureReal_preimage mH.nullMeasurableSet).symm
  have sub : orientConfig true false ⁻¹' H ⊆ V := by
    rintro ω ⟨l,r,hl,hr,p⟩
    exact ⟨orientSite true false l,orientSite true false r,hl,hr,
      p.orient_of_mapsTo true false (fun _ h => ⟨h.1,⟨h.2.2,h.2.1⟩⟩)⟩
  exact ((h1.trans eq.le).trans (measureReal_mono sub)).trans (verticalRect_shift_lower x y n n)


end
end KiwiLean.R398.Arm.RingRSW
