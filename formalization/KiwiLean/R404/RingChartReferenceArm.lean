import KiwiLean.R404.RingBankEndpointTrim
import KiwiLean.R404.RingSpanningGeometry
import KiwiLean.R398.PeelBand
/-! The same macroscopic far set works for every child, so the signed
mixed-price cannot silently change its outer target at each refinement. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
theorem away_from_child {V:Set Site}(D:Pointed V){a θ w s b:ℝ}
    (mark:θ∈Icc a (a+w))(gap:s+w<b){y:Site}(far:b≤D.tipDist a y):s<D.tipDist θ y:=by
  have d:|θ-a|≤w:=by rw [abs_of_nonneg (sub_nonneg.mpr mark.1)];linarith only [mark.2]
  have shift:= (Boundary.upper θ a).trans d
  change b≤dist (D.relative (center y)) (direction a) at far
  change s<dist _ _
  linarith only [far,dist_triangle (D.relative (center y)) (direction θ) (direction a),shift,gap]
theorem cap_cross_le_native_arm {V F:Set Site}(D:Pointed V){a u b:ℝ}
    (far:∀y∈F,b≤D.tipDist a y):
    (siteLaw critical).real (roomPortCross V {x|D.tipDist a x≤u} F)≤
      (siteLaw critical).real (arm V (D.tipDist a) u b):=by
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨x,hx,y,hy,way⟩
  exact ⟨x,y,hx,far y hy,way⟩
#print axioms away_from_child
#print axioms cap_cross_le_native_arm
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
