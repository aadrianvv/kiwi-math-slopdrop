import KiwiLean.R404.Dec24ShapeCappedRadiusSource
import KiwiLean.R404.Dec24ShapeGridFisher
import KiwiLean.R404.Dec24ShapeScalarCompact
import KiwiLean.R404.Dec24ShapeOuterInterpolation
import KiwiLean.R404.Dec24ShapeRadiusExponential
import KiwiLean.R398.OuterFaceCycle
import KiwiLean.R398.CrosscutSeparation
/-! The exact-size conditional radius tail, on a compact raw near-critical
bias and a positive compact rescaled population interval. The event, scalar
mass and Fourier bound use the same iid triangular site law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory OrdinaryArms Clock ProbabilityTheory RectangleCrossing
open scoped ENNReal Topology ProbabilityTheory
theorem grid_tail_from_published_and_scalar {ε q g h Λ c d u v:ℝ} (P:PublishedStrips ε q g h)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(lp:0<Λ)(dp:0<d)(up:0<u)(vp:0<v)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d))
    (scalar:ScalarLLT):GridTail Λ u v:=by
  obtain ⟨t,K,k,shield,q₀,a,b,c₃,e,ti,Kp,kp,sh,ep,Q,Q1,ap,bp,cp,win⟩:=
    published_four_grid P amp oneWord lp dp sharp4 sharp1
  obtain ⟨B,hB,D,hD,interp⟩:=conditional_radius_exponential_from_capped ti Kp kp sh ep Q Q1 ap bp cp simpleOuterFaceBoundary
  obtain ⟨l,hl,lows⟩:=scalar_lower_on_window scalar lp up vp
  obtain ⟨C,hC,caps⟩:=capped_radius_from_published P amp oneWord lp dp (show 0≤v+B+1 by linarith) sharp4 sharp1
  refine ⟨Real.sqrt (4*D*C)/l *Real.exp (shapeRate/2),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),win,eventually_four lows,eventually_four caps] with s sp W L cap p band n hn hn' z zp
  obtain ⟨pl,pr,H⟩:=W p band
  have sides:CrosscutTwoSides s:=fun f=>⟨(f.trace_subset_both_closures sp).1,(f.trace_subset_both_closures sp).2,f.upper_lower_disjoint⟩
  apply interpolate_outer_radii sp p hB hl hn' (cap p band) _ z zp
  intro J jr
  dsimp only
  intro tail
  have Z:=interp sp sides p pl pr H J jr n (l:=l) (C:=C) (x:=shapeRate*((J:ℝ)/((4*s:ℕ):ℝ))) hl hC (L p band n hn hn') tail
  simpa only [conditionedRadius,ENNReal.ofReal_natCast] using Z
theorem compact_radius_from_published_and_scalar {ε q g h Λ c d u v:ℝ} (P:PublishedStrips ε q g h)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(lp:0<Λ)(dp:0<d)(up:0<u)(vp:0<v)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d))
    (scalar:ScalarLLT):CompactRadiusTail Λ u v:=
  compact_of_grid up.le vp.le (grid_tail_from_published_and_scalar P amp oneWord lp dp up (by positivity) sharp4 sharp1 scalar)
#print axioms compact_radius_from_published_and_scalar
end KiwiLean.R404.Triangular.Shape
