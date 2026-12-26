import KiwiLean.S0003.StarFiniteRadius
import KiwiLean.S0003.SharpTrialCapacity
/-! Variational upper bound for the actual finite union of translated and
shrunk closed balls, in the same normalization as the sharp two-ball and
finite-union lower bounds. Coincident balls require no special case. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
variable {ι H:Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_finite_obstacle_trial (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (bp:0<β) (dim:Module.finrank ℝ H=β+2) (Y:ι→H) {B ζ δ:ℝ} (dp:0<δ)
    (off:δ*B≤1/8) (shr:ζ*δ≤1/4) (zn:0≤ζ) (bd:∀i,‖Y i‖≤B)
    {a σ:ℝ} (ap:0<a) (a1:a<1) (sp:0<σ) (s1:σ<1):
    ∃F:H→ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀x,(2+δ^2*log (Fintype.card ι))/a≤‖x‖→F x=0) ∧
      (∀x∈(⋃i,closedBall (δ • Y i) (1-ζ*δ)),F x=1) ∧ (∀x,0≤F x ∧ F x≤1) ∧
      (∫x,‖fderiv ℝ F x‖^2 ∂μ)/2 ≤ ((1-σ)⁻¹/(1-a))^2*
        starMajorantPrice μ β (softStarRadius δ ζ Y) (δ*B):=by
  have lg:0≤log (Fintype.card ι):=log_nonneg (by exact_mod_cast Fintype.card_pos (α:=ι))
  have A:0<2+δ^2*log (Fintype.card ι):=by positivity
  apply actual_star_smooth_majorant μ β bp dim (softStarRadius δ ζ Y) (softStarRadius_contDiff ..)
    _ (l:=1/2) (by norm_num) A _ (fun e _=>softStarRadius_gradient dp ζ Y bd e)
    (fun _ hx=>softStarRadius_covers dp ζ Y hx) ap a1 sp s1
  intro e h
  obtain ⟨low,high⟩:=softStarRadius_limits dp ζ Y bd h
  constructor
  · linarith only [low,shr,off]
  · nlinarith only [high,off,mul_nonneg zn dp.le]

theorem actual_finite_obstacle_capacity_upper (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (bp:0<β) (dim:Module.finrank ℝ H=β+2) (Y:ι→H) {B ζ δ:ℝ} (dp:0<δ)
    (off:δ*B≤1/8) (shr:ζ*δ≤1/4) (zn:0≤ζ) (bd:∀i,‖Y i‖≤B):
    smoothCapacity μ (⋃i,closedBall (δ • Y i) (1-ζ*δ))≤
      starMajorantPrice μ β (softStarRadius δ ζ Y) (δ*B):=by
  have lg:0≤log (Fintype.card ι):=log_nonneg (by exact_mod_cast Fintype.card_pos (α:=ι))
  apply actual_star_capacity_upper μ β bp dim _ (softStarRadius_contDiff ..) _ (l:=1/2)
    (B:=2+δ^2*log (Fintype.card ι)) (by norm_num) (by positivity) _
    (fun e _=>softStarRadius_gradient dp ζ Y bd e) (fun _ hx=>softStarRadius_covers dp ζ Y hx)
  intro e h
  obtain ⟨low,high⟩:=softStarRadius_limits dp ζ Y bd h
  constructor
  · linarith only [low,shr,off]
  · nlinarith only [high,off,mul_nonneg zn dp.le]

#print axioms actual_finite_obstacle_trial
#print axioms actual_finite_obstacle_capacity_upper
end KiwiLean.S0003
