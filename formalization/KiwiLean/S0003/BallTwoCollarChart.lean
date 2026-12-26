import KiwiLean.S0003.BallTwoCollarRead
import KiwiLean.S0003.BallChartPhysical
/-! Pairwise target collar: overlapping outer balls are charged only twice
within the component. This is the scale separation needed for a logarithmic
inter-component distance, not just for polynomially separated charts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

omit [Nontrivial H] in
theorem twoChart_read_subadd (μ:Measure H) [μ.IsAddHaarMeasure] (g:H→ℝ) (gc:Continuous g) (non:∀x,0≤g x)
    (a b:H) (h:ℝ):
    (∫x in twoChart a b h,g x ∂μ) ≤
       (∫x in closedBall a h,g x ∂μ)+(∫x in closedBall b h,g x ∂μ) :=by
  let A:=closedBall a h
  let B:=closedBall b h
  have cmp:IsCompact (A ∪ B):=(isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  have cut:=setIntegral_sdiff (μ:=μ) (f:=g) (show MeasurableSet B from measurableSet_closedBall)
    (gc.continuousOn.integrableOn_compact cmp) (show B⊆A∪B from subset_union_right)
  have sub:(A∪B)\B⊆A:=by
    intro x hx
    exact hx.1.resolve_right hx.2
  have le: (∫x in (A∪B)\B,g x ∂μ) ≤ ∫x in A,g x ∂μ :=
    setIntegral_mono_set (gc.continuousOn.integrableOn_compact (isCompact_closedBall a h))
      (Filter.Eventually.of_forall non) (Filter.Eventually.of_forall sub)
  change (∫x in A∪B,g x ∂μ) ≤ (∫x in A,g x ∂μ)+(∫x in B,g x ∂μ)
  linarith only [cut,le]

theorem actual_nested_chart_mass (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) (a b:H) {h L:ℝ} (h0:0≤h) (hl:h≤L) (lp:0<L):
    (∫x in twoChart a b h,(F x)^2 ∂μ) ≤
      (4*h^2/(β:ℝ))*(∫x in twoChart a b (2*L),‖D x‖^2 ∂μ) +
      (4*h^(β+2)/L^(β+2))*(∫x in twoChart a b (2*L),(F x)^2 ∂μ) :=by
  let c:=2*h^2/(β:ℝ)
  let d:=2*h^(β+2)/L^(β+2)
  let F2:=fun x:H=>(F x)^2
  let D2:=fun x:H=>‖D x‖^2
  let U:=twoChart a b (2*L)
  have fc:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have c0:0≤c:=by dsimp only [c];positivity
  have d0:0≤d:=by dsimp only [d];positivity
  have one (x:H) (sub:closedBall x (2*L)⊆U):
      (∫y in closedBall x h,F2 y ∂μ) ≤ c*(∫y in U,D2 y ∂μ)+d*(∫y in U,F2 y ∂μ) :=by
    have raw:=actual_nested_ball_mass μ β bp dim F D hd dc x h0 hl lp
    exact raw.trans (add_le_add (mul_le_mul_of_nonneg_left (chart_read_mono μ D2 (dc.norm.pow _) (fun _=>sq_nonneg _) sub) c0)
      (mul_le_mul_of_nonneg_left (chart_read_mono μ F2 (fc.pow _) (fun _=>sq_nonneg _) sub) d0))
  have g:=(twoChart_read_subadd μ F2 (fc.pow _) (fun _=>sq_nonneg _) a b h).trans
    (add_le_add (one a subset_union_left) (one b subset_union_right))
  exact g.trans_eq (by dsimp only [c,d,U,F2,D2];ring)

#print axioms actual_nested_chart_mass
end KiwiLean.S0003
