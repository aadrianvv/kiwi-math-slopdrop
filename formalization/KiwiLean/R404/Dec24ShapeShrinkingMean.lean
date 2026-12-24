import KiwiLean.R404.Dec24ShapeUncutPairMean

/-! Any compact-box nonnegative tests bounded by one and shrinking almost
everywhere have a small **uncut** microscopic local expectation on every
sufficiently fine mesh. In particular this applies to diagonal bumps.
No smoothness in the moving test, or rate in mesh convergence, is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ShapeMicroscopic
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology

theorem shrinking_box_mean {m:ℕ} (mp:0<m) (p:ℝ→Set.Icc (0:ℝ) 1) {K A:ℝ} (A0:0≤A)
    (arm:∀ᶠ R:ℝ in atTop,∀L:ℕ,0<L→(L:ℝ)≤euclideanCutoffBoxScale K*R/2→
      (siteLaw (p R)).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤A*(L:ℝ)^(-armExponent))
    (φ:ℕ→(Fin m→ℝ×ℝ)→ᵇℝ) (unit:∀j y,0≤φ j y ∧ φ j y≤1)
    (off:∀ᵐ y : Fin m→ℝ×ℝ ∂volume,Tendsto (fun j=>φ j y) atTop (𝓝 0)) :
    ∀ε>0,∀ᶠ j:ℕ in atTop,∀ᶠ R:ℝ in atTop,
      R^armExponent*(∫ω,boxRead (φ j) R K ω ∂siteLaw (p R))≤ε:=by
  let B:ℕ:=⌈euclideanCutoffBoxScale K+1⌉₊
  let g (y:Fin m→ℝ×ℝ):=continuumNeighborMajorant B (euclideanCutoffMajorantConst A) y
  have gi:Integrable g:=integrable_continuumNeighborMajorant B (euclideanCutoffMajorantConst A)
  have g0 (y:Fin m→ℝ×ℝ):0≤g y:=Set.indicator_nonneg (fun z _=>mul_nonneg
    (pow_nonneg (euclideanCutoffMajorantConst_nonneg A) _) (sum_nonneg (fun _ _=>continuumGraphWeight_nonneg _ z))) y
  have testNorm (j:ℕ) (x y:Fin m→ℝ×ℝ):‖φ j x*g y‖≤g y:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (unit j x).1 (g0 y))]
    exact mul_le_of_le_one_left (g0 y) (unit j x).2
  have outer:Tendsto (fun j=>∫y,φ j y*g y) atTop (𝓝 0):=by
    have H:=tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=atTop) (F:=fun j y=>φ j y*g y) (f:=fun _=>0) g
      (Eventually.of_forall (fun (j:ℕ)=>( (φ j).continuous.measurable.aestronglyMeasurable.mul gi.aestronglyMeasurable)))
      (Eventually.of_forall (fun (j:ℕ)=>ae_of_all _ (fun y=>testNorm j y y))) gi
      (off.mono (fun y hy=>by simpa only [zero_mul] using hy.mul_const (g y)))
    simpa only [integral_zero] using H
  have inner (j:ℕ):Tendsto (fun R:ℝ=>∫y,φ j (fun i=>roundedCoordinates R (y i))*g y) atTop (𝓝 (∫y,φ j y*g y)):=by
    apply tendsto_integral_filter_of_dominated_convergence g
    · exact Eventually.of_forall (fun R=>((φ j).continuous.measurable.comp
        (Measurable.of_eval (fun i=>(measurable_roundedCoordinates R).comp (measurable_pi_apply i)))).aestronglyMeasurable.mul gi.aestronglyMeasurable)
    · exact Eventually.of_forall (fun R=>ae_of_all _ (fun y=>testNorm j (fun i=>roundedCoordinates R (y i)) y))
    · exact gi
    · exact ae_of_all _ (fun y=>((φ j).continuous.continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr (fun i=>tendsto_roundedCoordinates (y i)))).mul_const (g y))
  intro ε ep
  filter_upwards [outer.eventually (Iio_mem_nhds ep)] with j outerSmall
  filter_upwards [(inner j).eventually (Iio_mem_nhds outerSmall),arm,eventually_ge_atTop (1:ℝ)] with R small armR R1
  have rp:0<R:=zero_lt_one.trans_le R1
  rw [boxRead_mean_eq mp _ rp]
  apply le_trans _ small.le
  let f (y:Fin m→ℝ×ℝ):=φ j (fun i=>roundedCoordinates R (y i))
  have fm:Measurable f:=(φ j).continuous.measurable.comp (Measurable.of_eval (fun i=>(measurable_roundedCoordinates R).comp (measurable_pi_apply i)))
  have dom:=ae_anchoredCoordinates_injective m
  have bd:∀ᵐ y : Fin m→ℝ×ℝ ∂volume, boxOriginDensity (p R) R K m y≤g y:=
    dom.mono (fun _ hy=>box_origin_density_le (p R) R1 mp (Nat.le_ceil _) A0 armR hy)
  have non (y:Fin m→ℝ×ℝ):0≤boxOriginDensity (p R) R K m y:=
    latticeTupleStep_nonneg _ _ _ _ (fun _=>mul_nonneg (Real.rpow_nonneg rp.le _) measureReal_nonneg) y
  have lim : Integrable (fun y=>f y*g y):=gi.mono' (fm.aestronglyMeasurable.mul gi.aestronglyMeasurable)
    (ae_of_all _ (fun y=>testNorm j _ y))
  apply integral_mono_ae _ lim (bd.mono fun y hy=>mul_le_mul_of_nonneg_left hy (unit j _).1)
  apply gi.mono' (fm.aestronglyMeasurable.mul (measurable_latticeTupleStep _ _ _ _).aestronglyMeasurable)
  filter_upwards [bd] with y hy
  change ‖f y*boxOriginDensity (p R) R K m y‖≤g y
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (unit j _).1 (non y))]
  exact (mul_le_of_le_one_left (non y) (unit j _).2).trans hy

#print axioms shrinking_box_mean
end KiwiLean.R404.Triangular.ShapeMicroscopic
end
