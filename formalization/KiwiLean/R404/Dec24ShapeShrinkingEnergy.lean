import KiwiLean.R404.Dec24ShapeShrinkingMean

/-! Shrinking pair (or m-point) reads have vanishing unconditioned
terminal L² energy, uniformly in the chosen radius. The elementary
truncation x² ≤ N x+x³/N and the true 3m-th local volume moment remove
the need for any four-mark convergence or marked conditional prior. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ShapeMicroscopic
open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal NNReal Classical Real BoundedContinuousFunction BigOperators Topology

theorem sq_le_first_third {x t:ℝ} (xp:0≤x) (tp:0<t):x^2≤t*x+x^3/t:=by
  rcases le_total x t with h|h
  · have H:=mul_le_mul_of_nonneg_right h xp
    nlinarith only [H,div_nonneg (pow_nonneg xp 3) tp.le]
  · have H:=mul_le_mul_of_nonneg_left h (sq_nonneg x)
    have hh:x^2≤x^3/t:=(le_div_iff₀ tp).mpr (by nlinarith only [H])
    linarith only [hh,mul_nonneg tp.le xp]

theorem boxRead_eq_markedPos {m:ℕ}(h:(Fin m→ℝ×ℝ)→ᵇℝ) (nn:∀x,0≤h x) {R:ℝ} (rp:0<R) (K:ℝ):
    markedPos (shapeTupleBox m R (euclideanCutoffBoxScale K)) (fun x=>(boxWeight h R x:ℂ))=boxRead h R K:=by
  unfold markedPos boxRead
  congr 1
  funext x
  rw [Complex.norm_real,Real.norm_eq_abs,boxWeight,abs_of_nonneg (mul_nonneg (pow_nonneg (Real.rpow_nonneg rp.le _) _) (nn _))]

theorem shrinking_box_energy {m:ℕ} (mp:0<m) (p:ℝ→Set.Icc (0:ℝ) 1) {K A:ℝ} (A0:0≤A)
    (arm:∀ᶠ R:ℝ in atTop,∀L:ℕ,0<L→(L:ℝ)≤euclideanCutoffBoxScale K*R/2→
      (siteLaw (p R)).real {ω|(L:ℝ≥0∞)≤clusterRadius ω}≤A*(L:ℝ)^(-armExponent))
    (φ:ℕ→(Fin m→ℝ×ℝ)→ᵇℝ) (unit:∀j y,0≤φ j y ∧ φ j y≤1)
    (off:∀ᵐ y : Fin m→ℝ×ℝ ∂volume,Tendsto (fun j=>φ j y) atTop (𝓝 0)) :
    ∀ε>0,∀ᶠ j:ℕ in atTop,∀ᶠ R:ℝ in atTop,∀r:ℝ,
      R^armExponent*(markedEnergy (p R) r (shapeTupleBox m R (euclideanCutoffBoxScale K))
        (fun x=>(boxWeight (φ j) R x:ℂ)))^2 ≤ ε := by
  let T:=euclideanCutoffBoxScale K
  let C:=(latticeVolumeMomentConstant A*T^volumeExponent)^(m*3)*((m*3).factorial:ℝ)
  have T1:1≤T:=le_max_left _ _
  have tp:0<T:=zero_lt_one.trans_le T1
  have C0:0≤C:=by dsimp only [C];positivity [latticeVolumeMomentConstant_pos A]
  intro ε ep
  let N:=max 1 (2*C/ε)
  have Np:0<N:=zero_lt_one.trans_le (le_max_left _ _)
  have NC:C/N≤ε/2:=by
    have H:2*C≤N*ε:=(div_le_iff₀ ep).mp (le_max_right 1 _)
    apply (div_le_iff₀ Np).mpr
    nlinarith only [H]
  have enn:0<ε/(2*N):=div_pos ep (mul_pos (by norm_num) Np)
  filter_upwards [shrinking_box_mean mp p A0 arm φ unit off (ε/(2*N)) enn] with j first
  filter_upwards [first,arm,eventually_ge_atTop (1:ℝ)] with R small armR R1
  intro r
  let L:=shapeTupleBox m R T
  let w (x:Fin m→Site):ℂ:=boxWeight (φ j) R x
  let X:=boxRead (φ j) R K
  let V (ω:Config):=truncatedVolume (T*R) ω/R^volumeExponent
  let μ:=siteLaw (p R)
  have rp:=zero_lt_one.trans_le R1
  have Apos:=Real.rpow_nonneg rp.le armExponent
  have ve (ω:Config):0≤V ω:=div_nonneg (truncatedVolume_nonneg ..) (Real.rpow_nonneg rp.le _)
  have conv:markedPos L w=X:=boxRead_eq_markedPos (φ j) (fun x=>(unit j x).1) rp K
  have xp (ω:Config):0≤X ω:=conv ▸ shapePoly_pos L w ω
  have wi (x:Fin m→Site):‖w x‖≤1/(R^volumeExponent)^m:=by
    change ‖((boxWeight (φ j) R x:ℝ):ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs,boxWeight,abs_of_nonneg (mul_nonneg (pow_nonneg (Real.rpow_nonneg rp.le _) _) (unit j _).1)]
    rw [Real.rpow_neg rp.le,inv_pow,one_div]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (pow_nonneg (Real.rpow_nonneg rp.le _) _)) (unit j _).2
  have q (ω:Config):X ω≤(V ω)^m:=by
    rw [←conv]
    simpa only [one_mul,V] using markedPos_spatial_le (R:=R) (K:=T) (R^volumeExponent) w (fun x _=>wi x) ω
  have VI:Integrable (fun ω=>(V ω)^(m*3)) μ:=by
    simp only [V,div_pow];exact (integrable_truncatedVolume_pow (T*R) (m*3) μ).div_const _
  have XI:Integrable X μ:=integrable_shapePoly _ _ _
  have sqI:Integrable (fun ω=>(X ω)^2) μ:=by
    rw [←conv]
    exact (memLp_two_iff_integrable_sq (markedPos_memLp (p R) L w).aestronglyMeasurable).mp (by simpa using markedPos_memLp (p R) L w)
  have e:0≤∫ω in markedTerminal r, (X ω)^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have bound := (setIntegral_le_integral sqI (ae_of_all _ (fun ω=>sq_nonneg (X ω))) (s:=markedTerminal r)).trans
    (integral_mono sqI ((XI.const_mul N).add (VI.div_const N)) (fun ω=> (sq_le_first_third (xp ω) Np).trans
      (add_le_add_right (div_le_div_of_nonneg_right ((pow_le_pow_left₀ (xp ω) (q ω) 3).trans_eq (pow_mul _ _ _).symm) Np.le) _)))
  change (∫x in markedTerminal r,X x^2 ∂μ)≤∫x,N*X x+(V x)^(m*3)/N ∂μ at bound
  rw [integral_add (XI.const_mul N) (VI.div_const N),integral_const_mul,integral_div] at bound
  have vol:=normalized_truncatedVolume_pow_le_Volume2 R1 T1 (show 0<m*3 by omega) (p R) A0 armR
  change R^armExponent*(∫ω,(V ω)^(m*3) ∂μ)≤C at vol
  change R^armExponent*(Real.sqrt (∫ω in markedTerminal r,(markedPos L w ω)^2 ∂μ))^2≤ε
  rw [conv,Real.sq_sqrt e]
  apply (mul_le_mul_of_nonneg_left bound Apos).trans
  change R^armExponent*(N*(∫ω,X ω ∂μ)+(∫ω,(V ω)^(m*3) ∂μ)/N)≤ε
  have a:=mul_le_mul_of_nonneg_left small Np.le
  have b:=div_le_div_of_nonneg_right vol Np.le
  have al:N*(ε/(2*N))=ε/2:=by field_simp [Np.ne']
  rw [al] at a
  change N*(R^armExponent*(∫ω,X ω ∂μ))≤ε/2 at a
  linarith only [show R^armExponent*(N*(∫ω,X ω ∂μ)+(∫ω,(V ω)^(m*3) ∂μ)/N)=
    N*(R^armExponent*(∫ω,X ω ∂μ))+R^armExponent*(∫ω,(V ω)^(m*3) ∂μ)/N by ring,a,b,NC]

#print axioms shrinking_box_energy
end KiwiLean.R404.Triangular.ShapeMicroscopic
end
