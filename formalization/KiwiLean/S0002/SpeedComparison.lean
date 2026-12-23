import KiwiLean.S0002.SpeedObservables

/-! Uniform, non-asymptotic comparison between the literal physical length
of every absolutely continuous round-speed loop and its total round length.
The estimate holds for every real ε, regardless of curvature. -/
namespace KiwiLean.S0002.Pullback
noncomputable section
open Real Set Filter Metric MeasureTheory NormedSpace
open scoped Topology ContDiff InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem denominator_bounds (d ε : ℝ) :
    1≤denominator d ε ∧ |ε*d|≤denominator d ε ∧ denominator d ε≤1+|ε*d| := by
  unfold denominator
  exact ⟨le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ε*d)]),
    abs_le_sqrt (by linarith), (sqrt_le_left (by positivity)).2 (by nlinarith [sq_abs (ε*d),abs_nonneg (ε*d)])⟩

omit [FiniteDimensional ℝ E] in
theorem shifted_on_ball (u z : E) (hu : ‖u‖≤1) (hz : ‖z‖≤1) (d ε : ℝ) :
    shiftedDirection u z d ε∈closedBall (0:E) 2 := by
  obtain ⟨d1,db,_⟩ := denominator_bounds d ε
  have pos : 0<denominator d ε := by linarith
  rw [mem_closedBall,dist_zero_right,shiftedDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),
    ←div_eq_inv_mul,(div_le_iff₀ pos)]
  have sum := norm_add_le z ((ε*d)•u)
  rw [norm_smul,Real.norm_eq_abs] at sum
  linarith [mul_le_mul_of_nonneg_left hu (abs_nonneg (ε*d))]

/-- Every ε has the same two-sided comparison across the whole path class.
In particular, near-optimal curves have bounded round speed uniformly. -/
theorem round_length_comparison (F : E→ℝ) (hF : ContDiff ℝ 1 F) :
    ∃C : ℝ,0≤C ∧ ∀ ε : ℝ,∀c : RoundSpeedLoop E,
    Real.exp (-(C*|ε|))*(2*π*c.speed)≤ inducedLength F ε c ∧
    inducedLength F ε c≤Real.exp (C*|ε|)*(2*π*c.speed) := by
  let K := sphere (0:E) 1 ×ˢ sphere (0:E) 1
  have ck : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  obtain ⟨D,sb⟩ := ck.exists_bound_of_continuousOn (observable_continuity F hF 0).1.continuousOn
  obtain ⟨M,fb⟩ := (isCompact_closedBall (0:E) 2).exists_bound_of_continuousOn hF.continuous.continuousOn
  let C := 2*|M|+|D|
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro ε c
  have P : 0≤2*π := by positivity
  let S (t) := speedDensity F ε (unitPair c t)
  have SI : IntervalIntegrable S volume 0 (2*π) := observable_integrable c (observable_continuity F hF ε).2.2.2
  have both : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)),
    Real.exp (-(C*|ε|))≤S t ∧ S t≤Real.exp (C*|ε|) := by
    filter_upwards [unitPair_on c] with t hp
    let u := (unitPair c t).1
    let z := (unitPair c t).2
    let d := slope F (unitPair c t)
    have hu : ‖u‖=1 := by simpa [u,mem_sphere,dist_zero_right] using hp.1
    have hz : ‖z‖=1 := by simpa [z,mem_sphere,dist_zero_right] using hp.2
    have H := fb _ (shifted_on_ball u z hu.le hz.le d ε)
    have U := fb u (by simp [mem_closedBall,dist_zero_right,hu])
    have Z := sb (unitPair c t) hp
    have da : |d|≤|D| := Z.trans (le_abs_self D)
    let w := F u-F (shiftedDirection u z d ε)
    rw [Real.norm_eq_abs] at H U
    have ww : |w|≤2*|M| := (abs_sub _ _).trans (by linarith [le_abs_self M])
    have ee : |ε*w|≤(2*|M|)*|ε| := by rw [abs_mul,mul_comm (2*|M|)];exact mul_le_mul_of_nonneg_left ww (abs_nonneg _)
    obtain ⟨eL,eU⟩ := abs_le.mp ee
    obtain ⟨d1,_,dU⟩ := denominator_bounds d ε
    have cb : (2*|M|)*|ε|≤C*|ε| := by dsimp [C];nlinarith only [mul_nonneg (abs_nonneg D) (abs_nonneg ε)]
    have denU : denominator d ε≤Real.exp (|D| * |ε|) := by
      apply dU.trans
      rw [abs_mul,mul_comm (abs ε)]
      calc 1+|d| * |ε| ≤ 1+|D| * |ε| := add_le_add_left (mul_le_mul_of_nonneg_right da (abs_nonneg ε)) 1
           _ ≤ _ := by linarith only [Real.add_one_le_exp (|D| * |ε|)]
    change Real.exp (-(C*|ε|))≤Real.exp (ε*w)*denominator d ε ∧
      Real.exp (ε*w)*denominator d ε≤Real.exp (C*|ε|)
    constructor
    · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_mul_of_one_le_right (Real.exp_pos _).le d1)
    · apply (mul_le_mul (Real.exp_le_exp.mpr eU) denU (by linarith : 0≤denominator d ε) (Real.exp_pos _).le).trans_eq
      rw [←Real.exp_add];congr 1;dsimp [C];ring
  have L := integral_mono_ae (integrable_const (Real.exp (-(C*|ε|)))) SI.1 (both.mono fun _ h ↦ h.1)
  have U := integral_mono_ae SI.1 (integrable_const (Real.exp (C*|ε|))) (both.mono fun _ h ↦ h.2)
  rw [←intervalIntegral.integral_of_le P,←intervalIntegral.integral_of_le P,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at L U
  rw [inducedLength_eq F (hF.differentiable (by decide))]
  change _≤c.speed*(∫ t in (0:ℝ)..2*π,S t) ∧ c.speed*(∫ t in (0:ℝ)..2*π,S t)≤_
  constructor
  · exact (show _=c.speed*((2*π)*Real.exp (-(C*|ε|))) by ring).trans_le (mul_le_mul_of_nonneg_left L c.pos.le)
  · exact (mul_le_mul_of_nonneg_left U c.pos.le).trans_eq (by ring)
#print axioms round_length_comparison
end
end KiwiLean.S0002.Pullback
