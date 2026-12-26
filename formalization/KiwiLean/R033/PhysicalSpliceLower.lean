import KiwiLean.R033.PhysicalSpliceMass

/-! Any uniform positive conditional price for the outer annulus,
however small, gives a positive lower bound for the iid actual-degree
event relative to the four zero reference walls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem physical_splice_lower (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (H0 : (∫ x, x ∂ν) = 0) (H2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n))
    {η c : ℝ} (cp : 0 < c)
    (good : ∀ᶠ h : ℕ in atTop, ∀ᶠ n in atTop, c ≤ (terminalConditional F W 0 η (d n)).real
      (physicalTerminalWord F (d n) ⁻¹' spliceAnnulus (d n) h)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      b * (Measure.pi (fun _ : Fin 3 => W)).real (symmetricFourEvent F (terminalCut (d n)) 0 η)
        ≤ (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree (d n)) := by
  obtain ⟨δ,κ,dp,kp,words⟩ := centered_splice_word ν H H0 H2
  obtain ⟨N,words⟩ := eventually_atTop.1 words
  have cheap := physical_splice_exception F ν H H0 H2 W raw ind noise
    (spliceTolerance_pos kp) (half_pos cp)
  have grow : Tendsto firstDyadSite atTop atTop := firstDyad_strict.tendsto_atTop
  have collar : ∀ᶠ J : ℕ in atTop, exp (1/(firstDyadSite J:ℝ)) ≤ 1+δ := by
    have e : Tendsto (fun J => 1/(firstDyadSite J:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grow)
    exact (Real.continuous_exp.continuousAt.tendsto.comp e).eventually_le_const (by rw [exp_zero]; linarith)
  obtain ⟨J,⟨⟨cheap,close⟩,high⟩,large⟩ := (((cheap.and collar).and
    (grow.eventually good)).and (grow.eventually_ge_atTop (2*N+2))).exists
  obtain ⟨L,hL⟩ := first_dyad_even J
  have lp : 0 < L := by omega
  have size : firstDyadSite J = 2*L := by omega
  obtain ⟨D,dn,wp⟩ := words L (by omega)
  rw [size] at close high
  let e := exp (-1/((2*L:ℕ):ℝ))
  have ep : 0 < e := exp_pos _
  have small : e < 1 := exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have lag : Tendsto (fun n => d n - 2*L) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [big.eventually_ge_atTop (k + 2*L)] with n h using by omega
  have tail : Tendsto (fun n => ((2*L:ℕ):ℝ)*D*e^(d n-2*L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one ep.le small).comp
      lag).const_mul (((2*L:ℕ):ℝ)*D)
  refine ⟨(Measure.infinitePi (fun _ : ℕ => ν)).real (spliceWord L κ δ D)^2 * (c/2),
    mul_pos (pow_pos wp 2) (half_pos cp),?_⟩
  filter_upwards [high,big.eventually cheap,tail.eventually_le_const (half_pos kp),
    (evenQuarter_tendsto.comp big).eventually_ge_atTop (firstDyadSite J)]
    with n low price tailn fit
  exact physical_splice_mass F ν W raw (even n) lp size fit kp dn close tailn low
    (price (even n) η)

#print axioms physical_splice_lower
end KiwiLean.R033
