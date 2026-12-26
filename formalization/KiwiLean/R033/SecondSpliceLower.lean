import KiwiLean.R033.SecondSpliceMass
import KiwiLean.R033.SecondSpliceAnnulus
import KiwiLean.R033.SecondTerminalFloor

/-! The two-sign reference lower bound for iid polynomials of negative
mean, with both ends replaced by independent prefixes of fixed length. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem second_splice_lower (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n))
    (d4 : ∀ n, 4 ≤ d n) {μ η : ℝ} (mp : 0 < μ) (hp : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
      let V := Measure.pi (fun _ : Fin 3 => W)
      b * V.real (symmetricSecondEvent F (terminalCut (d n)) 0 η) ≤
        V.real (physicalDriftWord F (d n) μ ⁻¹' negativeDegree (d n)) := by
  obtain ⟨c,cp,terminal⟩ := second_terminal_floor F ν H W raw ind noise good
    (by linarith : 0 < γ) bp I big even d4 η
  obtain ⟨δ,κ,dp,kp,words⟩ := centered_splice_word ν H m0 m2
  obtain ⟨N,words⟩ := eventually_atTop.1 words
  let a := min (κ/2/4) μ / 2
  have ap : 0 < a := by unfold a; positivity
  have ab : 2*a ≤ min (κ/2/4) μ := by unfold a; linarith
  have cheap := second_splice_exception F ν H m0 m2 W raw ind noise
    (secondSpliceTolerance_pos (half_pos kp) ap) (half_pos (half_pos cp))
  have floor := second_splice_annulus_lower F ν H m0 m2 W raw ind noise good hg bp I
    big even ap hp cp (by simpa only [secondRight_zero] using terminal)
  have grow : Tendsto firstDyadSite atTop atTop := firstDyad_strict.tendsto_atTop
  have collar : ∀ᶠ J : ℕ in atTop, exp (1/(firstDyadSite J:ℝ)) ≤ 1+min δ (κ/2/μ) := by
    have e : Tendsto (fun J => 1/(firstDyadSite J:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grow)
    exact (Real.continuous_exp.continuousAt.tendsto.comp e).eventually_le_const
      (by rw [exp_zero]; exact lt_add_of_pos_right _ (by positivity))
  have room : ∀ᶠ L : ℕ in atTop, μ*exp 1 ≤ κ/2/2*((L:ℝ)*exp (-1)) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (μ*exp 1/(κ/2/2*exp (-1)))]
      with L h
    linarith only [(div_le_iff₀ (by positivity : 0 < κ/2/2*exp (-1))).mp h]
  obtain ⟨M,room⟩ := eventually_atTop.1 room
  obtain ⟨J,⟨⟨cheap,close⟩,high⟩,large⟩ := (((cheap.and collar).and
    (grow.eventually floor)).and (grow.eventually_ge_atTop (2*N+2*M+2))).exists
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
  have tail : Tendsto (fun n => ((2*L:ℕ):ℝ)*(D+μ)*e^(d n-2*L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one ep.le small).comp
      lag).const_mul (((2*L:ℕ):ℝ)*(D+μ))
  refine ⟨(Measure.infinitePi (fun _ : ℕ => ν)).real (spliceWord L κ δ D)^2 * (c/2/2),
    mul_pos (pow_pos wp 2) (half_pos (half_pos cp)),?_⟩
  filter_upwards [high,big.eventually cheap,tail.eventually_le_const (half_pos (half_pos kp)),
    (evenQuarter_tendsto.comp big).eventually_ge_atTop (firstDyadSite J)]
    with n low price tailn fit
  exact second_splice_mass F ν W raw (even n) lp size fit kp dn mp ap ab close (room L (by omega))
    tailn low (price (even n) η)

#print axioms second_splice_lower
end KiwiLean.R033
