import KiwiLean.R033.ObservedFourSplit
import KiwiLean.R033.RadialShave

/-! Recover the two-sign probability on a single end by taking the
nonnegative square root of the four-observation identity. The same
radial tightening is imposed on both signs before conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal

theorem signed_common_wall_law (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h : ℕ) :
    ∃ Q : PathLaw (windowKernel 2 ((h:ℝ)+2)), ∀ S : Set ℝ, S.Nonempty →
    ∀ k : ℝ → ℝ, Continuous k →
      W.real (physicalSignedEvent F h S k k) = (Q.μ.real (below Q.X S k))^2 := by
  obtain ⟨Q,law⟩ := physical_common_wall_law F W ind noise h
  refine ⟨Q,fun S ne k ck => ?_⟩
  let A := physicalSignedEvent F h S k k
  have ma := physical_signed_meas F h S ne ck ck
  have sq := (law S ne k ck).2
  rw [physical_wall_ends] at sq
  have E : (Measure.pi fun _ : Fin 3 => W).real (endsEvent A A) = (W.real A)^2 := by
    have e := (first_two_of_three W).measure_preimage (ma.prod ma).nullMeasurableSet
    rw [Measure.prod_prod] at e
    rw [pow_two,measureReal_def,measureReal_def,← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal e
  rw [E,show 4 = 2*2 by rfl,pow_mul] at sq
  exact (sq_eq_sq₀ measureReal_nonneg (sq_nonneg _)).mp sq

theorem signed_radial_price :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W], iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W →
    (∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ)) →
    ∀ {h : ℕ}, 2 ≤ h → ∀ S : Set ℝ, S.Nonempty →
    (∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2) →
    ∀ f : ℝ → ℝ, Continuous f → (∀ t ∈ S, 0 ≤ f t) →
    ∀ s δ : ℝ, δ ∈ Icc 0 1 →
    let g := radialShave s (1/4) δ f
    (1-C*δ)*W.real (physicalSignedEvent F h S f f) ≤ W.real (physicalSignedEvent F h S g g) := by
  obtain ⟨L,lp,price⟩ := finite_window_radial_shave (by norm_num : (0:ℝ)<1/4)
  refine ⟨2*L,by positivity,?_⟩
  intro F W _ ind noise h h2 S ne band f cf fp s δ d
  obtain ⟨Q,law⟩ := signed_common_wall_law F W ind noise h
  have P := price (by norm_num : (0:ℝ)<2) (by exact_mod_cast (show 2*2 ≤ h+2 by omega))
    Q S ne band f cf fp s δ d
  dsimp only
  rw [law S ne _ cf,law S ne _ (radialShave_cont s (1/4) δ cf)]
  have B := pow_le_pow_left₀ (mul_nonneg (exp_pos _).le measureReal_nonneg) P 2
  rw [mul_pow,← exp_nat_mul] at B
  apply le_trans _ B
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  push_cast
  exact le_trans (by linarith : 1-2*L*δ ≤ 2*(-L*δ)+1) (add_one_le_exp _)

#print axioms signed_common_wall_law
#print axioms signed_radial_price
end KiwiLean.R033
