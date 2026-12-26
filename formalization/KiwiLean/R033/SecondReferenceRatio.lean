import KiwiLean.R033.SecondNegativeLimit
import KiwiLean.R033.SecondSpliceLower
import KiwiLean.R033.SecondEscapeBound

/-! The positive relative prefactor for strict negativity with a negative coefficient mean. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

variable {F : FBM.{0} (1/2)}

theorem second_zero_subset (F : FBM.{0} (1/2)) (h : ℕ) {L : ℝ} (lp : 0 ≤ L) (η : ℝ) :
    symmetricSecondEvent F h 0 η ⊆ symmetricSecondEvent F h L η := by
  have sub : secondPhysicalEvent F h 0 η ⊆ secondPhysicalEvent F h L η := by
    intro z hz t ht
    apply (hz t ht).trans
    unfold forwardBarrier
    exact mul_le_mul_of_nonneg_right lp (exp_pos _).le
  exact fun _ hz => ⟨sub hz.1,sub hz.2⟩

theorem second_drift_mass (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (μ : ℝ) (n : ℕ) :
    (Measure.pi (fun _ : Fin 3 => W)).real (physicalDriftWord F n μ ⁻¹' negativeDegree n) =
      (Measure.infinitePi (fun _ : ℕ => ν)).real ((fun w i => w i - μ) ⁻¹' negativeDegree n) := by
  let A := (fun w : Fin (n+1) → ℝ => fun i => w i - μ) ⁻¹' finiteNegativeDegree n
  have ma : MeasurableSet A :=
    (Measurable.of_eval fun i => (measurable_pi_apply i).sub measurable_const)
      (finiteNegativeDegree_meas n)
  have e : seqPrefix (n+1) ⁻¹' finiteNegativeDegree n = negativeDegree n :=
    Set.ext (finiteNegativeDegree_iff n)
  rw [←e]
  exact congrArg ENNReal.toReal (((physical_terminal_word_law F ν W raw n).measure_preimage
    ma.nullMeasurableSet).trans ((seqPrefix_iid ν (n+1)).measure_preimage ma.nullMeasurableSet).symm)

theorem second_reference_ratio (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {d : ℕ → ℕ} (big : Tendsto d atTop atTop) (even : ∀ n, Even (d n)) (d4 : ∀ n, 4 ≤ d n)
    {μ η : ℝ} (mp : 0 < μ) (hp : 0 < η) :
    let V := Measure.pi fun _ : Fin 3 => W
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n =>
      (Measure.infinitePi (fun _ : ℕ => ν)).real ((fun w i => w i - μ) ⁻¹' negativeDegree (d n)) /
      V.real (symmetricSecondEvent F (terminalCut (d n)) 0 η)) atTop (𝓝 c) := by
  intro V
  let h := terminalCut ∘ d
  let p n := (Measure.infinitePi (fun _ : ℕ => ν)).real ((fun w i => w i - μ) ⁻¹' negativeDegree (d n)) /
    V.real (symmetricSecondEvent F (h n) 0 η)
  have grow : Tendsto h atTop atTop := evenQuarter_tendsto.comp big
  have conv : ∃ c : ℝ, Tendsto p atTop (𝓝 c) := by
    apply limit_by_outer_bounds
    intro ε ep
    obtain ⟨L,escape,lp⟩ := ((second_escape_bound F ν H m2 W raw ind noise good hg bp I mp.le hp ep).and
      (eventually_ge_atTop 0)).exists
    obtain ⟨u,_,ratio⟩ := second_wall_ratio_limit F W ind noise big d4 lp hp
    obtain ⟨b,lim⟩ := second_negative_limit F ν H m0 m2 W raw ind noise good hg bp I
      big even d4 mp lp hp
    refine ⟨_,_,(ratio.mul lim).add_const ε,?_⟩
    filter_upwards [big.eventually escape,grow.eventually_ge_atTop 2] with n cost wh
    unfold p
    rw [←second_drift_mass F ν W raw μ]
    exact centered_ratio_edges V (symmetricSecond_meas ..)
      (symmetricSecond_zero_pos F W ind noise wh η) (second_zero_subset F (h n) lp η) (cost (even n))
  obtain ⟨c,lim⟩ := conv
  obtain ⟨b,bp,low⟩ := second_splice_lower F ν H m0 m2 W raw ind noise good hg bp I
    big even d4 mp hp
  refine ⟨c,bp.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_),lim⟩
  filter_upwards [low,grow.eventually_ge_atTop 2] with n hn wh
  unfold p
  rw [←second_drift_mass F ν W raw μ]
  exact (le_div_iff₀ (symmetricSecond_zero_pos F W ind noise wh η)).mpr hn

#print axioms second_reference_ratio
end KiwiLean.R033
