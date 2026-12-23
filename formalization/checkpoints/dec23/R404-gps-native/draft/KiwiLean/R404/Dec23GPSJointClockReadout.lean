import KiwiLean.R404.Dec23GPSBinnedKernel

/-! Stable signed space-time Cox readout: the initial critical state and its
unmarked pivotal measure are *jointly* carried through the construction.
Every disjoint physical-time bin has its own continuous spatial probe. No
conditional independence of the initial state and its pivot measure is
asserted or needed. No moments, network convergence or end-to-end GPS
theorem are being inserted. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSMarks

def observedSigned (H : Config → ℝ) (S : Finset Site) (f g : Config → Site → Bias → ℝ) :=
  ∫ m, H (twoData m).1 * twoTest S f g (twoData m) ∂clockPairLaw

theorem observed_exact {H : Config→ℝ} (mH : Measurable H) {K : ℝ} (bound : ∀w,‖H w‖≤K)
    (S : Finset Site) {f g : Config→Site→Bias→ℝ} (mf : measurableStimulus f) (mg : measurableStimulus g)
    (nf : ∀w i,i∈S→∀u,0≤f w i u) (ng : ∀w i,i∈S→∀u,0≤g w i u) :
    observedSigned H S f g = ∫ w, H w*(spaceTimeLaplace S (f w)*spaceTimeLaplace S (g w)) ∂siteLaw half := by
  let F (p : Config × ClockPair) := H p.1 * twoTest S f g p
  have B : Measurable F := (mH.comp measurable_fst).mul (((measurable_testField S mf).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    ((measurable_testField S mg).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have I : Integrable F ((siteLaw half).prod clockPairLaw) := by
    refine (integrable_const K).mono' B.aestronglyMeasurable (Eventually.of_forall (fun p => ?_))
    have L := testField_mem S nf (p.1,p.2.1)
    have R := testField_mem S ng (p.1,p.2.2)
    change ‖H p.1 * (testField _ _ _ * testField _ _ _)‖ ≤ _
    rw [norm_mul,show ‖testField S f (p.1,p.2.1)*testField S g (p.1,p.2.2)‖ = _ from abs_of_nonneg (mul_nonneg L.1 R.1)]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right L.1 R.2).trans L.2)).trans (bound _)
  unfold observedSigned
  change (∫m, F (twoData m) ∂clockPairLaw)=_
  rw [← integral_map physical_two_clocks.measurable.aemeasurable B.aestronglyMeasurable,
    physical_two_clocks.map_eq,integral_prod _ I]
  apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
  change (∫u,H w*(testField S f (w,u.1)*testField S g (w,u.2)) ∂clockPairLaw)=_
  rw [integral_const_mul,clockPairLaw,integral_prod_mul (μ:=markLaw) (ν:=markLaw) (fun u => testField S f (w,u)) (fun v => testField S g (w,v)),
    integral_testField S mf w,integral_testField S mg w]

private theorem pair_error {a b c d u : ℝ} (b0 : 0≤b) (b1 : b≤1) (c0 : 0≤c) (c1 : c≤1)
    (first : |a-c|≤u) (second : |b-d|≤u) : |a*b-c*d|≤u+u := by
  rw [show a*b-c*d=(a-c)*b+c*(b-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg b0,abs_of_nonneg c0]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) b1).trans first)
    ((mul_le_of_le_one_left (abs_nonneg _) c1).trans second)

variable {J Z X : Type*} [Fintype J] [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
variable [MeasurableSpace (FiniteMeasure Z)]
variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable [OpensMeasurableSpace (X × FiniteMeasure Z)]

theorem joint_clock_readout (S : ℕ→Finset Site) (r : ℕ→ℝ≥0)
    (r0 : Tendsto (fun n => (r n).val) atTop (𝓝 0)) {T : ℝ} (hT : 0≤T) (B : ClockBins J T)
    (z : ℕ→Site→Z) (A : ℕ→Site→Set Config) (mA : ∀n i,MeasurableSet (A n i))
    (state : ℕ→Config→X) (ms : ∀n,Measurable (state n))
    (ν : ProbabilityMeasure (X × FiniteMeasure Z)) (weak : Tendsto (fun n =>
      criticalFieldLaw.map (fun w => (state n w,GPSBump.pivots (S n) (r n) (z n) (A n) w))) atTop (𝓝 ν))
    (H : X →ᵇ ℝ) (φ ψ : J→ Z →ᵇ ℝ) (nn : ∀j y,0≤φ j y) (mm : ∀j y,0≤ψ j y) :
    Tendsto (fun n => observedSigned (fun w => H (state n w)) (S n)
      (B.stim (r n).property (A n) (z n) φ) (B.stim (r n).property (A n) (z n) ψ)) atTop
      (𝓝 (∫p,H p.1*Real.exp (-(GPSBump.evaluate (B.bill φ nn+B.bill ψ mm) p.2)) ∂(ν:Measure (X × FiniteMeasure Z)))) := by
  let M n := GPSBump.pivots (S n) (r n) (z n) (A n)
  let U n (w : Config) := (state n w,M n w)
  let bill := B.bill φ nn+B.bill ψ mm
  let L n := fun w => H (state n w)
  let f n := B.stim (r n).property (A n) (z n) φ
  let g n := B.stim (r n).property (A n) (z n) ψ
  let Jn n := ∫w,L n w*Real.exp (-GPSBump.evaluate bill (M n w)) ∂siteLaw half
  have me (n) : Measurable (U n) := (ms n).prodMk (GPSBump.measurable_pivots _ _ _ _ (fun i _ => mA n i))
  have C : Continuous (fun p : X × FiniteMeasure Z => GPSBump.evaluate bill p.2) :=
    (FiniteMeasure.continuous_integral_boundedContinuousFunction bill).comp continuous_snd
  let F : (X × FiniteMeasure Z) →ᵇ ℝ :=
    H.compContinuous ⟨Prod.fst,continuous_fst⟩ * GPSPoisson.poissonTest.compContinuous ⟨_,C⟩
  have bil (y : Z) : 0≤bill y := add_nonneg (B.bill_nn φ nn y) (B.bill_nn ψ mm y)
  have evpos (m : FiniteMeasure Z) : 0≤GPSBump.evaluate bill m := integral_nonneg bil
  have onepos (m : FiniteMeasure Z) : 0≤GPSBump.evaluate (B.bill φ nn) m := integral_nonneg (B.bill_nn φ nn)
  have Fval (p : X × FiniteMeasure Z) : F p = H p.1*Real.exp (-(GPSBump.evaluate bill p.2)) := by
    change H p.1*Real.exp (-max 0 (GPSBump.evaluate bill p.2))=_
    rw [max_eq_right (evpos p.2)]
  have l := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak F
  have cv : Tendsto Jn atTop (𝓝 (∫p,H p.1*Real.exp (-(GPSBump.evaluate bill p.2)) ∂(ν:Measure (X × FiniteMeasure Z)))) := by
    simp_rw [← Fval]
    refine l.congr fun n => ?_
    change (∫p,F p ∂((siteLaw half).map (U n)))=_
    rw [integral_map (me n).aemeasurable F.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall (fun w => Fval (U n w)))
  let q n := activatedBias (r n) T (r n).property hT
  let e n := 2*(q n).val+(Real.exp ((r n).val*T)-1)
  have q0 : Tendsto (fun n => (q n).val) atTop (𝓝 0) := by
    simpa [q,activatedBias] using (tendsto_const_nhds (x:=(1:ℝ))).sub ((Real.continuous_exp.tendsto _).comp (r0.mul_const T).neg)
  have ez : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (q0.const_mul 2).add (((Real.continuous_exp.tendsto _).comp (r0.mul_const T)).sub_const 1)
  have mf (n) := B.stim_meas (r n).property (A n) (mA n) (z n) φ
  have mg (n) := B.stim_meas (r n).property (A n) (mA n) (z n) ψ
  have nf (n w i u) := B.stim_nn (r n).property (A n) (z n) φ nn w i u
  have ng (n w i u) := B.stim_nn (r n).property (A n) (z n) ψ mm w i u
  have hL (n) : Measurable (L n) := H.continuous.measurable.comp (ms n)
  have bound (n w) : ‖L n w‖≤‖H‖ := H.norm_coe_le_norm _
  let Y n := observedSigned (L n) (S n) (f n) (g n)
  have vanish : Tendsto (fun n => Y n-Jn n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (show Tendsto (fun n => ‖H‖*(e n+e n)) atTop (𝓝 0) by simpa using (ez.add ez).const_mul ‖H‖)
    filter_upwards [q0.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))] with n small
    rw [show Y n = ∫ w, L n w*(spaceTimeLaplace (S n) (f n w)*spaceTimeLaplace (S n) (g n w)) ∂siteLaw half from
      observed_exact (hL n) (bound n) _ (mf n) (mg n) (fun w i _ u => nf n w i u) (fun w i _ u => ng n w i u)]
    let P w := spaceTimeLaplace (S n) (f n w)*spaceTimeLaplace (S n) (g n w)
    have p1 (w) := spaceTimeLaplace_mem (S n) (mf n) (fun v i _ u => nf n v i u) w
    have p2 (w) := spaceTimeLaplace_mem (S n) (mg n) (fun v i _ u => ng n v i u) w
    have iP : Integrable (fun w => L n w*P w) (siteLaw half) := by
      refine (integrable_const ‖H‖).mono' ((hL n).mul ((conditional_laplace_meas (S n) (mf n)).mul (conditional_laplace_meas (S n) (mg n)))).aestronglyMeasurable
        (Eventually.of_forall (fun w => ?_))
      change ‖L n w * P w‖ ≤ _
      rw [norm_mul,show ‖P w‖=P w from abs_of_nonneg (mul_nonneg (p1 w).1 (p2 w).1)]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((mul_le_of_le_one_right (p1 w).1 (p2 w).2).trans (p1 w).2)).trans (bound n w)
    have iJ : Integrable (fun w => L n w*Real.exp (-GPSBump.evaluate bill (M n w))) (siteLaw half) := by
      refine (integrable_const ‖H‖).mono' ((F.continuous.measurable.comp (me n)).aestronglyMeasurable.congr
        (Eventually.of_forall (fun w => Fval (U n w)))) (Eventually.of_forall (fun w => ?_))
      change ‖L n w * Real.exp (-GPSBump.evaluate bill (M n w))‖ ≤ _
      rw [norm_mul,show ‖Real.exp (-GPSBump.evaluate bill (M n w))‖=_ from abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (evpos (M n w))))).trans (bound n w)
    change ‖(∫w,L n w*P w ∂siteLaw half)-∫w,L n w*Real.exp (-GPSBump.evaluate bill (M n w)) ∂siteLaw half‖≤_
    rw [← integral_sub iP iJ]
    have cost (w) : ‖L n w*P w-L n w*Real.exp (-GPSBump.evaluate bill (M n w))‖ ≤ ‖H‖*(e n+e n) := by
      rw [← mul_sub,norm_mul]
      apply mul_le_mul (bound n w) _ (norm_nonneg _) (norm_nonneg H)
      have I (m : FiniteMeasure Z) : GPSBump.evaluate bill m =
          GPSBump.evaluate (B.bill φ nn) m+GPSBump.evaluate (B.bill ψ mm) m :=
        integral_add ((B.bill φ nn).integrable (μ:=(m:Measure Z))) ((B.bill ψ mm).integrable (μ:=(m:Measure Z)))
      rw [Real.norm_eq_abs,I,neg_add,Real.exp_add]
      exact pair_error (p2 w).1 (p2 w).2 (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (onepos (M n w))))
        (B.kernel_error (r:=r n) hT (S n) (A n) (mA n) (z n) φ nn w small.le) (B.kernel_error (r:=r n) hT (S n) (A n) (mA n) (z n) ψ mm w small.le)
    simpa only [measureReal_univ_eq_one,mul_one] using norm_integral_le_of_norm_le_const (μ:=siteLaw half) (Eventually.of_forall cost)
  simpa only [sub_add_cancel,zero_add] using vanish.add cv

#print axioms joint_clock_readout
end KiwiLean.R404.Triangular.GPSMarks
