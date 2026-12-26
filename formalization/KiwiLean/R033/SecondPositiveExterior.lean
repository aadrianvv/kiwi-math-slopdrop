import KiwiLean.R033.SecondInteriorTest
import KiwiLean.R033.PhysicalDriftFullSignedNegative
import KiwiLean.R033.PhysicalShiftedSpliceZones
import KiwiLean.R033.RightBudgetClock

/-! The auxiliary drift can be arbitrarily small. A single fixed dyadic
cut controls both orientations up to and including the point one. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem drift_chart_eval (F : FBM (1/2)) (n : ℕ) (μ : ℝ)
    (z : Fin 3 → DyadicWorld F) (rev : Bool) (x : ℝ) :
    (kac (n+1) (fun j => μ+(-1)*oldChart n (physicalTerminalWord F n z) rev j)).eval x =
      -(kac (n+1) (oldChart n (physicalDriftWord F n μ z) rev)).eval x := by
  rw [← kac_neg_stream]
  have eq : (fun j => μ+(-1)*oldChart n (physicalTerminalWord F n z) rev j) =
      fun j => -oldChart n (physicalDriftWord F n μ z) rev j := by
    funext j
    cases rev <;> simp only [oldChart,physicalDriftWord,Bool.false_eq_true,ite_false,ite_true] <;> ring
  rw [eq]

theorem second_positive_bound (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {μ L : ℝ} (mp : 0 < μ) (lp : 0 ≤ L) (η : ℝ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ J : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      (secondConditional F W L η n).real (secondPositiveExterior F n μ J)ᶜ ≤ ε := by
  obtain ⟨C,_,cap⟩ := physical_whole_signed_drift_under_negative F ν H m0 m2 W raw ind noise
  have sm : Tendsto (fun j : ℕ => C*((sqrt 2)⁻¹)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (sqrt 2)⁻¹ by positivity) (inv_lt_one_of_one_lt₀ one_lt_sqrt_two)).const_mul C
  have tiny : 0 < ε*(μ/8)/2 := by positivity
  obtain ⟨j,hj⟩ := (sm.eventually (gt_mem_nhds tiny)).exists
  have tail : Tendsto (fun n => 3*(∫ x, |x| ∂ν)/(terminalCut n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp evenQuarter_tendsto)
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop ((2^j:ℕ):ℝ)] with J large
  filter_upwards [eventually_ge_atTop 4,evenQuarter_tendsto.eventually_ge_atTop (2^j),
    (prefixCover_tendsto.comp evenQuarter_tendsto).eventually_ge_atTop j,
    tail.eventually (gt_mem_nhds tiny)] with n n4 wh cv tn
  intro even
  let h := terminalCut n
  let S := escapeWindow h
  let f := forwardBarrier h L η
  have cf : Continuous f := by unfold f forwardBarrier; fun_prop
  have fp : ∀ t ∈ S, 0 ≤ f t := fun _ _ => mul_nonneg lp (exp_pos _).le
  have bound := cap n even n4 S S (escapeWindow_nonempty h) (escapeWindow_nonempty h)
    isCompact_Icc isCompact_Icc (escapeWindow_band h) (escapeWindow_band h)
    f f cf cf fp fp j cv wh μ mp (-1) (by norm_num)
  let A := symmetricSecondEvent F h L η
  let V := Measure.pi (fun _ : Fin 3 => W)
  let B := {z : Fin 3 → DyadicWorld F | ∃ x ∈ Icc (exp (-1/((2^j:ℕ):ℝ))) 1,
    (kac (n+1) (fun i => μ+(-1)*physicalTerminalWord F n z i)).eval x ≤ 0 ∨
    (kac (n+1) (fun i => μ+(-1)*physicalTerminalWord F n z (n-i))).eval x ≤ 0}
  have sub : (secondPositiveExterior F n μ J)ᶜ ⊆ B := by
    intro z bad
    by_contra good
    apply bad
    intro rev x lo hi
    have low : exp (-1/((2^j:ℕ):ℝ)) ≤ x := by
      apply le_trans _ lo
      apply exp_le_exp.mpr
      rw [neg_div,neg_div,neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [exp_pos J])
    by_contra! fail
    have t := (drift_chart_eval F n μ z rev x).trans_le (neg_nonpos.mpr fail)
    apply good
    refine ⟨x,⟨low,hi⟩,?_⟩
    cases rev
    · exact Or.inl t
    exact Or.inr t
  apply (measureReal_mono (μ:=ProbabilityTheory.cond V A) sub).trans
  have ma : MeasurableSet A := symmetricSecond_meas F h L η
  rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,←div_eq_mul_inv]
  change V.real (A ∩ B) / V.real A ≤ _
  apply le_trans bound
  apply (div_le_iff₀ (by positivity : 0 < μ/8)).mpr
  exact (add_le_add hj.le tn.le).trans_eq (add_halves _)

#print axioms second_positive_bound
end KiwiLean.R033
