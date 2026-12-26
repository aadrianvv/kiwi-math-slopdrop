import KiwiLean.R033.PhysicalSpliceException
import KiwiLean.R033.SecondPhysicalEvent
import KiwiLean.R033.PhysicalNegativeResamplePrice

/-! Conditional price of both signed prefix maxima and the retained
middle when only the alternating signs are constrained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem second_splice_exception (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (H0 : (∫ x, x ∂ν) = 0) (H2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {d ε : ℝ} (dp : 0 < d) (ep : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Even n → ∀ η : ℝ,
      (secondConditional F W 0 η n).real (physicalSpliceBad F n J d) ≤ ε := by
  obtain ⟨C,_,price⟩ := physical_negative_resample_price F ν H H0 H2 W raw ind noise
  let V := Measure.pi fun _ : Fin 3 => W
  let c := ε*d/4
  have cp : 0 < c := by unfold c; positivity
  have T : Tendsto (fun J : ℕ => 2*C*((sqrt 2)⁻¹)^J) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr (sqrt_nonneg 2)) (inv_lt_one_of_one_lt₀ one_lt_sqrt_two)).const_mul (2*C)
  have R : Tendsto (fun n : ℕ => (terminalCut n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp evenQuarter_tendsto)
  have M : Tendsto (fun n : ℕ => 3*(∫ x, |x| ∂ν)/((terminalCut n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop R
  filter_upwards [T.eventually_le_const cp] with J cheap
  filter_upwards [M.eventually_le_const cp,eventually_ge_atTop (4:ℕ),
    (prefixCover_tendsto.comp evenQuarter_tendsto).eventually_ge_atTop J] with n middle n4 cover
  intro hn η
  let A := symmetricSecondEvent F (terminalCut n) 0 η
  let Q := ProbabilityTheory.cond V A
  have ma : MeasurableSet A := symmetricSecond_meas ..
  let B := fun s => {z | d ≤ physicalSpliceCost F n J s z}
  have each (s : ℝ) (sg : s^2=1) : Q.real (B s) ≤ ε/2 := by
    obtain ⟨int,cost⟩ := price sg hn n4 J cover _ (escapeWindow_nonempty _)
      isCompact_Icc (escapeWindow_band _) (forwardBarrier (terminalCut n) 0 η)
      (by unfold forwardBarrier; fun_prop) (by intro t _; simp [forwardBarrier])
    have eq : physicalSpliceCost F n J s = negativeWholeResampleBill F s n J :=
      funext (physicalSpliceCost_eq F n J s)
    rw [←eq] at int cost
    change (∫ z in A, physicalSpliceCost F n J s z ∂V)/V.real A ≤ _ at cost
    have mg := mul_meas_ge_le_integral_of_nonneg (μ:=V.restrict A)
      (ae_of_all _ (physicalSpliceCost_nonneg F n J s)) int.integrableOn d
    rw [measureReal_restrict_apply' ma,inter_comm] at mg
    apply le_of_mul_le_mul_left _ dp
    rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv]
    have lim := (div_le_div_of_nonneg_right mg measureReal_nonneg).trans cost
    have cap : 2*C*((sqrt 2)⁻¹)^J + 3*(∫ x, |x| ∂ν)/((terminalCut n:ℝ)+1) ≤ d*(ε/2) := by
      unfold c at middle cheap
      linarith only [middle,cheap]
    refine le_trans ?_ (lim.trans cap)
    unfold B
    simp only [measureReal_def]
    exact le_of_eq (by ring)
  have sub : physicalSpliceBad F n J d ⊆ B 1 ∪ B (-1) := by
    rintro z ⟨s,sg,h⟩
    rcases sq_eq_one_iff.mp sg with rfl|rfl
    · exact Or.inl h
    exact Or.inr h
  exact (measureReal_mono (μ:=Q) sub).trans ((measureReal_union_le ..).trans
    ((add_le_add (each 1 (by norm_num)) (each (-1) (by norm_num))).trans_eq (by ring)))

#print axioms second_splice_exception
end KiwiLean.R033
