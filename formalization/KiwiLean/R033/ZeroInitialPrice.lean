import KiwiLean.R033.ZeroInitialMark
import KiwiLean.R033.InteriorThreeRows
import KiwiLean.R033.EscapeGaussianWall

/-! The heights at the initial approximation cut are uniformly
bounded in probability under joint conditioning. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

def zeroCutBad (F : FBM (1/2)) (h k : ℕ) (D : ℝ) : Set (Fin 3 → DyadicWorld F) :=
  {z | (∃ sg : Bool, D ≤ initialHeight F h k sg (z 0)) ∨
    (∃ sg : Bool, D ≤ initialHeight F h k sg (z 1))}

theorem zero_cut_price (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {L ε : ℝ} (lp : 0 ≤ L) (η : ℝ) (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ k : ℕ,
      let Q := ProbabilityTheory.cond (Measure.pi (fun _ : Fin 3 => W)) (symmetricFourEvent F h L η)
      Q.real (zeroCutBad F h k D) ≤ ε := by
  obtain ⟨C,cn,pay⟩ := physical_cut_posterior F
  let D := 1+4*C/ε
  have dp : 0 < D := by unfold D; positivity
  have lim : C/D ≤ ε/4 := by
    apply (div_le_iff₀ dp).mpr
    unfold D
    field_simp
    linarith
  refine ⟨D,dp,?_⟩
  intro h wh k Q
  let f := fun t => L * exp (-η * min (t-log 2) (log ((h:ℝ)+2)-t))
  have cf : Continuous f := by unfold f; fun_prop
  have fp (t) (_ : t ∈ escapeWindow h) : 0 ≤ f t := mul_nonneg lp (exp_pos _).le
  let A := physicalSignedEvent F h (escapeWindow h) f f
  have ma : MeasurableSet A := physical_signed_meas F h _ (escapeWindow_nonempty h) cf cf
  let R := ProbabilityTheory.cond W A
  let E := fun sg => {z | D ≤ initialHeight F h k sg z}
  let B := {z | ∃ sg : Bool, D ≤ initialHeight F h k sg z}
  have each (sg : Bool) : R.real (E sg) ≤ ε/4 := by
    obtain ⟨int,cost⟩ := pay W ind noise h wh _ (escapeWindow_nonempty h) (escapeWindow_band h)
      f f cf cf fp fp sg k
    have nonneg (z : DyadicWorld F) : 0 ≤ initialHeight F h k sg z := by
      unfold initialHeight physicalCutHeight
      exact cutHeight_nonneg _ _ _ _ (fun i _ =>
        mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..))
    have mg := mul_meas_ge_le_integral_of_nonneg (μ:=W.restrict A) (f:=initialHeight F h k sg)
      (ae_of_all _ nonneg) int.integrableOn D
    rw [measureReal_restrict_apply' ma,inter_comm] at mg
    refine le_trans ?_ lim
    apply (le_div_iff₀ dp).mpr
    refine le_trans ?_ ((div_le_div_of_nonneg_right mg measureReal_nonneg).trans cost)
    unfold R E
    rw [measureReal_def,cond_apply ma,ENNReal.toReal_mul,ENNReal.toReal_inv]
    simp only [measureReal_def]
    exact le_of_eq (by ring)
  have both : R.real B ≤ ε/2 := by
    have sub : B ⊆ E false ∪ E true := by
      rintro z ⟨sg,hz⟩
      cases sg
      · exact Or.inl hz
      exact Or.inr hz
    exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans
      ((add_le_add (each false) (each true)).trans_eq (by ring)))
  have cap := three_event_cond_cost W ma B ∅
  simp only [Set.notMem_empty,or_false,measureReal_empty,add_zero] at cap
  unfold Q symmetricFourEvent
  rw [physical_wall_ends]
  exact cap.trans ((mul_le_mul_of_nonneg_left both (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem zero_cut_exists {D J δ : ℝ} (dp : 0 < D) (bp : 0 < δ) :
    ∃ k : ℕ, log 2 + J ≤ cutClock k ∧ D * exp (-2*(cutClock k-(log 2+J))) ≤ δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((J + |log (δ/D)|)/log 2)
  have step := (div_lt_iff₀ (log_pos one_lt_two)).mp hk
  refine ⟨k,by rw [cutClock_embedding]; linarith only [step,abs_nonneg (log (δ/D))],?_⟩
  apply (le_div_iff₀' dp).mp
  apply (le_log_iff_exp_le (div_pos bp dp)).mp
  rw [cutClock_embedding]
  linarith only [step,neg_le_abs (log (δ/D)),abs_nonneg (log (δ/D))]

#print axioms zero_cut_price
#print axioms zero_cut_exists
end KiwiLean.R033
