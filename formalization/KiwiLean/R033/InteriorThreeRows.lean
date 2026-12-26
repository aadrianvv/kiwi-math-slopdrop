import KiwiLean.R033.InteriorRowUnion
import KiwiLean.R033.PhysicalTerminalBudget
import KiwiLean.R033.ThreeEventRatio

/-! Conditional price of a single common failure set for both orderings.
The middle is independent of the two conditioned end samples. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem three_event_cond_cost {Y : Type} [MeasurableSpace Y]
    (W : Measure Y) [IsProbabilityMeasure W] {A : Set Y} (ma : MeasurableSet A)
    (B C : Set Y) :
    let V := Measure.pi fun _ : Fin 3 => W
    let Q := ProbabilityTheory.cond V (endsEvent A A)
    Q.real {z | z 0 ∈ B ∨ z 1 ∈ B ∨ z 2 ∈ C} ≤
      2*(ProbabilityTheory.cond W A).real B + W.real C := by
  intro V Q
  have eq {X : Type} [MeasurableSpace X] (P : Measure X) {S : Set X} (m : MeasurableSet S)
      (T : Set X) : (ProbabilityTheory.cond P S).real T = P.real (S ∩ T) / P.real S := by
    simp only [measureReal_def,cond_apply m,ENNReal.toReal_mul,ENNReal.toReal_inv]
    ring
  have ea : endsEvent A A = threeConditions A A univ := by ext; simp [endsEvent,threeConditions]
  have mm : MeasurableSet (endsEvent A A) :=
    (ma.preimage (measurable_pi_apply (0:Fin 3))).inter (ma.preimage (measurable_pi_apply (1:Fin 3)))
  let R := ProbabilityTheory.cond W A
  have E (U T S : Set Y) :
      Q.real (threeConditions U T S) = R.real U * R.real T * W.real S := by
    unfold Q R
    rw [eq V mm,ea,three_event_ratio,eq W ma,eq W ma]
  have one : R.real univ ≤ 1 := measureReal_le_one
  have nonneg : 0 ≤ R.real univ := measureReal_nonneg
  have left : Q.real (threeConditions B univ univ) ≤ R.real B := by
    rw [E,show W.real univ = 1 from probReal_univ,mul_one]
    exact mul_le_of_le_one_right measureReal_nonneg one
  have right : Q.real (threeConditions univ B univ) ≤ R.real B := by
    rw [E,show W.real univ = 1 from probReal_univ,mul_one]
    exact mul_le_of_le_one_left measureReal_nonneg one
  have middle : Q.real (threeConditions univ univ C) ≤ W.real C := by
    rw [E]
    exact mul_le_of_le_one_left measureReal_nonneg
      ((mul_le_mul one one nonneg zero_le_one).trans_eq (one_mul _))
  have sub : {z : Fin 3 → Y | z 0 ∈ B ∨ z 1 ∈ B ∨ z 2 ∈ C} ⊆
      threeConditions B univ univ ∪ (threeConditions univ B univ ∪ threeConditions univ univ C) :=
    by simp [threeConditions,Set.subset_def]
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le ..).trans
  apply (add_le_add left ((measureReal_union_le ..).trans (add_le_add right middle))).trans_eq
  unfold R; ring

def interiorBad (F : FBM (1/2)) (n : ℕ) (p D : ℝ) : Set (Fin 3 → DyadicWorld F) :=
  {z | z 0 ∈ interiorRowBad F (terminalCut n) p D ∨
    z 1 ∈ interiorRowBad F (terminalCut n) p D ∨
    D ≤ middleMark n (terminalScale n) (ordinaryPhysicalStream F (z 2))}

theorem interior_bad_price (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {γ B : ℝ} (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {p r ε : ℝ} (pn : 0 ≤ p) (rp : 0 < r) (ru : r < 1) (expo : 1 < r*(γ-2*p))
    (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop, Even n → ∀ {L η : ℝ}, 0 ≤ L →
      (terminalConditional F W L η n).real (interiorBad F n p D) ≤ ε := by
  obtain ⟨D,dp,row⟩ := interior_row_union F W ind noise bp I pn rp ru expo
    (by positivity : 0 < ε/4)
  have tail : Tendsto (fun n => 3*(∫ x, |x| ∂ν)/sqrt (terminalScale n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp terminalScale_tendsto)
  refine ⟨D,dp,?_⟩
  filter_upwards [tail.eventually_le_const (by positivity : 0 < D*(ε/2)),
    evenQuarter_tendsto.eventually_ge_atTop 2] with n cheap wide
  intro even L η lp
  let h := terminalCut n
  let A := symmetricPhysicalEvent F h L η
  let R := terminalScale n
  let C := {z | D ≤ middleMark n R (ordinaryPhysicalStream F z)}
  obtain ⟨_,int,mean⟩ := physical_middle_mean W ν (ordinaryPhysicalStream F) raw H n R
  have middle : W.real C ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ dp
    have mg := mul_meas_ge_le_integral_of_nonneg
      (f:=fun z => middleMark n R (ordinaryPhysicalStream F z))
      (ae_of_all _ (fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sqrt_nonneg _)))
      int D
    refine mg.trans (mean.le.trans (le_trans ?_ cheap))
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun _ => abs_nonneg _))
    exact_mod_cast (show (middleSlots n).card≤3 by rcases middle_slots_size even with c|c <;>omega)
  have ma : MeasurableSet A := by
    have ne := nonempty_Icc.mpr (log_le_log (by norm_num : (0:ℝ)<2)
      (show 2 ≤ (h:ℝ)+2 by simp))
    exact physical_signed_meas F h _ ne (by fun_prop) (by fun_prop)
  unfold terminalConditional symmetricFourEvent
  rw [physical_wall_ends]
  apply (three_event_cond_cost W ma (interiorRowBad F h p D) C).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (row (h:=h) (η:=η) wide lp)
    (by norm_num : (0:ℝ) ≤ 2)) middle).trans_eq (by ring)

#print axioms interior_bad_price
end KiwiLean.R033
