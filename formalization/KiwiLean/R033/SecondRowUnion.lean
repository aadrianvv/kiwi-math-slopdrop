import KiwiLean.R033.SecondRowPrice
import KiwiLean.R033.InteriorThreeRows
/-! A single enlarged baseline controls every row after conditioning
on the alternating sign. The threshold is chosen independently of the horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

theorem second_row_union (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W]
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {γ B : ℝ} (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {p r ε : ℝ} (pn : 0 ≤ p) (rp : 0 < r) (ru : r < 1) (expo : 1 < r*(γ-2*p))
    (ep : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {h : ℕ}, 2 ≤ h → ∀ {L η : ℝ}, 0 ≤ L →
      (ProbabilityTheory.cond W (secondPhysicalEvent F h L η)).real
        (interiorRowBad F h p D) ≤ ε := by
  obtain ⟨C,cp,price⟩ := second_row_price F W ind noise rp ru
  obtain ⟨A,_,bound⟩ := interior_mark_budget F W noise bp I pn rp (le_refl 0) expo
  have sm : Tendsto (fun D : ℝ => C*(1/D^2)^r*A) atTop (𝓝 0) := by
    have d : Tendsto (fun D : ℝ => 1/D^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    simpa only [Real.zero_rpow rp.ne',mul_zero,zero_mul] using
      ((d.rpow_const (Or.inr rp.le)).const_mul C).mul_const A
  obtain ⟨D,dp,lim⟩ := ((eventually_gt_atTop (0:ℝ)).and (sm.eventually_le_const ep)).exists
  refine ⟨D,dp,?_⟩
  intro h wh L η lp
  let Q := ProbabilityTheory.cond W (secondPhysicalEvent F h L η)
  let N := prefixCover h
  let t := transferLevel p N
  let M := fun i => ∫ z, interiorMark F h i z ^ 2 ∂W
  let E := fun i : Fin N => {z | D * t i.val ≤ interiorMark F h i.val z}
  have sub : interiorRowBad F h p D ⊆ ⋃ i, E i := by
    rintro z ⟨i,hi,hb⟩
    exact Set.mem_iUnion.mpr ⟨⟨i,hi⟩,hb⟩
  obtain ⟨int,sum⟩ := bound h
  simp only [Real.rpow_zero,one_mul] at sum
  have each (i : Fin N) : Q.real (E i) ≤ C*(1/D^2)^r*(M i.val / (t i.val)^2)^r := by
    have tp : 0 < t i.val := transferLevel_pos ..
    have mn : 0 ≤ M i.val := integral_nonneg (fun _ => sq_nonneg _)
    have mg := mul_meas_ge_le_integral_of_nonneg (f:=fun z => interiorMark F h i.val z ^ 2)
      (ae_of_all _ (fun z => sq_nonneg _)) (int i.val) ((D*t i.val)^2)
    have top : W.real (E i) ≤ 1/D^2 * (M i.val / (t i.val)^2) := by
      have inc : E i ⊆ {z | (D*t i.val)^2 ≤ interiorMark F h i.val z ^ 2} :=
        fun _ hz => pow_le_pow_left₀ (mul_pos dp tp).le hz 2
      refine (measureReal_mono inc).trans ?_
      apply le_trans ((le_div_iff₀' (by positivity : 0 < (D*t i.val)^2)).mpr mg)
      change M i.val / (D*t i.val)^2 ≤ _
      rw [mul_pow]
      exact le_of_eq (by ring)
    apply (price wh (η:=η) lp i (D*t i.val)).trans
    rw [mul_assoc,←Real.mul_rpow (by positivity) (div_nonneg mn (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg top rp.le) cp.le
  refine (measureReal_mono (μ:=Q) sub).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun i _ => each i)).trans ?_))
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => (M i / (t i)^2)^r)]
  exact (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ C*(1/D^2)^r)).trans lim

theorem second_bad_price (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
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
      (secondConditional F W L η n).real (interiorBad F n p D) ≤ ε := by
  obtain ⟨D,dp,row⟩ := second_row_union F W ind noise bp I pn rp ru expo
    (by positivity : 0 < ε/4)
  have tail : Tendsto (fun n => 3*(∫ x, |x| ∂ν)/sqrt (terminalScale n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp terminalScale_tendsto)
  refine ⟨D,dp,?_⟩
  filter_upwards [tail.eventually_le_const (by positivity : 0 < D*(ε/2)),
    evenQuarter_tendsto.eventually_ge_atTop 2] with n cheap wide
  intro even L η lp
  let h := terminalCut n
  let A := secondPhysicalEvent F h L η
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
  have ma : MeasurableSet A := secondPhysicalEvent_meas F h L η
  unfold secondConditional symmetricSecondEvent
  apply (three_event_cond_cost W ma (interiorRowBad F h p D) C).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left (row (h:=h) (η:=η) wide lp)
    (by norm_num : (0:ℝ) ≤ 2)) middle).trans_eq (by ring)

#print axioms second_bad_price
end KiwiLean.R033
