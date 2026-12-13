import KiwiLean.P5a.DualOutput
import KiwiLean.P5a.DualReward

/-! Conditional payment at each observation gives the mixed product
formula on the sequence read off the coupled event path. -/
namespace KiwiLean.P5a.Crossing.Dual.Coupon
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology
noncomputable section

variable {π : Measure Proposal} (C : Coupon π) {p : Proposal} {R : ℝ}

theorem toss_value (hr : 0 < R) (hp : live p) (s : State) (x : Reg) :
    (∫ t, C.value (sampleStep R (s,x,p,t)) ∂unitLaw) =
      C.past x.2.2.1 x.2.2.2 *
      (quote (C.f x.2.2.1) (origin x p) (usePair x p) * C.tail (x.2.2.1+1)) := by
  let a := usePair x p
  let b := clip R s a
  have ha : live a := by unfold a usePair; split <;> assumption
  have hb : live b := by
    unfold b clip
    split
    · exact sk_live s hr
    · exact ha
  have he (t : ℝ) : C.value (sampleStep R (s,x,p,t)) =
      C.past x.2.2.1 x.2.2.2 *
        (quote (C.f x.2.2.1) (origin x p) (move a (roll a b t)) * C.tail (x.2.2.1+1)) := by
    exact C.value_record _ _ _ _ (valid_after ha hb 0 t).1
      (by simp [move]; exact add_pos ha.1 ha.2)
  simp_rw [he]
  exact quote_average _ _ _ _ ha hb

variable [IsProbabilityMeasure π]

theorem next_value (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (s : State) (x : Reg) :
    (∫ p, ∫ t, C.value (sampleStep R (s,x,p,t)) ∂unitLaw ∂π) = C.value x := by
  rw [integral_congr_ae (hp.mono fun _ hw ↦ C.toss_value hr hw s x)]
  by_cases h : live x.1
  · simp [value,origin,usePair,h]
  · simp only [value,origin,usePair,ite_eq_right h,integral_const_mul,integral_mul_const]
    rw [← C.recursion]

theorem expected_value (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N i : ℕ) :
    (∫ ω, C.value (logbook R N i ω) ∂source π) = C.tail 0 := by
  have hh := carry_value R N emptyReg i (measurable_sampleStep R) C.measurable_value
    C.value_bound (C.next_value hp hr)
  exact hh.trans (by simp [value,past,emptyReg,live])

omit [IsProbabilityMeasure π] in
theorem terminal_value (K : ℕ) (hf : ∀ j, K ≤ j → ∀ z, C.f j z = 1)
    (ht : ∀ j, K ≤ j → C.tail j = 1) {N i : ℕ} {ω : Tape}
    (hi : K ≤ (logbook R N i ω).2.2.1) :
    C.value (logbook R N i ω) = ∏ j ∈ range K, C.f j (output R N ω j) := by
  let x := logbook R N i ω
  have he : C.past x.2.2.1 x.2.2.2 = ∏ j ∈ range K, C.f j (output R N ω j) := by
    refine Eq.trans (prod_subset (f := fun j ↦ C.f j (x.2.2.2 j)) (range_mono hi) ?_).symm ?_
    · intro j _ hj
      exact hf j (le_of_not_gt (mt mem_range.mpr hj)) _
    · refine prod_congr rfl fun j hj ↦ ?_
      rw [output_eq ((mem_range.mp hj).trans_le hi)]
  change C.value x = _
  unfold value
  rw [he,ht _ hi,ht _ (hi.trans (Nat.le_succ _))]
  split
  next h =>
    have hp := (add_pos h.1 h.2).ne'
    have hh : ∀ z, C.f x.2.2.1 z = 1 := hf _ hi
    simp [quote,hh,add_comm x.1.2 x.1.1,hp]
  next => rw [mul_one]

theorem payout (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N K : ℕ)
    (hf : ∀ j, K ≤ j → ∀ z, C.f j z = 1) (ht : ∀ j, K ≤ j → C.tail j = 1) :
    (∫ ω, ∏ j ∈ range K, C.f j (output R N ω j) ∂source π) = C.tail 0 := by
  have hl : ∀ᵐ ω ∂source π, Tendsto (fun n ↦ C.value (logbook R N n ω)) atTop
      (𝓝 (∏ j ∈ range K, C.f j (output R N ω j))) := by
    filter_upwards [terminates hp hr N] with ω hw
    obtain ⟨i,hi⟩ := hw
    apply tendsto_const_nhds.congr'
    exact (settled hi K).mono fun _ hn ↦ (C.terminal_value K hf ht hn).symm
  have h := tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun n ↦ (C.measurable_value.comp (logbook_meas R N n)).aestronglyMeasurable))
    ⟨1,Eventually.of_forall (fun _ ↦ ae_of_all _ (fun _ ↦ C.value_bound _))⟩ hl
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n ↦ (C.expected_value hp hr N n).symm))

#print axioms payout
end
end KiwiLean.P5a.Crossing.Dual.Coupon
