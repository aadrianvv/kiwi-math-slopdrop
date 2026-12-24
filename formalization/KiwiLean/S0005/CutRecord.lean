import KiwiLean.S0005.CutRecordPulse

/-! S0005. The probability of a horizontal wedge record at a fixed
negative level is zero. Countably many tests are reached by monotone
limits of finite observation grids, without using a strong Markov theorem. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

open Filter Topology
variable [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x K : ℝ} {i : ℕ}

namespace Record

def seen (W : ℝ → Ω → ℂ) (x K : ℝ) (i : ℕ) (S : Finset Tick) := ⋃ s ∈ S, enter W x K i s

private theorem finite (h : Brownian μ W) (hx : x < 0) (hk : 0 ≤ K) (S : Finset Tick) :
    μ.real (seen W x K i S ∩ reaches W x K (i+1)) ≤ loss μ W K * μ.real (seen W x K i S) := by
  induction S using Finset.induction_on_max with
  | empty => simp [seen]
  | insert t S lt ih =>
    have m : Past W (time t) (seen W x K i S) :=
      MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun hs =>
        (enter_past W x K i s).later (time_mono (lt s hs).le)
    let A := enter W x K i t \ seen W x K i S
    have mA : Past W (time t) A := (enter_past W x K i t).diff m
    have sub : A ⊆ enter W x K i t := sdiff_subset
    have g := squeeze h hx hk t mA sub
    have e : seen W x K i (insert t S) = seen W x K i S ∪ A := by
      unfold A
      rw [union_sdiff_self,union_comm]
      simp [seen]
    have d : Disjoint (seen W x K i S) A := disjoint_left.mpr fun _ l r => r.2 l
    rw [e,union_inter_distrib_right,measureReal_union d (mA.meas h),mul_add]
    exact (measureReal_union_le ..).trans (add_le_add ih g)

private theorem shrink (h : Brownian μ W) (hx : x < 0) (hk : 0 ≤ K) (i : ℕ) :
    μ.real (reaches W x K (i+1)) ≤ loss μ W K * μ.real (reaches W x K i) := by
  let B := reaches W x K (i+1)
  let A (S : Finset Tick) := seen W x K i S ∩ B
  have monotone : Monotone A := by
    intro S T le ω hw
    obtain ⟨s,hs,hω⟩ := mem_iUnion₂.mp hw.1
    exact ⟨mem_iUnion₂.mpr ⟨s,le hs,hω⟩,hw.2⟩
  have hB : μ B ≤ μ (⋃ S, A S) := by
    refine measure_mono_ae ?_
    filter_upwards [h.continuous,h.start] with ω hw hz hω
    obtain ⟨r,hr,_,g⟩ := mem_iUnion.mp hω
    rw [gap_succ] at hr
    have h' : (W (time r) ω).re < x + 3/4 * gap x i := by linarith [gap_pos hx i]
    have H := reaches_of_point hx i (Ico_subset_Icc_self (time_mem r)) hw hz h' g
    obtain ⟨s,hs⟩ := mem_iUnion.mp H
    exact mem_iUnion.mpr ⟨{s},mem_iUnion₂.mpr ⟨s,Finset.mem_singleton_self _,hs⟩,hω⟩
  have b := (loss_mem h K).1
  let c := loss μ W K * μ.real (reaches W x K i)
  have hc : 0 ≤ c := mul_nonneg b measureReal_nonneg
  have l : μ (⋃ S, A S) ≤ ENNReal.ofReal c := by
    rw [monotone.measure_iUnion]
    refine iSup_le fun S => ?_
    have sub : seen W x K i S ⊆ reaches W x K i :=
      iUnion₂_subset fun s _ => subset_iUnion _ s
    have H : μ.real (A S) ≤ c := (finite h hx hk S).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono sub) b)
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal H
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hB.trans l)).trans_eq
    (ENNReal.toReal_ofReal hc)

theorem vanish (h : Brownian μ W) (hx : x < 0) (hk : 0 ≤ K) :
    μ (⋂ i, reaches W x K i) = 0 := by
  have G := loss_mem h K
  have E (i : ℕ) : μ.real (reaches W x K i) ≤ (loss μ W K)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ']
      exact (shrink h hx hk i).trans (mul_le_mul_of_nonneg_left ih G.1)
  by_contra! h'
  have H := pos_real.mpr (pos_of_ne_zero h')
  obtain ⟨i,hi⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one G.1 G.2).eventually
    (gt_mem_nhds H)).exists
  exact hi.not_ge ((measureReal_mono (iInter_subset (reaches W x K) i)).trans (E i))

end Record

theorem record_null (h : Brownian μ W) (hx : x < 0) (hk : 0 ≤ K) :
    ∀ᵐ ω ∂μ, ¬∃ t ∈ Ioc (0:ℝ) 1, (W t ω).re = x ∧ ∀ u ∈ Icc 0 t,
      (W t ω).re ≤ (W u ω).re ∧
        |(W u ω - W t ω).im| ≤ K * (W u ω - W t ω).re := by
  have H : ∀ᵐ ω ∂μ, ω ∉ ⋂ i, Record.reaches W x K i := by
    simpa only [ae_iff,not_not,ofPred_mem_eq] using Record.vanish h hx hk
  filter_upwards [h.continuous,h.start,H] with ω hw hz hω
  rintro ⟨t,ht,he,m⟩
  apply hω
  apply mem_iInter.mpr
  intro i
  apply Record.reaches_of_point hx i (Ioc_subset_Icc_self ht) hw hz
  · linarith [Record.gap_pos hx i]
  intro j u hu
  have hu' := (Record.time_mem u).1
  have d := sq_nonneg (Record.gap x j)
  have A := (m _ ⟨add_nonneg hu' d,hu⟩).2
  have B := (m _ ⟨hu',by linarith⟩).2
  rw [Complex.sub_im,Complex.sub_re,he] at A B
  rw [Complex.sub_im]
  have k := abs_sub_le (W (Record.time u + Record.gap x j ^ 2) ω).im (W t ω).im
    (W (Record.time u) ω).im
  rw [abs_sub_comm (W t ω).im] at k
  linarith

#print axioms record_null
end KiwiLean.S0005.Cut
