import KiwiLean.P5a.MarkedWald
import Mathlib.Probability.Independence.InfinitePi

/-! Delete all zero increments before proving a lower bound. Unlike
conditioning the path on an infinite event, the first nonzero label
provides a finite-mean restart that preserves the required order. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

def LowerOn (S : Set ℝ) (F : ℕ → ℝ) : Prop :=
  ∀ (P : Measure (ℕ → ℝ)) [IsProbabilityMeasure P] (Y : ℕ → (ℕ → ℝ) → ℝ),
    CenteredWalk Y P → (∀ᵐ ω ∂P, Y 0 ω ∈ S) →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis Y P n

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {S : Set ℝ} {F : ℕ → ℝ}

theorem lower_delete_zero (hx : CenteredWalk X μ) (hs : MeasurableSet S)
    (hs' : ∀ᵐ ω ∂μ, X 0 ω ∈ S) (hl : LowerOn (S \ {0}) F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis X μ n := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  let ν := μ.map (X 0)
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hx.meas 0).aemeasurable).mpr inferInstance
  let Q := fun _ : ℕ ↦ ν
  let P := Measure.infinitePi Q
  have hpi (i : ℕ) : P.map (fun ω ↦ ω i) = ν := Measure.infinitePi_map_eval Q i
  have h : PathLaw P := by
    refine ⟨iIndepFun_infinitePi (P := Q) (X := fun _ ↦ id) (fun _ ↦ measurable_id),?_⟩
    exact fun i j ↦ ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply j).aemeasurable,
      (hpi i).trans (hpi j).symm⟩
  let Z := increments (id : ℝ → ℝ)
  have hi : IID Z P := h.increments_iid measurable_id
  have hd (i : ℕ) : IdentDistrib (Z i) (X 0) P μ :=
    ⟨(hi.meas i).aemeasurable,(hx.meas 0).aemeasurable,hpi i⟩
  have hZ : CenteredWalk Z P := ⟨hi,(hd 0).symm.memLp_snd hx.square,
    (hd 0).integral_eq.trans hx.centered,hx.variance.trans_eq (hd 0).sq.integral_eq.symm⟩
  let G : Set ℝ := {0}ᶜ
  have hg : MeasurableSet G := (measurableSet_singleton _).compl
  have hp : 0 < P {ω | ω 0 ∈ G} := by
    apply pos_of_ne_zero
    intro he
    have hz : ∀ᵐ ω ∂P, Z 0 ω = 0 := ae_iff.mpr he
    have heq : (fun ω ↦ Z 0 ω ^ 2) =ᵐ[P] (fun _ ↦ (0:ℝ)) := by
      filter_upwards [hz] with ω hw
      rw [hw,sq,zero_mul]
    exact hZ.variance.ne' ((integral_congr_ae heq).trans (integral_zero _ _))
  have hq : missProb P G < 1 := by
    change P.real ({ω | ω 0 ∈ G}ᶜ) < 1
    have h₀ : MeasurableSet {ω : ℕ → ℝ | ω 0 ∈ G} :=
      hg.preimage (show Measurable (fun ω : ℕ → ℝ ↦ ω 0) from measurable_pi_apply 0)
    rw [measureReal_compl h₀,probReal_univ]
    exact sub_lt_self _ (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
  have hY := h.marked_centered hg hq measurable_id hZ
    (hp.trans_le (measure_mono (fun _ hw ↦ ⟨hw,hw⟩)))
  have hy : ∀ᵐ ω ∂P, markedSums id G 0 ω ∈ S \ {0} := by
    have hall : ∀ᵐ ω ∂P, ∀ i, Z i ω ∈ S :=
      ae_all_iff.mpr fun i ↦ (hd i).symm.ae_mem_snd hs hs'
    filter_upwards [hall,h.first_pos hg hq] with ω hω hw
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
    obtain ⟨hn,hk'⟩ := first_iff.mp hk
    have hz : (∑ i ∈ range k, Z i ω) = 0 :=
      sum_eq_zero fun i hi' ↦ not_not.mp (mem_misses.mp hn i (mem_range.mp hi'))
    change walk (sample Z ω) (first G ω) ∈ S \ {0}
    rw [hk,walk,sum_range_succ]
    change (∑ i ∈ range k, Z i ω) + Z k ω ∈ S \ {0}
    rw [hz,zero_add]
    exact ⟨hω k,hk'⟩
  obtain ⟨a,ha,hlower⟩ := hl P _ hY hy
  obtain ⟨c,hc,h'⟩ := h.lower_of_marks measurable_id hg hq ha hlower
  have hpath : IdentDistrib (sample Z) (sample X) P μ :=
    IdentDistrib.pi (X := Z) (Y := X)
      (fun i ↦ (hd i).trans (hx.law 0 i)) hi.indep hx.indep
  refine ⟨c,hc,?_⟩
  filter_upwards [h'] with n hn
  exact hn.trans_eq (hpath.comp ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_lis n))).integral_eq

/-- It suffices to prove a lower estimate on a lattice with zero removed. -/
theorem lattice_lower (hx : CenteredWalk X μ) (a : ℝ)
    (hs : ∀ᵐ ω ∂μ, X 0 ω ∈ Set.range (fun z : ℤ ↦ a * z))
    (hl : LowerOn (Set.range (fun z : ℤ ↦ a * z) \ {0}) F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c * F n ≤ meanLis X μ n :=
  lower_delete_zero hx (Set.countable_range _).measurableSet hs hl

#print axioms lower_delete_zero
#print axioms lattice_lower
end
end KiwiLean.P5a.Renewal
