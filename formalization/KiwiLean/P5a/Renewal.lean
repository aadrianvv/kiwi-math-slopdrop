import KiwiLean.P5a.RandomClock
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! A regenerative construction on the actual path space. The single-block
hypotheses refer only to the first block and the restart map. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory ProbabilityTheory Filter Finset Function
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : Ω → Ω} {Y : Ω → ℝ} {X : ℕ → Ω → ℝ} {τ : Ω → ℕ}

def rewards (R : Ω → Ω) (Y : Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ := Y (R^[i] ω)

def clock (R : Ω → Ω) (τ : Ω → ℕ) (ω : Ω) (i : ℕ) : ℕ :=
  ∑ j ∈ range i, τ (R^[j] ω)

omit [IsProbabilityMeasure μ] in
theorem same_law (hR : MeasurePreserving R μ μ) (hY : Measurable Y) (i : ℕ) :
    IdentDistrib (rewards R Y i) Y μ μ := by
  have H : IdentDistrib (R^[i]) id μ μ :=
    ⟨(hR.iterate i).aemeasurable,measurable_id.aemeasurable,
      (hR.iterate i).map_eq.trans Measure.map_id.symm⟩
  exact H.comp hY

/-- Independence of the first reward and the entire restart state implies
mutual independence across any number of repetitions. -/
theorem iid (hR : MeasurePreserving R μ μ) (hY : Measurable Y) (hi : IndepFun Y R μ) :
    IID (rewards R Y) μ := by
  refine ⟨fun i ↦ hY.comp (hR.iterate i).measurable,?_,
    fun i j ↦ (same_law hR hY i).trans (same_law hR hY j).symm⟩
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro s sets
  induction s using Finset.induction_on_min with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hsets
    have hs : ∀ i ∈ s, MeasurableSet (sets i) :=
      fun i hi' ↦ hsets i (mem_insert_of_mem hi')
    let A := Y ⁻¹' sets a
    let B := ⋂ j ∈ s, rewards R Y (j-(a+1)) ⁻¹' sets j
    have hA : MeasurableSet A := (hsets a (mem_insert_self _ _)).preimage hY
    have hB : MeasurableSet B := MeasurableSet.biInter (countable_toSet s)
      (fun j hj ↦ (hs j hj).preimage (hY.comp (hR.iterate _).measurable))
    have hpre : (⋂ j ∈ s, rewards R Y j ⁻¹' sets j) = R^[a] ⁻¹' (R ⁻¹' B) := by
      have he (ω : Ω) (j : ℕ) (hj : j ∈ s) :
          rewards R Y (j-(a+1)) (R (R^[a] ω)) = rewards R Y j ω := by
        unfold rewards
        rw [← iterate_succ_apply' R a ω,← iterate_add_apply R (j-(a+1)) (a+1) ω,
          Nat.sub_add_cancel (hlt j hj)]
      ext ω
      simp only [B,Set.mem_preimage,Set.mem_iInter]
      exact ⟨fun h j hj ↦ (he ω j hj).symm ▸ h j hj,
        fun h j hj ↦ (he ω j hj) ▸ h j hj⟩
    rw [set_biInter_insert,prod_insert (fun h ↦ (hlt a h).false),← ih hs,hpre]
    change μ (R^[a] ⁻¹' A ∩ R^[a] ⁻¹' (R ⁻¹' B)) =
      μ (R^[a] ⁻¹' A) * μ (R^[a] ⁻¹' (R ⁻¹' B))
    have hRB := hB.preimage hR.measurable
    rw [← Set.preimage_inter,(hR.iterate a).measure_preimage (hA.inter hRB).nullMeasurableSet,
      (hR.iterate a).measure_preimage hA.nullMeasurableSet,
      (hR.iterate a).measure_preimage hRB.nullMeasurableSet]
    exact hi.measure_inter_preimage_eq_mul _ _ (hsets a (mem_insert_self _ _)) hB

omit [IsProbabilityMeasure μ] in
theorem clock_mean (hR : MeasurePreserving R μ μ) (hm : Measurable τ)
    (hi : Integrable (fun ω ↦ (τ ω:ℝ)) μ) (n : ℕ) :
    Integrable (fun ω ↦ (clock R τ ω n:ℝ)) μ ∧
      (∫ ω, (clock R τ ω n:ℝ) ∂μ) = n * (∫ ω, (τ ω:ℝ) ∂μ) := by
  let f (ω : Ω) : ℝ := τ ω
  have hf : Measurable f := (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hm
  have hj (i : ℕ) (_ : i ∈ range n) : Integrable (rewards R f i) μ :=
    (same_law hR hf i).symm.integrable_snd hi
  have he : (fun ω ↦ (clock R τ ω n:ℝ)) = fun ω ↦ ∑ i ∈ range n, rewards R f i ω := by
    funext ω
    rw [clock,Nat.cast_sum]
    rfl
  change Integrable (fun ω ↦ (clock R τ ω n:ℝ)) μ ∧
    (∫ ω, (clock R τ ω n:ℝ) ∂μ) = n * (∫ ω, f ω ∂μ)
  rw [he,integral_finsetSum _ hj]
  refine ⟨integrable_finsetSum _ hj,?_⟩
  calc
    _ = ∑ _i ∈ range n, (∫ ω, f ω ∂μ) :=
      sum_congr rfl (fun i _ ↦ (same_law hR hf i).integral_eq)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

omit [IsProbabilityMeasure μ] in
theorem sampled_positions (hR : MeasurePreserving R μ μ)
    (hb : ∀ᵐ ω ∂μ, 0 < τ ω ∧ sample X (R ω) = shift (τ ω) (sample X ω) ∧
      Y ω = walk (sample X ω) (τ ω)) :
    ∀ᵐ ω ∂μ, StrictMono (clock R τ ω) ∧ ∀ i,
      walk (sample (rewards R Y) ω) i = walk (sample X ω) (clock R τ ω i) := by
  have hh := ae_all_iff.mpr (fun i : ℕ ↦
    (hR.iterate i).quasiMeasurePreserving.tendsto_ae.eventually hb)
  filter_upwards [hh] with ω hw
  have hc (i : ℕ) : clock R τ ω (i+1) = clock R τ ω i + τ (R^[i] ω) := sum_range_succ _ _
  have hs (i : ℕ) : sample X (R^[i] ω) = shift (clock R τ ω i) (sample X ω) := by
    induction i with
    | zero => ext j; simp [clock,shift]
    | succ i ih =>
      rw [iterate_succ_apply',(hw i).2.1,ih,hc]
      ext j
      simp only [shift,Nat.add_assoc]
  constructor
  · apply strictMono_nat_of_lt_succ
    intro i
    rw [hc]
    exact Nat.lt_add_of_pos_right (hw i).1
  intro i
  induction i with
  | zero => simp [clock,walk]
  | succ i ih =>
    rw [show walk (sample (rewards R Y) ω) (i+1) =
      walk (sample (rewards R Y) ω) i + Y (R^[i] ω) from sum_range_succ _ _,
      ih,hc,walk_add,(hw i).2.2,hs]

/-- Every integrable restart clock transfers the lower bound with only a
constant-factor loss. This also handles deleting zero steps. -/
theorem lower (hX : IID X μ) (hR : MeasurePreserving R μ μ)
    (hY : Measurable Y) (hi : IndepFun Y R μ)
    (hm : Measurable τ) (hint : Integrable (fun ω ↦ (τ ω:ℝ)) μ)
    (hb : ∀ᵐ ω ∂μ, 0 < τ ω ∧ sample X (R ω) = shift (τ ω) (sample X ω) ∧
      Y ω = walk (sample X ω) (τ ω))
    {F : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hl : ∀ᶠ n in atTop, c * F n ≤ meanLis (rewards R Y) μ n) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b * F n ≤ meanLis X μ n := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (2*(∫ ω, (τ ω:ℝ) ∂μ)))
  obtain ⟨hk₀,hk'⟩ := max_lt_iff.mp hk
  refine hX.lower_of_random_clock (iid hR hY hi) (clock R τ) (Nat.cast_pos.mp hk₀) ?_ ?_ hc hl
  · filter_upwards [sampled_positions hR hb] with ω hw
    exact ⟨hw.1,fun i j h ↦ by rwa [hw.2 i,hw.2 j] at h⟩
  · filter_upwards with n
    obtain ⟨hn,he⟩ := clock_mean hR hm hint n
    refine ⟨hn,?_⟩
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hk'.le (Nat.cast_nonneg (α := ℝ) n)]

#print axioms iid
#print axioms lower
end
end KiwiLean.P5a.Renewal
