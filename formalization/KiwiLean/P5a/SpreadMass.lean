module

public import KiwiLean.P5a.SpreadStream

/-! # Summing the local masses of a marked subprobability -/

@[expose] public section
namespace KiwiLean.P5a.Spread
open Filter MeasureTheory ProbabilityTheory Finset Real
open scoped ProbabilityTheory

set_option maxHeartbeats 1000000

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {a : ℤ → ℝ} {K n H M : ℕ} {A : Set (ℕ → ℝ)}

private theorem card_local (x T : ℝ) (hT : 0 ≤ T) (s : Finset ℤ) :
    ((s.filter fun a : ℤ => |x + a| ≤ T).card : ℝ) ≤ 2*T+1 := by
  have hs : (s.filter fun a : ℤ => |x + a| ≤ T) ⊆ Icc ⌈-x - T⌉ ⌊-x + T⌋ := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := abs_le.mp (mem_filter.mp ha).2
    exact mem_Icc.mpr ⟨Int.ceil_le.mpr (by linarith),Int.le_floor.mpr (by linarith)⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card hs)) ?_
  rw [Int.card_Icc]
  rcases le_total 0 (⌊-x+T⌋ + 1 - ⌈-x-T⌉) with h | h
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg h,Int.cast_sub,Int.cast_add,Int.cast_one]
    linarith [Int.floor_le (-x+T),Int.le_ceil (-x-T)]
  · rw [Int.toNat_of_nonpos h,Nat.cast_zero]
    linarith

noncomputable def localMass (μ : Measure Ω) (B : Set Ω) (R : Ω → ℝ) (T : ℝ) (j : ℤ) : ℝ :=
  μ.real (B ∩ {ω | |R ω + (j:ℝ)| ≤ T})

theorem local_mass [IsProbabilityMeasure μ] {B : Set Ω} {R : Ω → ℝ} {T : ℝ}
    (hB : MeasurableSet B) (hR : Measurable R) (hT : 0 ≤ T) :
    Summable (localMass μ B R T) ∧ (∑' j, localMass μ B R T j) ≤ (2*T+1)*μ.real B := by
  classical
  let E (j : ℤ) := B ∩ {ω | |R ω + (j:ℝ)| ≤ T}
  have hm (j) : MeasurableSet (E j) :=
    hB.inter (measurableSet_le (continuous_abs.measurable.comp (hR.add_const (j:ℝ))) measurable_const)
  have he (j) : localMass μ B R T j = ∫ ω, (E j).indicator (1 : Ω → ℝ) ω ∂μ :=
    (integral_indicator_one (hm j)).symm
  have hb (s : Finset ℤ) : ∑ j ∈ s, localMass μ B R T j ≤ (2*T+1)*μ.real B := by
    let f (j : ℤ) := (E j).indicator (1 : Ω → ℝ)
    have hi (j) (_ : j ∈ s) : Integrable (f j) μ :=
      (integrable_const (1:ℝ)).indicator (hm j)
    simp_rw [he]
    rw [← integral_finsetSum s hi]
    refine (integral_mono (integrable_finsetSum s hi)
      ((integrable_const (2*T+1)).indicator hB) ?_).trans_eq ?_
    · intro ω
      by_cases hw : ω ∈ B
      · rw [Set.indicator_of_mem hw]
        simp only [f,E,Set.indicator,Set.mem_inter_iff,Set.mem_ofPred_eq,hw,true_and,Pi.one_apply,
          Finset.sum_boole]
        exact card_local _ _ hT s
      · simp [f,E,Set.indicator,hw]
    · rw [integral_indicator hB,setIntegral_const,smul_eq_mul,mul_comm]
  have hs := summable_of_sum_le (f := localMass μ B R T) (fun _ => measureReal_nonneg) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

end KiwiLean.P5a.Spread
