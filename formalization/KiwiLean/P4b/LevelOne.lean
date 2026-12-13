import KiwiLean.P4b.LampertiBlock

/-! Level one in the original time variable. Its Lamperti transform
corresponds to all log-times up to the prescribed endpoint. -/
namespace KiwiLean.P4b
open Filter MeasureTheory ProbabilityTheory Set Real Gauss
open scoped Topology
noncomputable section

def levelOne {Ω : Type*} [MeasurableSpace Ω] (I : Ω → ℝ → ℝ) (μ : Measure Ω) (T : ℝ) :=
  μ.real {ω | ∀ t ∈ Icc 0 T, I ω t ≤ 1}

def HasLevelRate {Ω : Type*} [MeasurableSpace Ω] (I : Ω → ℝ → ℝ) (μ : Measure Ω) (a : ℝ) : Prop :=
  (∀ᶠ T in atTop, 0 < levelOne I μ T) ∧
  Tendsto (fun T ↦ -log (levelOne I μ T) / log T) atTop (𝓝 a)

lemma pos_of_cover {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : ℕ → Set Ω} (h : ∀ᵐ ω ∂μ, ∃ n, ω ∈ s n) :
    ∃ n, 0 < μ.real (s n) := by
  have he : μ (⋃ n, s n) = 1 := by
    rw [← measure_univ (μ := μ)]
    apply measure_congr
    filter_upwards [h] with ω hw
    simp [hw]
  obtain ⟨n,hn⟩ := exists_measure_pos_of_not_measure_iUnion_null (he.trans_ne one_ne_zero)
  exact ⟨n,ENNReal.toReal_pos hn.ne' (measure_ne_top μ _)⟩

namespace LampertiLaw

variable {h c r : ℝ} {L : LampertiLaw h} {I : L.Ω → ℝ → ℝ}

/-- Pathwise definition of the rescaling, with the original right limit at zero. -/
def Rescales (L : LampertiLaw h) (I : L.Ω → ℝ → ℝ) (c r : ℝ) : Prop :=
  ∀ᵐ ω ∂L.μ, I ω 0 = 0 ∧ Tendsto (I ω) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ s : ℝ, L.X s ω = c * exp (-r*s) * I ω (exp s)

theorem Rescales.level_eq (hi : L.Rescales I c r) (hc : 0 < c) (T : ℝ) :
    levelOne I L.μ (exp T) = L.μ.real (below L.X (Iic T) (fun s ↦ c * exp (-r*s))) := by
  unfold levelOne Measure.real
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hi] with ω hω
  rw [eq_iff_iff]
  constructor
  · intro hI s hs
    rw [hω.2.2]
    exact mul_le_of_le_one_right (by positivity)
      (hI (exp s) ⟨(exp_pos s).le,Real.exp_le_exp.mpr hs⟩)
  intro hX t ht
  rcases ht.1.eq_or_lt with he | hp
  · rw [← he,hω.1]
    exact zero_le_one
  have ht' := hX (log t) ((Real.log_le_iff_le_exp hp).mpr ht.2)
  rw [hω.2.2,exp_log hp] at ht'
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using ht') (by positivity)

theorem Rescales.past_positive (hi : L.Rescales I c r) (hc : 0 < c) :
    ∃ n : ℕ, 0 < L.μ.real (below L.X (Iic (-(n:ℝ))) (fun s ↦ c * exp (-r*s))) := by
  apply pos_of_cover
  filter_upwards [hi] with ω hω
  have ht := hω.2.1.comp Real.tendsto_exp_atBot_nhdsGT
  obtain ⟨a,ha⟩ := eventually_atBot.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨n,hn⟩ := exists_nat_gt (-a)
  refine ⟨n,?_⟩
  intro t ht'
  rw [hω.2.2]
  exact mul_le_of_le_one_right (by positivity) (ha _ (ht'.trans (by linarith))).le

theorem Rescales.level_lower (hi : L.Rescales I c r) (hc : 0 < c)
    (hh : 0 < h) (hh' : h < 1) :
    ∃ K d : ℝ, 0 < K ∧ 0 ≤ d ∧ ∀ T : ℝ, 0 ≤ T →
      K * survival L.samples L.μ (T + d) ≤ levelOne I L.μ (exp T) := by
  obtain ⟨n,hn⟩ := hi.past_positive hc
  refine ⟨_,n,hn,Nat.cast_nonneg _,?_⟩
  intro T ht
  rw [hi.level_eq hc,← L.translated_zero (-n) (add_nonneg ht (Nat.cast_nonneg _)),
    show -(n:ℝ) + (T + n) = T by ring]
  refine (L.block_positive hh hh' nonempty_Iic
    (nonempty_Icc.mpr (show -(n:ℝ) ≤ T by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (b := fun s ↦ c * exp (-r*s)) (c := 0) (by fun_prop) continuous_const).trans
    (measureReal_mono ?_)
  intro ω hω t ht'
  rcases le_total t (-(n:ℝ)) with h' | h'
  · exact hω.1 t h'
  · exact (hω.2 t ⟨h',ht'⟩).trans (show (0:ℝ) ≤ c * exp (-r*t) by positivity)

#print axioms Rescales.level_eq
#print axioms Rescales.level_lower
end LampertiLaw
end
end KiwiLean.P4b
