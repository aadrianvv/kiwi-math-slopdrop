import KiwiLean.P5a.LaunchPair
import KiwiLean.P5a.LaunchAlign

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Function

variable {d a b : ℝ} {w : ℕ → Bool} {J : Set ℝ}

/-- The unique event index at which crossing k is to be launched. -/
def start (R d : ℝ) (N k : ℕ) (w : ℕ → Bool) (j : ℕ) :=
  matched R N w j ∩ {ω | boundary (path R N j ω) (k+1) ∧ ready d (path R N j ω)}

def selected (R d : ℝ) (N k : ℕ) (w : ℕ → Bool) :=
  ⋃ j, start R d N k w j ∩ spells R N w

def window (R d : ℝ) (N k : ℕ) (w : ℕ → Bool) (J : Set ℝ) (m : ℕ) :=
  ⋃ j, trial (start R d N k w j) R d N k j w J m

theorem start_early (R d : ℝ) (N k : ℕ) (w : ℕ → Bool) (j : ℕ) :
    Early j (start R d N k w j) := by
  have hs := path_meas R N j
  have hb : MeasurableSet {ω | boundary (path R N j ω) (k+1)} :=
    (measurable_live hs.snd.fst).compl.inter (measurableSet_eq_fun hs.snd.snd measurable_const)
  have he : MeasurableSet {ω | ready d (path R N j ω)} := by
    simp only [ready,imp_iff_not_or]
    exact (measurable_live hs.fst).compl.union
      (measurableSet_le (hs.fst.fst.min hs.fst.snd) measurable_const)
  refine ⟨(measurable_matched R N w j).inter (hb.inter he),?_⟩
  intro x y h
  simp only [start,mem_inter_iff,mem_ofPred_eq,matched_prefix R N w j x y h,
    path_prefix R N j x y h]

theorem start_lt (h : ω ∈ start R d N k w i) (hij : i < j) :
    (path R N j ω).2.2 ≤ k := by
  have hb := h.2.1
  have ha : active (path R N i ω) := Or.inr (by rw [hb.2]; omega)
  apply (counter_mono (R := R) (N := N) (ω := ω) (show i+1 ≤ j from hij)).trans
  rw [path,(width_next (path_width _ _ _ _) ha _ _).1,left,ite_eq_right hb.1,hb.2]
  exact le_rfl

theorem start_unique (hi : ω ∈ start R d N k w i) (hj : ω ∈ start R d N k w j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have hh := start_lt hi h
    rw [hj.2.1.2] at hh
    omega
  · exact h
  · have hh := start_lt hj h
    rw [hi.2.1.2] at hh
    omega

theorem disjoint_shards {S : ℕ → Set Tape}
    (h : ∀ j, S j ⊆ start R d N k w j) : Pairwise (Disjoint on S) :=
  fun i j hij => Set.disjoint_left.mpr fun _ hi hj => hij (start_unique (h i hi) (h j hj))

theorem trial_meas (R d : ℝ) (N k : ℕ) (w : ℕ → Bool)
    (hJ : MeasurableSet J) (m j : ℕ) :
    MeasurableSet (trial (start R d N k w j) R d N k j w J m) :=
  ((early_released R d N k (start_early R d N k w j)).1.inter
    (early_hit R N k hJ _).1).inter (MeasurableSet.iInter (measurable_matched R N w))

theorem window_meas (R d : ℝ) (N k : ℕ) (w : ℕ → Bool)
    (hJ : MeasurableSet J) (m : ℕ) :
    MeasurableSet (window R d N k w J m) :=
  MeasurableSet.iUnion (trial_meas R d N k w hJ m)

/-- Summation over the random boundary index. Only the right-hand
family needs disjointness. -/
theorem sum_compare (ν : Measure Tape) [IsProbabilityMeasure ν]
    {S T : ℕ → Set Tape} (hd : Pairwise (Disjoint on T))
    (hm : ∀ j, MeasurableSet (T j)) (ha : 0 ≤ a)
    (h : ∀ j, a * ν.real (S j) ≤ ν.real (T j)) :
    a * ν.real (⋃ j, S j) ≤ ν.real (⋃ j, T j) := by
  have h' (j : ℕ) : ENNReal.ofReal a * ν (S j) ≤ ν (T j) := by
    have H := ENNReal.ofReal_le_ofReal (h j)
    rw [ENNReal.ofReal_mul ha,measureReal_def,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top ν _),ENNReal.ofReal_toReal (measure_ne_top ν _)] at H
    exact H
  have H : ENNReal.ofReal a * ν (⋃ j, S j) ≤ ν (⋃ j, T j) := by
    rw [measure_iUnion hd hm]
    apply (mul_le_mul_of_nonneg_left (measure_iUnion_le S) (show 0 ≤ ENNReal.ofReal a from bot_le)).trans
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum h'
  have Hr := ENNReal.toReal_mono (measure_ne_top ν _) H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] at Hr
  exact Hr

theorem sum_compare_right (ν : Measure Tape) [IsProbabilityMeasure ν]
    {S T : ℕ → Set Tape} (hd : Pairwise (Disjoint on T))
    (hm : ∀ j, MeasurableSet (T j)) (hb : 0 ≤ b)
    (h : ∀ j, ν.real (S j) ≤ b * ν.real (T j)) :
    ν.real (⋃ j, S j) ≤ b * ν.real (⋃ j, T j) := by
  have h' (j : ℕ) : ν (S j) ≤ ENNReal.ofReal b * ν (T j) := by
    have H := ENNReal.ofReal_le_ofReal (h j)
    rw [ENNReal.ofReal_mul hb,measureReal_def,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top ν _),ENNReal.ofReal_toReal (measure_ne_top ν _)] at H
    exact H
  have H : ν (⋃ j, S j) ≤ ENNReal.ofReal b * ν (⋃ j, T j) := by
    rw [measure_iUnion hd hm,← ENNReal.tsum_mul_left]
    exact (measure_iUnion_le S).trans (ENNReal.tsum_le_tsum h')
  have Hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] at Hr
  exact Hr

end
end KiwiLean.P5a.Crossing.Dual.Launch