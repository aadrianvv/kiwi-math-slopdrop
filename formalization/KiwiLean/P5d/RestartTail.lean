import KiwiLean.P5d.FirstCrossing
import KiwiLean.P5d.CellMoment

/-! A stopping lemma for either cell counts or subsequence counts.
There is no stopping-time axiom: only deterministic cuts, each with
independent future displacements, are used. -/
namespace KiwiLean.P5d
open Finset MeasureTheory ProbabilityTheory
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {n : ℕ} {Z R : ℕ → Ω → ℕ}

def reaches (Z : ℕ → Ω → ℕ) (u i : ℕ) := {ω | u ≤ Z i ω}

/-- At cut i, Z i is the prefix count and R i is any bound for the
remaining count with a tail dominated by the full count. -/
structure Restart (μ : Measure Ω) (n : ℕ) (Z R : ℕ → Ω → ℕ) : Prop where
  start : ∀ ω, Z 0 ω = 0
  mono : ∀ i ≤ n, ∀ ω, Z i ω ≤ Z n ω
  step : ∀ i < n, ∀ ω, Z (i+1) ω ≤ Z i ω + 1
  measurable : ∀ i ≤ n, ∀ u, MeasurableSet (reaches Z u i)
  split : ∀ i ≤ n, ∀ ω, Z n ω ≤ Z i ω + R i ω
  fresh : ∀ i ≤ n, ∀ v, μ.real (reaches R v i) ≤ μ.real (reaches Z v n)
  independent : ∀ i ≤ n, ∀ u v, IndepSet (firstHit (reaches Z u) i) (reaches R v i) μ

theorem Restart.bound (h : Restart μ n Z R) (i : ℕ) (hi : i ≤ n) (ω : Ω) : Z i ω ≤ i := by
  induction i with
  | zero => rw [h.start]
  | succ i ih => exact (h.step i hi ω).trans (Nat.succ_le_succ (ih (Nat.le_of_succ_le hi)))

theorem Restart.hit_exact (h : Restart μ n Z R) {i u : ℕ} (hi : i ≤ n)
    {ω : Ω} (hω : ω ∈ firstHit (reaches Z u) i) : Z i ω = u := by
  have hh : u ≤ Z i ω := hω.1
  cases i with
  | zero => rw [h.start] at hh ⊢; omega
  | succ k =>
    have hn : ¬u ≤ Z k ω := fun hk ↦ hω.2 (Set.mem_iUnion₂.mpr
      ⟨k,mem_range.mpr (Nat.lt_succ_self _),hk⟩)
    have := h.step k hi ω
    omega

variable [IsProbabilityMeasure μ]

theorem Restart.reach_add (h : Restart μ n Z R) (u v : ℕ) :
    μ.real (reaches Z (u+v) n) ≤ μ.real (reaches Z u n) * μ.real (reaches Z v n) := by
  let A := firstHit (reaches Z u)
  let D (i : ℕ) := A i ∩ reaches R v i
  have hd : Set.PairwiseDisjoint (↑(range (n+1)) : Set ℕ) A :=
    fun _ _ _ _ hij ↦ firstHit_disjoint _ hij
  have hm (i : ℕ) (hi : i ∈ range (n+1)) : MeasurableSet (A i) :=
    firstHit_measurable (fun j hj ↦ h.measurable j
      (hj.trans (Nat.le_of_lt_succ (mem_range.mp hi))) u)
  have hc : reaches Z (u+v) n ⊆ ⋃ i ∈ range (n+1), D i := by
    intro ω hω
    have hh : u+v ≤ Z n ω := hω
    have he : ω ∈ ⋃ i ∈ range (n+1), A i :=
      firstHit_cover (reaches Z u) n ⟨n,le_rfl,show u ≤ Z n ω by omega⟩
    obtain ⟨i,hi,ha⟩ := Set.mem_iUnion₂.mp he
    have hin := Nat.le_of_lt_succ (mem_range.mp hi)
    have hexact := h.hit_exact hin ha
    have hsplit := h.split i hin ω
    exact Set.mem_iUnion₂.mpr ⟨i,hi,ha,show v ≤ R i ω by omega⟩
  have hs : (⋃ i ∈ range (n+1), A i) ⊆ reaches Z u n := by
    intro ω hω
    obtain ⟨i,hi,ha⟩ := Set.mem_iUnion₂.mp hω
    exact le_trans ha.1 (h.mono i (Nat.le_of_lt_succ (mem_range.mp hi)) ω)
  calc
    _ ≤ μ.real (⋃ i ∈ range (n+1), D i) := measureReal_mono hc (measure_ne_top _ _)
    _ ≤ ∑ i ∈ range (n+1), μ.real (D i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ range (n+1), μ.real (A i) * μ.real (reaches Z v n) := by
      refine sum_le_sum (fun i hi ↦ ?_)
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      have he : μ.real (D i) = μ.real (A i) * μ.real (reaches R v i) :=
        (congrArg ENNReal.toReal (h.independent i hin u v).measure_inter_eq_mul).trans
          ENNReal.toReal_mul
      exact he.le.trans (mul_le_mul_of_nonneg_left (h.fresh i hin v) measureReal_nonneg)
    _ ≤ _ := by
      rw [← sum_mul,← measureReal_biUnion_finset hd hm]
      exact mul_le_mul_of_nonneg_right (measureReal_mono hs (measure_ne_top _ _))
        measureReal_nonneg

theorem Restart.power_tail (h : Restart μ n Z R) (u j : ℕ) :
    μ.real (reaches Z (j*u) n) ≤ (μ.real (reaches Z u n))^j := by
  induction j with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ j ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (h.reach_add _ _).trans (mul_le_mul_of_nonneg_right ih measureReal_nonneg)

def countMean (μ : Measure Ω) (Z : Ω → ℕ) := ∫ ω, (Z ω:ℝ) ∂μ

def tailWidth (m : ℝ) := ⌊2*m⌋₊+1

theorem tailWidth_pos (m : ℝ) : 0 < tailWidth m := Nat.succ_pos _

theorem tailWidth_bound {m : ℝ} (hm : 1 ≤ m) : (tailWidth m:ℝ) ≤ 3*m := by
  unfold tailWidth
  push_cast
  linarith only [hm,Nat.floor_le (show 0 ≤ 2*m by linarith)]

theorem Restart.markov (h : Restart μ n Z R) (u : ℕ) :
    (u:ℝ) * μ.real (reaches Z u n) ≤ countMean μ (Z n) := by
  have hm := h.measurable n le_rfl u
  have hi : Integrable (fun ω ↦ (Z n ω:ℝ)) μ :=
    integrable_layers (φ := fun k ↦ (k:ℝ)) μ (h.bound n le_rfl)
      (h.measurable n le_rfl) (by simp)
  rw [mul_comm,← smul_eq_mul,← integral_indicator_const _ hm]
  apply integral_mono ((integrable_const _).indicator hm) hi
  intro ω
  by_cases hw : ω ∈ reaches Z u n
  · rw [Set.indicator_of_mem hw]
    exact Nat.cast_le.mpr hw
  · rw [Set.indicator_of_notMem hw]
    exact Nat.cast_nonneg _

theorem Restart.geometric (h : Restart μ n Z R) (j : ℕ) :
    μ.real (reaches Z (j * tailWidth (countMean μ (Z n))) n) ≤ (1/2:ℝ)^j := by
  let u := tailWidth (countMean μ (Z n))
  have hu : 2 * countMean μ (Z n) < (u:ℝ) := by
    unfold u tailWidth
    push_cast
    exact Nat.lt_floor_add_one _
  have hp : (0:ℝ) < u := Nat.cast_pos.mpr (tailWidth_pos _)
  have hb : μ.real (reaches Z u n) ≤ 1/2 := by
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [hu,h.markov u]
  exact (h.power_tail u j).trans (pow_le_pow_left₀ measureReal_nonneg hb j)

#print axioms Restart.reach_add
#print axioms Restart.geometric
end
end KiwiLean.P5d
