import KiwiLean.P5a.LaunchRows
import KiwiLean.P5a.LaunchBand
import KiwiLean.P5a.LaunchControl
import KiwiLean.P5a.CrossingHits

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {T : ℕ} {ε δ c C K D : ℝ} {w : Fin N → Bool}

def Row.binSet (r : Row R δ K D N T w) (k : ℕ) :=
  Icc (r.a k) (r.a k + 1/√T)

/-- Slots retain only the word to which they belong. -/
def Row.trials (r : Row R δ K D N T w) (k i : ℕ) :=
  if k ∈ r.S then window R (δ*R) N k (expand w) (r.binSet k) (delay T i) else ∅

theorem Row.trial_measurable (r : Row R δ K D N T w) (k i : ℕ) :
    MeasurableSet (r.trials k i) := by
  rw [trials]
  split
  · exact window_meas _ _ _ _ _ measurableSet_Icc _
  · exact MeasurableSet.empty

theorem Row.trial_witness (r : Row R δ K D N T w) (hh : ω ∈ r.trials k i) :
    k ∈ r.S ∧ ω ∈ signEvent R w ∧ ∃ j, ω ∈ hit R N k (r.binSet k) j := by
  rw [trials] at hh
  split at hh
  next h =>
    obtain ⟨j,hj⟩ := mem_iUnion.mp hh
    exact ⟨h,hj.2,_,hj.1.2⟩
  next => exact (notMem_empty _ hh).elim

/-- The extra factor 1/2 is the uniform safety margin. -/
def SafeOffers (π : Measure Proposal) [IsProbabilityMeasure π] (ε δ K c C R : ℝ) :=
  Offers π ε δ c C R ∧
  ∀ N k : ℕ, k < N → ∀ w : ℕ → Bool, controlled R (δ*R) K N k w →
    (1/2:ℝ)^(N+1) ≤ (source π).real (selected R (δ*R) N k w)

theorem Row.local_bounds (r : Row R δ K D N (band ε R) w)
    (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (h : SafeOffers π ε δ K c C R) (hk : k ∈ r.S) :
    let T := band ε R
    let P (i : ℕ) := (source π).real (r.trials k i)
    ((c/2)*(1/2:ℝ)^N ≤ ∑ i ∈ Finset.range T, P i) ∧
    ((∑ i ∈ Finset.range T, P i) ≤ C*(1/2:ℝ)^N) ∧
    ∀ i j : ℕ, i < j →
      (source π).real (r.trials k i ∩ r.trials k j) ≤ C/√T * P i * lag i j := by
  let T := band ε R
  let p := (source π).real (selected R (δ*R) N k (expand w))
  have ht : 0 < T := h.1.1
  have hs : 0 < (√T:ℝ) := by positivity
  obtain ⟨hk',hu,hco⟩ := r.edge k hk
  obtain ⟨ha,hb⟩ := r.bin k hk
  have hl : (1/2:ℝ)^(N+1) ≤ p := h.2 N k hk' (expand w) hco
  have hu' : p ≤ (1/2:ℝ)^N := by
    rw [← word_probability hp hr N (expand w)]
    exact measureReal_mono (iUnion_subset fun _ => inter_subset_right)
  have he := h.1.2 N k (expand w) hu _ _ ha
    (lt_add_of_pos_right _ (one_div_pos.mpr hs)) hb _ measurableSet_Icc Ioo_subset_Icc_self
    Subset.rfl
  dsimp only
  simp only [trials,ite_eq_left hk,binSet]
  simp only [add_sub_cancel_left] at he
  have hscale (x : ℝ) : (T:ℝ) * (x * (1/√T/√T) * p) = x*p := by
    rw [div_div,← sq,Real.sq_sqrt (Nat.cast_nonneg T)]
    field_simp
  refine ⟨?_,?_,?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum (s := Finset.range T)
      (fun i hi => (he.1 i (Finset.mem_range.mp hi)).1))
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hscale]
    rw [pow_succ] at hl
    linarith only [mul_le_mul_of_nonneg_left hl hc.le]
  · refine (Finset.sum_le_sum (s := Finset.range T)
      (fun i hi => (he.1 i (Finset.mem_range.mp hi)).2)).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,hscale]
    exact mul_le_mul_of_nonneg_left hu' hC.le
  · intro i j hij
    exact (he.2 i j hij).trans_eq (by unfold lag; ring)

end
end KiwiLean.P5a.Crossing.Dual.Launch