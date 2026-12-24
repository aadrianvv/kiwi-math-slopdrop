import KiwiLean.P5a.LatticeWindow
import KiwiLean.P5a.DualFinite
import Mathlib.Algebra.BigOperators.Intervals

/-! Pool the one-hit events over skeleton words. There is only one
trial event at each selected level-crossing, with no delay index in
the resulting scheme. -/
namespace KiwiLean.P5a.Crossing.Dual.LatticeHit
open MeasureTheory Set Local Launch
noncomputable section

abbrev Table (N : ℕ) := (Fin N → Bool) → Finset ℕ

variable {N k : ℕ} {R h D γ : ℝ} {w : Fin N → Bool}
  {π : Measure Proposal} [IsProbabilityMeasure π]

def rowHit (R h : ℝ) (r : Table N) (w : Fin N → Bool) (k : ℕ) : Set Tape :=
  if k ∈ r w then winner R h N k (expand w) else ∅

def pool (R h : ℝ) (r : Table N) (k : ℕ) : Set Tape :=
  ⋃ w, rowHit R h r w k

theorem rowHit_meas (R h : ℝ) (r : Table N) (w : Fin N → Bool) (k : ℕ) :
    MeasurableSet (rowHit R h r w k) := by
  unfold rowHit
  split
  · exact winner_meas _ _ _ _ _
  · exact MeasurableSet.empty

theorem pool_meas (R h : ℝ) (r : Table N) (k : ℕ) :
    MeasurableSet (pool R h r k) :=
  MeasurableSet.iUnion fun w ↦ rowHit_meas R h r w k

theorem rowHit_data {r : Table N} {ω : Tape} (hw : ω ∈ rowHit R h r w k) :
    k ∈ r w ∧ ω ∈ signEvent R w ∧ ∃ i, ω ∈ hit R N k (Ico 0 h) i := by
  unfold rowHit at hw
  split at hw
  next hk => exact ⟨hk,winner_data hw⟩
  · exact (Set.notMem_empty ω hw).elim

theorem pool_sum (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (r : Table N) (h : ℝ) (k : ℕ) :
    (source π).real (pool R h r k) =
      ∑ w : Fin N → Bool, (source π).real (rowHit R h r w k) := by
  let S : Finset (Fin N → Bool) := Finset.univ
  let f (w) := rowHit R h r w k
  have hd : Set.Pairwise (S : Set (Fin N → Bool))
      (fun u v ↦ AEDisjoint (source π) (f u) (f v)) := by
    intro u _ v _ hne
    change source π (f u ∩ f v) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [terminates hp hr N] with ω hw
    exact fun hh ↦ hne (sign_unique hr (stopping hw).1
      (rowHit_data hh.1).2.1 (rowHit_data hh.2).2.1)
  have he := measureReal_biUnion_finset₀ (s := S) (f := f) hd
    (fun w _ ↦ (rowHit_meas R h r w k).nullMeasurableSet)
  simpa only [S,Finset.mem_univ,iUnion_true,pool,f] using he

theorem row_cost (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (r : Table N) (w : Fin N → Bool)
    (hedge : ∀ k ∈ r w, k < N ∧
      γ * (1/2:ℝ)^N ≤ (source π).real (winner R h N k (expand w))) :
    let V := ∑ k ∈ Finset.range N, (source π).real (rowHit R h r w k)
    γ * ((r w).card * (1/2:ℝ)^N) ≤ V ∧ V ≤ (r w).card * (1/2:ℝ)^N := by
  dsimp only
  have hs : r w ⊆ Finset.range N := fun k hk ↦ Finset.mem_range.mpr (hedge k hk).1
  have he (k : ℕ) (_ : k ∈ Finset.range N) (hk : k ∉ r w) :
      (source π).real (rowHit R h r w k) = 0 := by simp [rowHit,hk]
  rw [← Finset.sum_subset hs he]
  have h₁ : γ * ((r w).card * (1/2:ℝ)^N) = ∑ _ ∈ r w, γ * (1/2:ℝ)^N := by
    rw [Finset.sum_const,nsmul_eq_mul]; ring
  have h₂ : (r w).card * (1/2:ℝ)^N = ∑ _ ∈ r w, (1/2:ℝ)^N := by
    rw [Finset.sum_const,nsmul_eq_mul]
  constructor
  · rw [h₁]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [rowHit,ite_eq_left hk]
      exact (hedge k hk).2
  · rw [h₂]
    exact Finset.sum_le_sum fun k _ ↦
      (measureReal_mono (fun _ hw ↦ (rowHit_data hw).2.1)).trans_eq
        (word_probability hp hr N (expand w))

theorem pool_bounds (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (r : Table N)
    (hsize : ∀ w, ((r w).card:ℝ) ≤ D)
    (hedge : ∀ w, ∀ k ∈ r w, k < N ∧
      γ * (1/2:ℝ)^N ≤ (source π).real (winner R h N k (expand w))) :
    let V := ∑ i ∈ Finset.range N, (source π).real (pool R h r (N-1-i))
    γ * (∑ w, (r w).card * (1/2:ℝ)^N) ≤ V ∧ V ≤ D := by
  have he : (∑ i ∈ Finset.range N, (source π).real (pool R h r (N-1-i))) =
      ∑ w, ∑ k ∈ Finset.range N, (source π).real (rowHit R h r w k) := by
    rw [Finset.sum_range_reflect (fun k ↦ (source π).real (pool R h r k)) N]
    simp_rw [pool_sum hp hr]
    exact Finset.sum_comm
  dsimp only
  rw [he,Finset.mul_sum]
  have ht : (∑ _ : Fin N → Bool, (1/2:ℝ)^N) = 1 := by simp [one_div]
  refine ⟨Finset.sum_le_sum (fun w _ ↦ (row_cost hp hr r w (hedge w)).1),?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun w _ ↦
    (row_cost hp hr r w (hedge w)).2).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) fun w _ ↦
    mul_le_mul_of_nonneg_right (hsize w) (show (0:ℝ) ≤ (1/2:ℝ)^N by positivity)).trans_eq
      (by rw [← Finset.mul_sum,ht,mul_one])

#print axioms pool_bounds
end
end KiwiLean.P5a.Crossing.Dual.LatticeHit
