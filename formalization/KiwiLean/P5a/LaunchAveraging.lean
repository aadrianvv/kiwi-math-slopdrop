import KiwiLean.P5a.LaunchTrials

import Mathlib.Algebra.BigOperators.Intervals

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {T : ℕ} {ε δ c C K D : ℝ} {w : Fin N → Bool}

abbrev Sheet (R δ K D : ℝ) (N T : ℕ) :=
  ∀ w : Fin N → Bool, Row R δ K D N T w

def pooled (r : Sheet R δ K D N T) (k i : ℕ) :=
  ⋃ w : Fin N → Bool, (r w).trials k i

theorem pooled_meas (r : Sheet R δ K D N T) (k i : ℕ) :
    MeasurableSet (pooled r k i) :=
  MeasurableSet.iUnion (fun w => (r w).trial_measurable k i)

theorem pooled_sum (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R)
    (r : Sheet R δ K D N T) (k i : ℕ) :
    (source π).real (pooled r k i) =
      ∑ w : Fin N → Bool, (source π).real ((r w).trials k i) := by
  let S : Finset (Fin N → Bool) := Finset.univ
  let f (w) := (r w).trials k i
  have hd : Set.Pairwise (S : Set (Fin N → Bool))
      (fun u v => AEDisjoint (source π) (f u) (f v)) := by
    intro u _ v _ h
    change source π (f u ∩ f v) = 0
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [terminates hp hr N] with ω hw
    exact fun hh => h (sign_unique hr (stopping hw).1
      ((r u).trial_witness hh.1).2.1 ((r v).trial_witness hh.2).2.1)
  have he := measureReal_biUnion_finset₀ (s := S) (f := f) hd
    (fun w _ => ((r w).trial_measurable k i).nullMeasurableSet)
  simpa only [S,Finset.mem_univ,iUnion_true,pooled,f] using he

theorem pooled_pair (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (h : SafeOffers π ε δ K c C R)
    (r : Sheet R δ K D N (band ε R)) (k : ℕ) (hij : i < j) :
    (source π).real (pooled r k i ∩ pooled r k j) ≤
      C/√(band ε R) * (source π).real (pooled r k i) * lag i j := by
  let f (w) := (r w).trials k i ∩ (r w).trials k j
  have he : pooled r k i ∩ pooled r k j ≤ᵐ[source π] (⋃ w, f w) := by
    filter_upwards [terminates hp hr N] with ω hw
    intro hh
    obtain ⟨u,hu⟩ := mem_iUnion.mp hh.1
    obtain ⟨v,hv⟩ := mem_iUnion.mp hh.2
    have hu' := ((r u).trial_witness hu).2.1
    have hv' := ((r v).trial_witness hv).2.1
    have huv := sign_unique hr (stopping hw).1 hu' hv'
    subst v
    exact mem_iUnion.mpr ⟨u,hu,hv⟩
  have h₀ : (source π).real (pooled r k i ∩ pooled r k j) ≤ (source π).real (⋃ w, f w) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae he)
  rw [pooled_sum hp hr,Finset.mul_sum,Finset.sum_mul]
  refine h₀.trans ((measureReal_iUnion_fintype_le f).trans (Finset.sum_le_sum fun w _ => ?_))
  by_cases hk : k ∈ (r w).S
  · exact ((r w).local_bounds hp hr hc hC h hk).2.2 i j hij
  · simp [f,Row.trials,hk]

theorem row_bounds (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (h : SafeOffers π ε δ K c C R) (r : Row R δ K D N (band ε R) w) :
    let V := ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (band ε R),
      (source π).real (r.trials k i)
    c/2 * (r.S.card * (1/2:ℝ)^N) ≤ V ∧ V ≤ C * (r.S.card * (1/2:ℝ)^N) := by
  let U (k : ℕ) := ∑ i ∈ Finset.range (band ε R), (source π).real (r.trials k i)
  have he : ∑ k ∈ Finset.range N, U k = ∑ k ∈ r.S, U k := by
    refine (Finset.sum_subset (fun k hk => Finset.mem_range.mpr (r.edge k hk).1) ?_).symm
    intro k _ hk
    simp [U,Row.trials,hk]
  change _ ≤ ∑ k ∈ Finset.range N, U k ∧ (∑ k ∈ Finset.range N, U k) ≤ _
  rw [he]
  have hs (x : ℝ) : x * (r.S.card * (1/2:ℝ)^N) = ∑ _ ∈ r.S, x * (1/2:ℝ)^N := by
    rw [Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hs,hs]
  exact ⟨Finset.sum_le_sum (fun _ hk => (r.local_bounds hp hr hc hC h hk).1),
    Finset.sum_le_sum (fun _ hk => (r.local_bounds hp hr hc hC h hk).2.1)⟩

theorem pooled_bounds (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (h : SafeOffers π ε δ K c C R) (r : Sheet R δ K D N (band ε R)) :
    let V := ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (band ε R),
      (source π).real (pooled r (N-1-k) i)
    c/2 * (∑ w, (r w).S.card * (1/2:ℝ)^N) ≤ V ∧ V ≤ C * D := by
  let U (w : Fin N → Bool) (k : ℕ) :=
    ∑ i ∈ Finset.range (band ε R), (source π).real ((r w).trials k i)
  have he : (∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (band ε R),
      (source π).real (pooled r (N-1-k) i)) =
      ∑ w, ∑ k ∈ Finset.range N, U w k := by
    rw [Finset.sum_range_reflect (fun k => ∑ i ∈ Finset.range (band ε R),
      (source π).real (pooled r k i)) N]
    simp_rw [pooled_sum hp hr]
    simp_rw [Finset.sum_comm (s := Finset.range (band ε R))
      (t := (Finset.univ : Finset (Fin N → Bool)))]
    exact Finset.sum_comm
  dsimp only
  rw [he,Finset.mul_sum]
  have ht : (∑ w : Fin N → Bool, (1/2:ℝ)^N) = 1 := by simp [one_div]
  refine ⟨Finset.sum_le_sum fun w _ => (row_bounds hp hr hc hC h (r w)).1,?_⟩
  refine (Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    (row_bounds hp hr hc hC h (r w)).2).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact (Finset.sum_le_sum (s := Finset.univ) fun w _ =>
    mul_le_mul_of_nonneg_right (r w).size (show (0:ℝ) ≤ (1/2:ℝ)^N by positivity)).trans_eq
      (by rw [← Finset.mul_sum,ht,mul_one])

end
end KiwiLean.P5a.Crossing.Dual.Launch