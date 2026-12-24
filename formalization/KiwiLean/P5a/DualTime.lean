import KiwiLean.P5a.DualCount
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! First exit and the linear expected clock bound. -/
namespace KiwiLean.P5a.Crossing.Dual
open MeasureTheory ProbabilityTheory Filter Finset
noncomputable section

open Classical in
def time (R : ℝ) (N : ℕ) (ω : Tape) :=
  if h : ∃ n, ¬ active (path R N n ω) then Nat.find h else 0

variable {R : ℝ} {N n : ℕ} {ω : Tape} {π : Measure Proposal} [IsProbabilityMeasure π]

theorem frozen (h : ¬ active (path R N n ω)) {i : ℕ} (hi : n ≤ i) :
    path R N i ω = path R N n ω := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i _ ih => rw [path,ih,evolve,ite_eq_right h]

theorem stopping (h : ∃ n, ¬ active (path R N n ω)) :
    ¬ active (path R N (time R N ω) ω) ∧
    ∀ i, ω ∈ pending R N i ↔ i < time R N ω := by
  classical
  rw [time,dite_eq_left h]
  refine ⟨Nat.find_spec h,fun i ↦ ⟨fun hi ↦ ?_,fun hi ↦ not_not.mp (Nat.find_min h hi)⟩⟩
  by_contra! hle
  exact Nat.find_spec h (by rwa [← frozen (Nat.find_spec h) hle])

theorem time_ae (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) (N : ℕ) :
    ∀ᵐ ω ∂source π, (time R N ω : ℝ) =
      ∑' i : ℕ, (pending R N i).indicator (fun _ ↦ (1:ℝ)) ω := by
  filter_upwards [terminates hp hr N] with ω hw
  have hh := (stopping hw).2
  rw [tsum_eq_sum (s := range (time R N ω))]
  · have he (i : ℕ) (hi : i ∈ range (time R N ω)) :
        (pending R N i).indicator (fun _ ↦ (1:ℝ)) ω = 1 :=
      Set.indicator_of_mem ((hh i).mpr (mem_range.mp hi)) _
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,mul_one]
  · intro i hi
    exact Set.indicator_of_notMem (mt (hh i).mp (mt mem_range.mpr hi)) _

theorem clock (hp : ∀ᵐ p ∂π, live p) (hr : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, Integrable (fun ω ↦ (time R N ω : ℝ)) (source π) ∧
      (∫ ω, (time R N ω : ℝ) ∂source π) ≤ C * ((N:ℝ) + 1) := by
  obtain ⟨C,hC,h⟩ := duration_linear hp hr
  refine ⟨C,hC,fun N ↦ ?_⟩
  let F (i : ℕ) := (pending R N i).indicator (fun _ ↦ (1:ℝ))
  have hi (i) : Integrable (F i) (source π) :=
    (integrable_const _).indicator (measurable_active (path_meas R N i))
  have he (i) : (∫ ω, F i ω ∂source π) = (source π).real (pending R N i) :=
    integral_indicator_one (measurable_active (path_meas R N i))
  have hn (i) : 0 ≤ (source π).real (pending R N i) := measureReal_nonneg
  have hsum := summable_of_sum_range_le hn (h N)
  have hs : Summable (fun i ↦ ∫ ω, ‖F i ω‖ ∂source π) := by
    refine hsum.congr (fun i ↦ ?_)
    rw [← he i]
    apply integral_congr_ae
    filter_upwards with ω
    exact (Real.norm_of_nonneg (by
      by_cases hw : ω ∈ pending R N i <;> simp [F,hw] : 0 ≤ F i ω)).symm
  have eq : (∫ ω, (time R N ω : ℝ) ∂source π) =
      ∑' i : ℕ, (source π).real (pending R N i) :=
    (integral_congr_ae (time_ae hp hr N)).trans
      ((integral_tsum_of_summable_integral_norm hi hs).symm.trans (tsum_congr he))
  refine ⟨?_,eq.le.trans (Real.tsum_le_of_sum_range_le hn (h N))⟩
  by_cases hN : N = 0
  · have htt : (fun ω ↦ (time R N ω : ℝ)) = fun _ ↦ (0:ℝ) := by
      funext ω
      have hh : ¬ active (path R N 0 ω) := by simp [path,initial,active,live,hN]
      have h₀ := (stopping (R := R) (N := N) (ω := ω) ⟨0,hh⟩).2 0
      rw [Nat.eq_zero_of_not_pos (mt h₀.mpr hh),Nat.cast_zero]
    rw [htt]
    exact integrable_const _
  have h₀ : pending R N 0 = Set.univ := Set.eq_univ_of_forall (fun _ ↦ Or.inr
    (show 0 < N from Nat.pos_of_ne_zero hN))
  have hpos := hsum.le_tsum 0 (fun i _ ↦ hn i)
  rw [h₀,probReal_univ,← eq] at hpos
  by_contra hneg
  rw [integral_undef hneg] at hpos
  norm_num at hpos

#print axioms clock
end
end KiwiLean.P5a.Crossing.Dual
