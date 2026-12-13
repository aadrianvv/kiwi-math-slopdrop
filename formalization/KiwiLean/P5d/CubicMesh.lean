import Mathlib

/-! Cubic branching scales. The coarse comparison uses 3i² levels and
independent amplification uses only 3i+1 more. The cumulative partition
therefore has exactly 2^(i³) cells. -/
namespace KiwiLean.P5d.Tree
open Filter MeasureTheory
open scoped Topology
noncomputable section

def scale (i : ℕ) := 3*i^2
def trials (i : ℕ) := 2^(3*i+1)
def stages (i : ℕ) := trials i * 2^(scale i)
def mesh (i : ℕ) := 2^(i^3)

theorem trials_pos (i : ℕ) : 0 < trials i := by unfold trials; positivity
theorem stages_pos (i : ℕ) : 0 < stages i := by unfold stages trials; positivity
theorem mesh_pos (i : ℕ) : 0 < mesh i := by unfold mesh; positivity

theorem mesh_step (i : ℕ) : mesh (i+1) = mesh i * stages i := by
  unfold mesh stages scale trials
  rw [← pow_add,← pow_add]
  congr 1
  ring

theorem scale_top : Tendsto scale atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro i
  change i ≤ 3*i^2
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · decide
  · exact (le_self_pow₀ hi (by decide : (2:ℕ) ≠ 0)).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem mesh_top (L : ℕ) :
    Tendsto (fun n : ℕ ↦ 1/(mesh (L+n):ℝ)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ ↦ (L+n)^3) atTop atTop := by
    refine tendsto_atTop_mono (f := id) ?_ tendsto_id
    intro n
    change n ≤ (L+n)^3
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact Nat.zero_le _
    · exact (Nat.le_add_left _ _).trans (le_self_pow₀ (by omega) (by decide : (3:ℕ) ≠ 0))
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)).comp hh
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ht)

private theorem linear_power {i : ℕ} (hi : 4 ≤ i) : 3*i ≤ 2^i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    omega

theorem trial_bound {i : ℕ} (hi : 4 ≤ i) :
    (mesh i:ℝ)*(15/16:ℝ)^(trials i) ≤ (1/2:ℝ)^i := by
  have hw : 16*(i^3+i) ≤ trials i := by
    have hu : i ≤ i^3 := le_self_pow₀ (by omega) (by decide : (3:ℕ) ≠ 0)
    calc
      _ ≤ 2*(3*i)^3 := by nlinarith only [hu]
      _ ≤ 2*(2^i)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linear_power hi) 3)
      _ = _ := by
        unfold trials
        rw [Nat.mul_comm 3 i,pow_add,pow_mul,pow_one,Nat.mul_comm 2]
  have hv : (15/16:ℝ)^(trials i) ≤ (1/2:ℝ)^(i^3+i) := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 15/16) (by norm_num) hw).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (mesh i))).trans_eq ?_
  unfold mesh
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem ae_amplify {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω}
    (h : ∀ᶠ i in atTop, μ.real (E i) ≤ (mesh i:ℝ)*(15/16:ℝ)^(trials i)) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ E n := by
  have hs : Summable (fun n ↦ μ.real (E n)) := by
    apply (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h,eventually_ge_atTop 4] with i hi hi'
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact hi.trans (trial_bound hi')
  have ht := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hs
  simp only [ofReal_measureReal (measure_ne_top μ _)] at ht
  apply ae_eventually_notMem
  rw [← ht]
  exact ENNReal.ofReal_ne_top

#print axioms mesh_step
#print axioms ae_amplify
end
end KiwiLean.P5d.Tree
