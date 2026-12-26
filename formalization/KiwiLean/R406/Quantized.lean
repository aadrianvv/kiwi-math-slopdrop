import KiwiLean.R406.Phase
import KiwiLean.R406.Staircase

/-! Exact phase quantization yields the nearest-integer rule, including
crossings, without making any spacing assumptions on the positive zeros. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

structure Quantized (E : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < E i
  strict : StrictMono E
  sum : Summable (fun n => (E n)⁻¹)
  target : ∀ n, HasSum (fun j => phase (E n / E j)) ((2*(n:ℝ)+1)*π)

def count (E : ℕ → ℝ) (s : ℝ) := ∑' i, if E i ≤ exp s then (1:ℝ) else 0

def phaseIndex (E : ℕ → ℝ) (s : ℝ) := (∑' i, phase (exp s / E i)) / (2*π)

namespace Quantized
variable {E : ℕ → ℝ} (p : Quantized E)
include p

theorem next_zero (s : ℝ) : ∃ n : ℕ, ∀ i : ℕ, E i ≤ exp s ↔ i < n := by
  have B : ∃ i : ℕ, exp s < E i := by
    obtain ⟨i,hi⟩ := (p.sum.tendsto_atTop_zero.eventually
      (gt_mem_nhds (inv_pos.mpr (exp_pos s)))).exists
    exact ⟨i,(inv_lt_inv₀ (p.pos i) (exp_pos s)).mp hi⟩
  refine ⟨Nat.find B,fun i => ?_⟩
  rw [←not_lt,←not_le (a := Nat.find B)]
  exact not_congr ⟨Nat.find_min' B,fun h => (Nat.find_spec B).trans_le (p.strict.monotone h)⟩

omit p in
theorem count_of_cut {s : ℝ} {m : ℕ} (h : ∀ i, E i ≤ exp s ↔ i < m) :
    HasSum (fun i => if E i ≤ exp s then (1:ℝ) else 0) m := by
  have H : HasSum (fun i => if E i ≤ exp s then (1:ℝ) else 0)
      (∑ i ∈ Finset.range m, if E i ≤ exp s then (1:ℝ) else 0) :=
    hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [ite_eq_right (mt (h i).mp (mt Finset.mem_range.mpr hi))]
  convert H using 1
  rw [Finset.sum_congr (s₂ := Finset.range m) (g := fun _ => (1:ℝ)) rfl
    (fun i hi => ite_eq_left ((h i).mpr (Finset.mem_range.mp hi)))]
  simp

theorem count_summable (s : ℝ) :
    Summable (fun i => if E i ≤ exp s then (1:ℝ) else 0) := by
  obtain ⟨m,h⟩ := p.next_zero s
  exact (count_of_cut h).summable

theorem count_mono : Monotone (count E) := by
  intro s t st
  apply Summable.tsum_le_tsum _ (p.count_summable s) (p.count_summable t)
  intro i
  split_ifs with h g
  · exact le_rfl
  · exact (g (h.trans (exp_le_exp.mpr st))).elim
  · exact zero_le_one
  exact le_rfl

theorem count_zero (n : ℕ) : count E (log (E n)) = n + 1 := by
  have h (i : ℕ) : E i ≤ exp (log (E n)) ↔ i < n+1 := by
    rw [exp_log (p.pos n),p.strict.le_iff_le,Nat.lt_succ_iff]
  simpa only [count,Nat.cast_add,Nat.cast_one] using (count_of_cut h).tsum_eq

theorem index_pos (s : ℝ) : 0 < phaseIndex E s := by
  apply div_pos _ (by positivity)
  have f (i : ℕ) : 0 < phase (exp s / E i) :=
    phase_zero.symm.trans_lt (strictMono_phase (div_pos (exp_pos _) (p.pos _)))
  exact (phase_summable p.pos p.sum (exp s)).tsum_pos (fun i => (f i).le) 0 (f 0)

theorem index_mono : Monotone (phaseIndex E) := by
  intro s t st
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Summable.tsum_le_tsum _ (phase_summable p.pos p.sum _)
    (phase_summable p.pos p.sum _)
  exact fun i => strictMono_phase.monotone
    (div_le_div_of_nonneg_right (exp_le_exp.mpr st) (p.pos i).le)

theorem index_zero (n : ℕ) : phaseIndex E (log (E n)) = n + 1/2 := by
  simp only [phaseIndex,exp_log (p.pos n),(p.target n).tsum_eq]
  field_simp

theorem error (s : ℝ) : |count E s - phaseIndex E s| ≤ 1/2 := by
  obtain ⟨m,h⟩ := p.next_zero s
  have H : s ≤ log (E m) := (le_log_iff_exp_le (p.pos m)).mpr
    (le_of_not_ge (mt (h m).mp (lt_irrefl _)))
  have B := p.index_mono H
  rw [p.index_zero] at B
  rw [count,(count_of_cut h).tsum_eq]
  refine abs_le.mpr ⟨by linarith,?_⟩
  cases m with
  | zero => norm_num; linarith [p.index_pos s]
  | succ n =>
    have L := p.index_mono ((log_le_iff_le_exp (p.pos n)).mpr ((h n).mpr (Nat.lt_succ_self _)))
    rw [p.index_zero] at L
    push_cast
    linarith

end Quantized
end KiwiLean.R406
