module

public import KiwiLean.Wave44_5Support.Wave44_5Density
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

open scoped BigOperators Topology
namespace KiwiLean.Wave44_5

/-- The empty word is excluded from the source generating function. -/
noncomputable def coefficient (q n : ℕ) : ℂ :=
  if n = 0 then 0 else unborderedCount q n

noncomputable def wordSeries (q : ℕ) (z : ℂ) : ℂ :=
  ∑' n, coefficient q n * z^n

noncomputable def evenCorrection (q : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  if n%2 = 0 then coefficient q (n/2) * z^n else 0

theorem norm_coefficient_le (q n : ℕ) : ‖coefficient q n‖ ≤ (q:ℝ)^n := by
  by_cases hn : n=0
  · subst n
    simp [coefficient]
  · have H : (unborderedCount q n : ℝ) ≤ (q:ℝ)^n := by exact_mod_cast count_le_all q n
    simpa [coefficient,hn] using H

theorem norm_evenCorrection_le (q : ℕ) (hq : 1 ≤ q) (z : ℂ) (n : ℕ) :
    ‖evenCorrection q z n‖ ≤ ((q:ℝ)*‖z‖)^n := by
  unfold evenCorrection
  split
  · rw [norm_mul,norm_pow,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    exact (norm_coefficient_le q (n/2)).trans (pow_le_pow_right₀ hq' (by omega))
  · simp
    positivity

theorem wordSeries_summable (q : ℕ) (z : ℂ) (hz : (q:ℝ)*‖z‖ < 1) :
    Summable fun n => coefficient q n * z^n := by
  let G (n : ℕ) := ((q:ℝ)*‖z‖)^n
  have hG : Summable G := summable_geometric_of_lt_one (by positivity) hz
  exact hG.of_norm_bounded (fun n => by
    rw [norm_mul,norm_pow]
    change _ ≤ ((q:ℝ)*‖z‖)^n
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (norm_coefficient_le q n) (by positivity))

theorem correction_tsum (q : ℕ) (hq : 1 ≤ q) (z : ℂ) (hz : (q:ℝ)*‖z‖ < 1) :
    (∑' n, evenCorrection q z n) = wordSeries q (z^2) := by
  have hG : Summable (fun n : ℕ => ((q:ℝ)*‖z‖)^n) := summable_geometric_of_lt_one (by positivity) hz
  have hE := hG.of_norm_bounded (norm_evenCorrection_le q hq z)
  have he : Function.Injective (fun n : ℕ => 2*n) := by intro i j h; change 2*i = 2*j at h; omega
  have ho : Function.Injective (fun n : ℕ => 2*n+1) := by intro i j h; change 2*i+1 = 2*j+1 at h; omega
  have hS := tsum_even_add_odd (hE.comp_injective he) (hE.comp_injective ho)
  have HE (n : ℕ) : evenCorrection q z (2*n) = coefficient q n * (z^2)^n := by
    unfold evenCorrection
    rw [show (2*n)%2=0 by omega,ite_eq_left rfl,show (2*n)/2=n by omega,pow_mul]
  have HO (n : ℕ) : evenCorrection q z (2*n+1) = 0 := by
    simp [evenCorrection, show (2*n+1)%2=1 by omega]
  simp only [HE,HO,tsum_zero,add_zero] at hS
  exact hS.symm

theorem coefficient_source_recurrence (q n : ℕ) :
    coefficient q (n+1) + (if (n+1)%2=0 then coefficient q ((n+1)/2) else 0) =
      (q:ℂ)*coefficient q n + (if n=0 then (q:ℂ) else 0) := by
  cases n with
  | zero => simp [coefficient,count_one]
  | succ n =>
    have H := word_count_recurrence q (n+1)
    have h : (n+1+1)/2 ≠ 0 := by omega
    by_cases hEven : (n+1+1)%2=0
    · simp [coefficient,hEven,h]
      simp only [ite_eq_left hEven] at H
      exact_mod_cast H
    · simp [coefficient,hEven]
      simp only [ite_eq_right hEven,add_zero] at H
      exact_mod_cast H

/-- The original functional equation, on its actual convergence disk. -/
theorem wordSeries_functional (q : ℕ) (hq : 1 ≤ q) (z : ℂ)
    (hz : (q:ℝ)*‖z‖ < 1) :
    (1-(q:ℂ)*z)*wordSeries q z = (q:ℂ)*z - wordSeries q (z^2) := by
  let F (i : ℕ) := coefficient q i * z^i
  let E := evenCorrection q z
  have hF : Summable F := wordSeries_summable q z hz
  have hE : Summable E :=
    (summable_geometric_of_lt_one (r := (q:ℝ)*‖z‖) (by positivity) hz)
      |>.of_norm_bounded (norm_evenCorrection_le q hq z)
  have hS : ∀ i : ℕ, F (i+1)+E (i+1) =
      (q:ℂ)*z*F i + (if i=0 then (q:ℂ)*z else 0) := by
    intro i
    have H := congrArg (· * z^(i+1)) (coefficient_source_recurrence q i)
    simp only [add_mul] at H
    by_cases h : i=0
    · subst i
      simp [F,E,evenCorrection,coefficient,count_one]
    · dsimp [E,F,evenCorrection]
      rw [ite_eq_right h]
      rw [ite_eq_right h,zero_mul,add_zero] at H
      by_cases he : (i+1)%2=0
      · rw [ite_eq_left he]
        rw [ite_eq_left he] at H
        convert H using 1
        rw [pow_succ]
        ring
      · rw [ite_eq_right he]
        rw [ite_eq_right he,zero_mul] at H
        convert H using 1
        rw [pow_succ]
        ring
  have hf0 : F 0 = 0 := by simp [F,coefficient]
  have he0 : E 0 = 0 := by simp [E,evenCorrection,coefficient]
  have hFt : (∑' i : ℕ, F (i+1)) = wordSeries q z := by
    rw [wordSeries,hF.tsum_eq_zero_add,hf0,zero_add]
  have hEt : (∑' i : ℕ, E (i+1)) = wordSeries q (z^2) := by
    rw [← correction_tsum q hq z hz]
    change _ = ∑' i, E i
    rw [hE.tsum_eq_zero_add,he0,zero_add]
  have H : (∑' i : ℕ, (F (i+1)+E (i+1))) = (∑' i : ℕ, ((q:ℂ)*z*F i + (if i=0 then (q:ℂ)*z else 0))) := tsum_congr hS
  have hF1 : Summable (fun i : ℕ => F (i+1)) := (summable_nat_add_iff 1).2 hF
  have hE1 : Summable (fun i : ℕ => E (i+1)) := (summable_nat_add_iff 1).2 hE
  have hsingle : HasSum (fun i : ℕ => if i=0 then (q:ℂ)*z else 0) ((q:ℂ)*z) :=
    hasSum_ite_eq 0 _
  rw [hF1.tsum_add hE1,hFt,hEt,(hF.mul_left _).tsum_add hsingle.summable,
    hF.tsum_mul_left,hsingle.tsum_eq] at H
  change _ = (q:ℂ)*z*wordSeries q z+(q:ℂ)*z at H
  linear_combination H

#print axioms wordSeries_functional
end KiwiLean.Wave44_5
