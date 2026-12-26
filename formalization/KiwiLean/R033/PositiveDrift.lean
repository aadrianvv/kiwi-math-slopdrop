import KiwiLean.R033.FourCharts
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Module

/-! Positive-drift coefficients on the positive real axis. The Abel formula
turns the two positive charts into partial-sum tests, and an unconditional
strong-law estimate shows that one fixed buffer prevents downward excursions
with arbitrarily high probability, uniformly over the time horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Finset MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory Topology
def pref (u:ℕ→ℝ) (k:ℕ):ℝ:=∑i∈range k,u i

theorem positive_abel (n:ℕ) (u:ℕ→ℝ) (x:ℝ):
    (kac (n+1) u).eval x=x^n*pref u (n+1)+(1-x)*∑i∈range n,x^i*pref u (i+1):=by
  induction n with
  | zero=>simp [kac_eval,pref]
  | succ k h=>
    rw [kac_eval,Finset.sum_range_succ]
    rw [←kac_eval, h,Finset.sum_range_succ,show pref u (k+1+1)=pref u (k+1)+u (k+1) by exact Finset.sum_range_succ u (k+1),pow_succ]
    ring

theorem positive_unit_of_prefix (n:ℕ) (u:ℕ→ℝ) (H:∀j,j≤n→0<pref u (j+1))
    (x:ℝ) (x0:0≤x) (x1:x≤1):0<(kac (n+1) u).eval x:=by
  by_cases z:x=0
  · subst x
    rw [←Polynomial.coeff_zero_eq_eval_zero,kac_coeff,ite_eq_left (Nat.zero_lt_succ n)]
    simpa [pref] using H 0 (Nat.zero_le _)
  rw [positive_abel]
  apply add_pos_of_pos_of_nonneg (mul_pos (pow_pos (lt_of_le_of_ne x0 (Ne.symm z)) _) (H n le_rfl))
  exact mul_nonneg (sub_nonneg.mpr x1) (sum_nonneg fun i hi=>mul_nonneg (pow_nonneg x0 _) (H i (Nat.le_of_lt (mem_range.mp hi))).le)

def prefixFloor {Ω:Type*} (a:ℕ→Ω→ℝ) (G:ℕ):Set Ω:={ω|∀k,-(G:ℝ)≤pref (fun j=>a j ω) k}
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {a:ℕ→Ω→ℝ}

theorem iid_drift_floor (ind:iIndepFun a μ) (iid:∀i,IdentDistrib (a i) (a 0) μ μ)
    (integr:Integrable (a 0) μ) (mean:0<μ[a 0]):
    Tendsto (fun G:ℕ=>μ.real (prefixFloor a G)) atTop (𝓝 1) := by
  have law:=strong_law_ae_real a integr (fun i j ne=>ind.indepFun ne) iid
  have good:∀ᵐ ω ∂μ, ∃G:ℕ,ω∈prefixFloor a G:=by
    filter_upwards [law] with ω S
    obtain ⟨N,hN⟩:=eventually_atTop.mp (S.eventually (lt_mem_nhds mean))
    let C:=∑i∈range N,|a i ω|
    obtain ⟨G,hG⟩:=exists_nat_ge C
    refine ⟨G,fun n=>?_⟩
    by_cases h:N≤n
    · have hp:=hN n h
      have pos:0<pref (fun i=>a i ω) n:=by
        by_contra! hbad
        exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg hbad (Nat.cast_nonneg _))) hp
      linarith only [pos,Nat.cast_nonneg (α:=ℝ) G]
    · have nr:range n⊆range N:=range_mono (Nat.le_of_not_ge h)
      have bound:∑i∈range n,|a i ω|≤C:=sum_le_sum_of_subset_of_nonneg nr (fun i _ _=>abs_nonneg _)
      have low:-(∑i∈range n,|a i ω|)≤pref (fun i=>a i ω) n:=by
        rw [←sum_neg_distrib];exact sum_le_sum (fun i _=>neg_abs_le _)
      linarith only [low,bound,hG]
  have E:(⋃G:ℕ,prefixFloor a G)=ᵐ[μ](univ:Set Ω):=by
    filter_upwards [good] with ω ⟨n,hn⟩
    exact propext ⟨fun _=>Set.mem_univ _,fun _=>Set.mem_iUnion.mpr ⟨n,hn⟩⟩
  have mono:Monotone (prefixFloor a):=by
    intro i j ij ω h n
    exact (neg_le_neg (Nat.cast_le.mpr ij)).trans (h n)
  have ht:=tendsto_measure_iUnion_atTop (μ:=μ) mono
  have H:μ (⋃G:ℕ,prefixFloor a G)=1:=(measure_congr E).trans (measure_univ (μ:=μ))
  rw [H] at ht
  simpa only [measureReal_def,Function.comp_def,ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal (by norm_num : (1:ℝ≥0∞)≠⊤)).comp ht

#print axioms positive_unit_of_prefix
#print axioms iid_drift_floor
end KiwiLean.R033
