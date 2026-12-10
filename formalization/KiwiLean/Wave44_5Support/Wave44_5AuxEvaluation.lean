module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

namespace KiwiLean.Wave44_5.AffineOrbit
open scoped BigOperators

noncomputable def evalTerm (z : ℂ) (F : PowerSeries ℤ) (n : ℕ) : ℂ :=
  ((PowerSeries.coeff (R := ℤ) n F : ℤ):ℂ)*z^n

structure EvalAt (z : ℂ) (F : PowerSeries ℤ) (value : ℂ) : Prop where
  summable : Summable fun n => ‖evalTerm z F n‖
  hasSum : HasSum (evalTerm z F) value

theorem evalConst (z : ℂ) (c : ℤ) : EvalAt z (PowerSeries.C c) c := by
  have he : evalTerm z (PowerSeries.C c) = fun n => if n=0 then (c:ℂ) else 0 := by
    funext n
    rw [evalTerm, PowerSeries.coeff_C]
    by_cases h : n=0 <;> simp [h]
  refine ⟨?_,?_⟩
  · simp_rw [he, apply_ite, norm_zero]
    exact (hasSum_ite_eq _ _).summable
  · rw [he]
    exact hasSum_ite_eq _ _

theorem evalX (z : ℂ) : EvalAt z (PowerSeries.X : PowerSeries ℤ) z := by
  have he : evalTerm z (PowerSeries.X : PowerSeries ℤ) = fun n => if n=1 then z else 0 := by
    funext n
    by_cases h : n=1 <;> simp [evalTerm,PowerSeries.coeff_X,h]
  refine ⟨?_,?_⟩
  · simp_rw [he, apply_ite, norm_zero]
    exact (hasSum_ite_eq _ _).summable
  · rw [he]
    exact hasSum_ite_eq _ _

theorem evalAdd {z x y : ℂ} {F G : PowerSeries ℤ} (hF : EvalAt z F x)
    (hG : EvalAt z G y) : EvalAt z (F+G) (x+y) := by
  have h (n : ℕ) : evalTerm z (F+G) n = evalTerm z F n + evalTerm z G n := by
    simp [evalTerm,add_mul]
  refine ⟨?_,?_⟩
  · simp_rw [h]
    exact (hF.summable.add hG.summable).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_add_le _ _)
  · change HasSum (fun n => evalTerm z (F+G) n) (x+y)
    simp_rw [h]
    exact hF.hasSum.add hG.hasSum

theorem evalMul {z x y : ℂ} {F G : PowerSeries ℤ} (hF : EvalAt z F x)
    (hG : EvalAt z G y) : EvalAt z (F*G) (x*y) := by
  have h (n : ℕ) : evalTerm z (F*G) n = ∑ p ∈ Finset.antidiagonal n,
      evalTerm z F p.1 * evalTerm z G p.2 := by
    simp only [evalTerm,PowerSeries.coeff_mul,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.mem_antidiagonal.mp hp,pow_add]
    ring
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hF.summable hG.summable
  refine ⟨by simpa only [h] using hs,?_⟩
  rw [← hF.hasSum.tsum_eq, ← hG.hasSum.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF.summable hG.summable]
  change HasSum (fun n => evalTerm z (F*G) n) _
  simpa only [h] using hs.of_norm.hasSum

theorem evalPow {z x : ℂ} {F : PowerSeries ℤ} (hF : EvalAt z F x) (m : ℕ) :
    EvalAt z (F^m) (x^m) := by
  induction m with
  | zero => simpa using evalConst z 1
  | succ m ih => simpa only [pow_succ] using evalMul ih hF

theorem evalSum {ι : Type*} (s : Finset ι) {z : ℂ} {F : ι → PowerSeries ℤ} {x : ι → ℂ}
    (h : ∀ i ∈ s, EvalAt z (F i) (x i)) :
    EvalAt z (∑ i ∈ s, F i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evalConst z 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact evalAdd (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem evalAuxiliary {z y : ℂ} {F : PowerSeries ℤ} (h : EvalAt z F y)
    {m : ℕ} (c : Fin (m+1) × Fin (m+1) → ℤ) :
    EvalAt z (∑ p, PowerSeries.C (c p) * PowerSeries.X^p.1.val * F^p.2.val)
      (∑ p, (c p:ℂ)*z^p.1.val*y^p.2.val) :=
  evalSum _ (fun _ _ => evalMul (evalMul (evalConst z _) (evalPow (evalX z) _)) (evalPow h _))

#print axioms evalAuxiliary

open scoped Topology NNReal ENNReal
open Filter

noncomputable def evalFunction (F : PowerSeries ℤ) (z : ℂ) : ℂ := ∑' n, evalTerm z F n

theorem evalFunction_small {F : PowerSeries ℤ} {ρ : ℝ≥0} (hr : 0 < ρ) {v : ℂ}
    (hF : EvalAt ((ρ:ℝ):ℂ) F v) {M : ℕ} (hvan : ∀ n < M, PowerSeries.coeff n F = 0) :
    ∃ B > (0:ℝ), ∀ᶠ z : ℂ in 𝓝 0, ‖evalFunction F z‖ ≤ B*‖z‖^M := by
  let c (n : ℕ) : ℂ := ((PowerSeries.coeff (R := ℤ) n F : ℤ):ℂ)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hp : (ρ:ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    simpa [p,c,FormalMultilinearSeries.ofScalars_norm,evalTerm,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_of_nonneg ρ.coe_nonneg] using hF.summable
  have hpos : 0 < p.radius := lt_of_lt_of_le (by exact_mod_cast hr) hp
  have hs : evalFunction F = p.sum := by
    funext z
    exact (FormalMultilinearSeries.ofScalars_sum_eq c z).symm
  have hP : HasFPowerSeriesAt (evalFunction F) p 0 :=
    hs ▸ (p.hasFPowerSeriesOnBall hpos).hasFPowerSeriesAt
  have hz (z : ℂ) : p.partialSum M z = 0 := by
    unfold FormalMultilinearSeries.partialSum
    apply Finset.sum_eq_zero
    intro n hn
    have hh := hvan n (Finset.mem_range.mp hn)
    simp [p,c,hh]
  have hbig := hP.isBigO_sub_partialSum_pow M
  simp only [zero_add,hz,sub_zero] at hbig
  obtain ⟨B,hB⟩ := Asymptotics.isBigO_iff.mp hbig
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  filter_upwards [hB] with z hz
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at hz
  exact hz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem geometric_degree_choice {r C : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (D : ℕ) : ∃ m : ℕ, 0 < m ∧ r^(m*m)*C^(2*m*D) < 1 := by
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const (C^(2*D))
  have U : ∀ᶠ m : ℕ in atTop, r^m*C^(2*D) < 1 := by
    simpa using H.eventually_lt tendsto_const_nhds (by simp)
  obtain ⟨m, hm⟩ := eventually_atTop.mp U
  refine ⟨m+1,by omega,?_⟩
  have he : 2*(m+1)*D = (2*D)*(m+1) := by ring
  rw [he,pow_mul,pow_mul,← mul_pow]
  by_cases hc : 0 ≤ C
  · have hh : 0 ≤ r^(m+1)*C^(2*D) := by positivity
    exact pow_lt_one₀ hh (hm _ (by omega)) (by omega)
  · have hC : 0 ≤ C^(2*D) := by rw [pow_mul]; positivity
    exact pow_lt_one₀ (mul_nonneg (pow_nonneg hr _) hC) (hm _ (by omega)) (by omega)

#print axioms evalFunction_small
#print axioms geometric_degree_choice
end KiwiLean.Wave44_5.AffineOrbit
