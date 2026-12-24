import KiwiLean.R411.KernelMoments
import KiwiLean.R411.KernelRoots
import Mathlib.LinearAlgebra.Vandermonde

/-! # Existence of Karlin's half-line fundamental solution

Use the stable roots and solve the Vandermonde system for the first
`n` traces. Taking real parts of the resulting exponential sum gives the
normalized real solution. This discharges the final analytic hypothesis
in the integral inequality for the first test.
-/

namespace KiwiLean.R411

open Complex Matrix MeasureTheory Filter Set
open scoped Topology

variable {n : ℕ}

/-- The exponential sum and all its ordinary derivatives. -/
noncomputable def expFamily (r c : Fin n → ℂ) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ i, (c i * r i ^ j * Complex.exp (r i * x)).re

theorem expFamily_step (r c : Fin n → ℂ) (j : ℕ) (x : ℝ) :
    HasDerivAt (expFamily r c j) (expFamily r c (j+1) x) x := by
  refine HasDerivAt.fun_sum
    (A := fun i (y : ℝ) => (c i * r i ^ j * Complex.exp (r i * y)).re)
    (A' := fun i => (c i * r i ^ (j+1) * Complex.exp (r i * x)).re) ?_
  intro i _
  have hd := (((hasDerivAt_id' (x : ℂ)).const_mul (r i)).cexp.const_mul (c i * r i ^ j))
  rw [show c i * r i ^ (j+1) * Complex.exp (r i * x) =
    c i * r i ^ j * (Complex.exp (r i * x) * (r i * 1)) by ring]
  exact hd.real_of_complex

private theorem expFamily_integrable {r : Fin n → ℂ} (hr : ∀ i, (r i).re < 0)
    (c : Fin n → ℂ) (j : ℕ) :
    IntegrableOn (expFamily r c j) (Ioi 0) := by
  apply integrable_finsetSum
  intro i _
  exact ((integrableOn_exp_mul_complex_Ioi (hr i) 0).const_mul (c i * r i ^ j)).re

private theorem expFamily_decay {r : Fin n → ℂ} (hr : ∀ i, (r i).re < 0)
    (c : Fin n → ℂ) (j : ℕ) :
    Tendsto (expFamily r c j) atTop (𝓝 0) := by
  have ht (i : Fin n) : Tendsto (fun x : ℝ => Complex.exp (r i * x)) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    simpa using tendsto_id.const_mul_atTop_of_neg (hr i)
  have he (i : Fin n) :
      Tendsto (fun x : ℝ => (c i * r i ^ j * Complex.exp (r i * x)).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp
      ((ht i).const_mul (c i * r i ^ j))
  simpa only [Finset.sum_const_zero] using! tendsto_finsetSum
    (f := fun i (x : ℝ) => (c i * r i ^ j * Complex.exp (r i * x)).re)
    (a := fun _ => 0) Finset.univ (fun i _ => he i)

private theorem expFamily_ode {r : Fin n → ℂ} (hr : ∀ i, complexDenom n (r i) = 0)
    (c : Fin n → ℂ) (x : ℝ) :
    (∑ j ∈ Finset.range (n+1), coeff n j * expFamily r c j x) = 0 := by
  simp only [expFamily, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  have he (j : ℕ) : coeff n j * (c i * r i ^ j * Complex.exp (r i * x)).re =
      ((coeff n j : ℂ) * r i ^ j * (c i * Complex.exp (r i * x))).re := by
    rw [show (coeff n j : ℂ) * r i ^ j * (c i * Complex.exp (r i * x)) =
      (coeff n j : ℂ) * (c i * r i ^ j * Complex.exp (r i * x)) by ring]
    simp
  simp_rw [he, ← Complex.re_sum, ← Finset.sum_mul]
  change (complexDenom n (r i) * _).re = _
  rw [hr i, zero_mul, Complex.zero_re]

private theorem initial_coefficients {r : Fin n → ℂ} (hr : Function.Injective r) :
    ∃ c : Fin n → ℂ, ∀ j < n, expFamily r c j 0 = if j+1 = n then 1 else 0 := by
  have hu : IsUnit (vandermonde r) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hr))
  obtain ⟨c, hc⟩ := (Matrix.vecMul_surjective_iff_isUnit.mpr hu)
    (fun j => if j.val + 1 = n then 1 else 0)
  refine ⟨c, fun j hj => ?_⟩
  have he : (∑ i, c i * r i ^ j) = if j+1 = n then 1 else 0 := congrFun hc ⟨j, hj⟩
  simp only [expFamily, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    ← Complex.re_sum, he]
  split <;> simp

/-- Existence in every positive order, with the trigonometric coefficients
of §5 and the normalization `G^(n-1)(0) = 1`. -/
theorem exists_expFamily (hn : 0 < n) :
    ∃ c : Fin n → ℂ, FundamentalSolution n (expFamily (fun i => stableRoot n i.val) c) := by
  let r := fun i : Fin n => stableRoot n i.val
  have hr (i : Fin n) : (r i).re < 0 := stableRoot_re_neg i.isLt
  obtain ⟨c, hc⟩ := initial_coefficients (r := r) (stableRoot_injective n)
  refine ⟨c, hn,
    fun j _ => continuous_iff_continuousAt.mpr fun x => (expFamily_step r c j x).continuousAt,
    fun j _ => expFamily_integrable hr c j, fun j _ => expFamily_decay hr c j,
    fun j _ x _ => expFamily_step r c j x, ?_, ?_,
    fun y _ => expFamily_ode (r := r) (fun i => stableRoot_zero i.isLt) c y⟩
  · intro j hj
    rw [hc j (by omega), ite_eq_right hj.ne]
  · rw [hc (n-1) (by omega), ite_eq_left (Nat.sub_add_cancel hn)]

theorem exists_fundamentalSolution (hn : 0 < n) :
    ∃ g, FundamentalSolution n g := by
  obtain ⟨c, hc⟩ := exists_expFamily hn
  exact ⟨_, hc⟩

/-- Unconditional integral lower bound in the first test of §5, at all
interior orders for a single normalized fundamental solution. -/
theorem exists_first_test (hn : 0 < n) :
    ∃ g h, FundamentalSolution n g ∧ h 0 = -g n ∧ SignedModes n h ∧ ∀ i : ℕ, i+2 < n →
      let R := coeff n i / coeff n (i+1)
      let S := coeff n (i+1) / coeff n (i+2)
      ∃ z ∈ Ioo (1 / (2*R)) (2/R),
        1.44 * (1 / (1 + S / (2*R)) - 1/3) ≤
          2 * |∫ y in Ioi (0 : ℝ), z*y*Real.exp (-z*y) * h (i+1) y| / coeff n (i+1) := by
  obtain ⟨g, hg⟩ := exists_fundamentalSolution hn
  obtain ⟨h, h0, hs, hb⟩ := hg.first_test_bound
  exact ⟨g, h, hg, h0, hs, hb⟩

#print axioms exists_fundamentalSolution
#print axioms exists_first_test

end KiwiLean.R411
