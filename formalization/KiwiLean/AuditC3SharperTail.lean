module

public import KiwiLean.AuditC3Medium
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace KiwiLean.AuditC3
open Finset Set MeasureTheory

private theorem sharper_pointwise {e N K : ℕ} (he : 0 < e)
    {x W : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hW : 0 ≤ W) :
    (∑ k ∈ range K, ((1-x)*W*x^(e*(k+N+1)))/((k+N:ℕ)+1:ℝ)) ≤
      W*x^(e*N)/((N:ℝ)+1) := by
  have hx0 := hx.1.le
  have hx1 := hx.2.le
  have hxsub : 0 ≤ 1 - x := sub_nonneg.mpr hx1
  let A := W*x^(e*N)/((N:ℝ)+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ k ∈ range K, A * (1-x) * x^k := by
      apply sum_le_sum
      intro k _
      have hpow : x^(e*(k+N+1)) ≤ x^(e*N+k) :=
        pow_le_pow_of_le_one hx0 hx1 (by
          rw [show k+N+1=N+(k+1) by omega, Nat.mul_add]
          have hm := Nat.le_mul_of_pos_left (k+1) he
          omega)
      have hd : (N:ℝ)+1 ≤ ((k+N:ℕ):ℝ)+1 := by exact_mod_cast (show N+1 ≤ k+N+1 by omega)
      calc
        _ ≤ ((1-x)*W*x^(e*N+k))/(((k+N:ℕ):ℝ)+1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (mul_nonneg hxsub hW)) (by positivity)
        _ ≤ ((1-x)*W*x^(e*N+k))/((N:ℝ)+1) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hd
        _ = _ := by dsimp [A]; rw [pow_add]; ring
    _ = A * ((∑ k ∈ range K, x^k) * (1-x)) := by
      rw [sum_mul, mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ = A*(1-x^K) := by rw [geom_sum_mul_neg]
    _ ≤ A := by
      have hh : 1-x^K ≤ 1 := sub_le_self _ (pow_nonneg hx0 _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hA

/-- The factor 1-x cancels the geometric-series loss in the discarded logarithm terms. -/
theorem DampedWeight.logMoment_sharpTail {D D' e N : ℕ} {C C' : ℝ} {w W : ℝ → ℝ}
    (hw : DampedWeight D C w) (hW : DampedWeight D' C' W) (he : 0 < e)
    (hfactor : ∀ x ∈ Ioo (0:ℝ) 1, w x = (1-x)*W x) :
    logMoment w e ≤ (∑ k ∈ range N, logMomentTerm w e k) +
      powerMoment W (e*N)/((N:ℝ)+1) := by
  have hs := hw.hasSum_logMoment he
  have hsum := hs.summable.sum_add_tsum_nat_add N
  rw [hs.tsum_eq] at hsum
  rw [← hsum]
  apply add_le_add_right
  apply Real.tsum_le_of_sum_range_le (fun _ => hw.logMomentTerm_nonneg)
  intro K
  let f (k : ℕ) (x : ℝ) := w x*x^(e*(k+N+1))/(((k+N:ℕ):ℝ)+1)
  let g (x : ℝ) := W x*x^(e*N)/((N:ℝ)+1)
  have hf (k : ℕ) : IntegrableOn (f k) (Ioo (0:ℝ) 1) :=
    (hw.power_integrable (e*(k+N+1))).div_const _
  have hg : IntegrableOn g (Ioo (0:ℝ) 1) :=
    (hW.power_integrable (e*N)).div_const _
  have hemi (k : ℕ) :
      logMomentTerm w e (k+N) = ∫ x in Ioo (0:ℝ) 1, f k x := by
    simp [f, powerMoment, logMomentTerm, integral_div]
  simp_rw [hemi]
  rw [← integral_finsetSum _ (fun k _ => hf k)]
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) 1, g x := by
      apply setIntegral_mono_on (integrable_finsetSum _ (fun k _ => hf k)) hg measurableSet_Ioo
      intro x hx
      simp only [f, g, hfactor x hx]
      exact sharper_pointwise he hx (hW.nonneg x hx)
    _ = _ := by simp [g, integral_div, powerMoment]

#print axioms DampedWeight.logMoment_sharpTail
end KiwiLean.AuditC3
