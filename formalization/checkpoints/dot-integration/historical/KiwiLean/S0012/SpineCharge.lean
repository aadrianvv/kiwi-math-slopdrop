import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Deterministic charge bound for the backwards stationary GW spine.
The convolution expansion of an autoregressive sequence can visit a large
weight only when one of the inputs pays a logarithmic charge. -/
namespace KiwiLean.S0012
open Set Filter
open scoped BigOperators Topology Classical
noncomputable section

/-- The number of future offsets charged by an input of size x. -/
def charge (b A x : ℝ) : ℕ := if A<x then ⌈Real.log (x/A)/Real.log b⌉₊ else 0

theorem charge_offset {b A x : ℝ} (hb : 1<b) (hA : 0<A) (i : ℕ)
    (h : A*b^i<x) : i<charge b A x := by
  have bpos : 0<b:=zero_lt_one.trans hb
  have Ax : A<x := (le_mul_of_one_le_right hA.le (one_le_pow₀ hb.le)).trans_lt h
  have hm : b^i<x/A := (lt_div_iff₀ hA).mpr (by rwa [mul_comm])
  have hl := Real.strictMonoOn_log (by positivity : 0<b^i) (div_pos (hA.trans Ax) hA) hm
  rw [Real.log_pow] at hl
  have hdiv : (i:ℝ)<Real.log (x/A)/Real.log b := (lt_div_iff₀ (Real.log_pos hb)).mpr hl
  unfold charge
  simp only [Ax,ite_true]
  exact (Nat.lt_ceil).mpr hdiv

theorem charge_le_log {b A x : ℝ} (hb : 1<b) (hA : 0<A) (h : A<x) :
    (charge b A x : ℝ) ≤ 1+Real.log (x/A)/Real.log b := by
  simp only [charge,h,ite_true]
  have tpos : 0≤Real.log (x/A)/Real.log b := div_nonneg (Real.log_nonneg ((one_le_div hA).mpr h.le)) (Real.log_pos hb).le
  exact (Nat.ceil_lt_add_one tpos).le.trans_eq (add_comm _ _)

/-- The deterministic input-charge estimate, independent of stationarity or
probability. `x` denotes the initial state and successive scaled innovations. -/
theorem spine_large_charge (x : ℕ→ℝ) (W : ℕ→ℝ) (m b R : ℝ)
    (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R)
    (_hx : ∀ j,0≤x j) (hW : ∀ i, W i=∑ j∈Finset.range (i+1), x j/m^(i-j))
    (i : ℕ) (hi : R<W i) :
    ∃ j≤i, i-j<charge b ((1-b/m)*R) (x j) := by
  let r := b/m
  let A := (1-r)*R
  have mp : 0<m := zero_lt_one.trans hm
  have rp : 0<r := div_pos (zero_lt_one.trans hb) mp
  have rl : r<1 := (div_lt_one mp).mpr hbm
  have Ap : 0<A:=mul_pos (sub_pos.mpr rl) hR
  by_contra H
  push Not at H
  have Hx (j : ℕ) (hj : j≤i) : x j≤A*b^(i-j) := by
    by_contra! h
    exact (H j hj).not_gt (charge_offset hb Ap _ h)
  have sum_bound : W i ≤ A*∑ h∈Finset.range (i+1), r^h := by
    rw [hW i,Finset.mul_sum]
    calc
      _ ≤ ∑ j∈Finset.range (i+1), (A*b^(i-j))/m^(i-j) := by
        apply Finset.sum_le_sum
        intro j hj
        exact div_le_div_of_nonneg_right (Hx j (by simpa using hj)) (by positivity)
      _ = ∑ j∈Finset.range (i+1), A*r^(i-j) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [r]; rw [div_pow]; ring
      _ = _ := by
        simpa using Finset.sum_range_reflect (fun h => A*r^h) (i+1)
  have hs : ∑ h∈Finset.range (i+1), r^h ≤ 1/(1-r) := by
    have H := (summable_geometric_of_lt_one rp.le rl).sum_le_tsum (Finset.range (i+1)) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one rp.le rl] at H
    simpa [one_div] using H
  have eqR : A*(1/(1-r))=R := by dsimp [A]; field_simp [show 1-r≠0 by linarith]
  exact hi.not_ge (sum_bound.trans ((mul_le_mul_of_nonneg_left hs Ap.le).trans_eq eqR))

#print axioms charge_offset
#print axioms charge_le_log
#print axioms spine_large_charge
end
end KiwiLean.S0012
