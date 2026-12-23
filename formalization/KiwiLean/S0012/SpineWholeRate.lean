import KiwiLean.S0012.SpineWholeAvoid
import Mathlib.Order.Filter.Finite

/-! A fixed good-visit density and a pathwise almost-sure exponential
exceptional mass on all original depths, not just block multiples. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem whole_avoid_from_offset_rates (w : Tree→ℝ) (hw : ∀ T,0≤w T) (m : ℝ) (hm : 0<m)
    (D : Set Tree) (n : ℕ) (hn : 0<n) (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (T : Tree) (hP : ∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v))
    (hRate : ∀ s<n,∀ᶠ j : ℕ in atTop,offsetAvoidMass w m D n s j a T≤ENNReal.ofReal (Real.exp (-c*(j:ℝ)))) :
    ∀ᶠ N : ℕ in atTop,wholeAvoidMass w m D N (a/2) T≤
      ENNReal.ofReal (Real.exp (-(c/(4*n))*(N:ℝ))) := by
  have H := (eventually_all_finset (Finset.range n)).mpr (fun s hs=>hRate s (Finset.mem_range.mp hs))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp H
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  let c' := c/(4*n)
  have hc' : 0<c' := by positivity
  have hlarge : ∀ᶠ N : ℕ in atTop,Real.log n≤c'*(N:ℝ) := by
    have H := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.log n/c'))
    filter_upwards [H] with N hN
    exact (div_le_iff₀ hc').mp hN |>.trans_eq (mul_comm _ _)
  filter_upwards [eventually_ge_atTop (max (4*n) (n*(J+1))),hlarge] with N hN hlog
  let j:=N/n-1
  have hNj : (j+1)*n≤N := by
    have hd : 1≤N/n := (Nat.le_div_iff_mul_le hn).mpr (by rw [one_mul]; exact (by omega : n≤4*n) |>.trans (le_trans (le_max_left _ _) hN))
    dsimp [j]
    rw [Nat.sub_add_cancel hd]
    exact Nat.div_mul_le_self _ _
  have hJj : J≤j := by
    have h := (Nat.le_div_iff_mul_le hn).mpr (by have := le_trans (le_max_right (4*n) (n*(J+1))) hN; simpa [Nat.mul_comm] using this : (J+1)*n≤N)
    dsimp [j]; omega
  have hnN : 4*n≤N := le_trans (le_max_left _ _) hN
  have hhalf : N≤2*j*n := by
    have hd : N/n≥4 := (Nat.le_div_iff_mul_le hn).mpr (by simpa [Nat.mul_comm] using hnN)
    have hmod : N%n<n := Nat.mod_lt _ hn
    have E:=Nat.div_add_mod N n
    have hlt : N<(N/n+1)*n := by
      rw [Nat.add_mul,one_mul,mul_comm (N/n) n]
      omega
    have hle : N/n+1≤2*j := by dsimp [j]; omega
    exact hlt.le.trans (Nat.mul_le_mul_right n hle)
  have hjR : (N:ℝ)≤2*(j:ℝ)*(n:ℝ) := by exact_mod_cast hhalf
  have hb : (a/2)*(N:ℝ)≤a*(j:ℝ)*(n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hjR ha.le]
  have HW:=whole_avoid_union w hw m hm D n j N hn hNj a (a/2) hb T hP hSum
  calc
    _ ≤ ∑ s∈Finset.range n,offsetAvoidMass w m D n s j a T := HW
    _ ≤ ∑ _s∈Finset.range n,ENNReal.ofReal (Real.exp (-c*(j:ℝ))) := Finset.sum_le_sum (hJ j hJj)
    _ = ENNReal.ofReal ((n:ℝ)*Real.exp (-c*(j:ℝ))) := by simp [←ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [←Real.exp_log hnR,←Real.exp_add,Real.exp_log hnR]
      apply Real.exp_le_exp.mpr
      have hh : c'*(N:ℝ)≤c*(j:ℝ)/2 := by dsimp [c']; rw [div_mul_eq_mul_div]; apply (div_le_iff₀ (by positivity : 0<4*(n:ℝ))).mpr; nlinarith [mul_le_mul_of_nonneg_left hjR hc.le]
      nlinarith

#print axioms whole_avoid_from_offset_rates
end
end KiwiLean.S0012
