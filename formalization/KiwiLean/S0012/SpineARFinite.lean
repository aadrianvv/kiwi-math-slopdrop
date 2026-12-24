import KiwiLean.S0012.SpineChargeBundle
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact finite autoregressive expansion and high-state charge bound.
Only recurrence equations on the observed segment are required. -/
namespace KiwiLean.S0012
open Finset
open scoped Classical BigOperators
noncomputable section

theorem finite_AR_expansion (x W : ℕ→ℝ) (m : ℝ) (_hm : 0<m) (N : ℕ)
    (h0 : W 0=x 0) (hrec : ∀ i < N,W (i+1)=W i/m+x (i+1)) :
    ∀ i ≤ N,W i=∑ j∈Finset.range (i+1),x j/m^(i-j) := by
  intro i
  induction i with
  | zero => intro _; simp [h0]
  | succ i ih =>
    intro hi
    have I := ih (Nat.le_of_succ_le hi)
    rw [hrec i (lt_of_lt_of_le (Nat.lt_succ_self i) hi),I,Finset.sum_div]
    rw [Finset.sum_range_succ (fun j => x j / m^(i+1-j)) (i+1)]
    simp only [Nat.sub_self,pow_zero,div_one]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [show i+1-j=(i-j)+1 by omega,pow_succ,div_div]

theorem finite_AR_high_count (x W : ℕ→ℝ) (m b R : ℝ)
    (hm : 1<m) (hb : 1<b) (hbm : b<m) (hR : 0<R)
    (hx : ∀ j,0≤x j) (N : ℕ) (h0 : W 0=x 0)
    (hrec : ∀ i < N,W (i+1)=W i/m+x (i+1)) :
    ((Finset.range (N+1)).filter fun i=>R<W i).card ≤
      ∑ j∈Finset.range (N+1),charge b ((1-b/m)*R) (x j) := by
  let V (i : ℕ) := ∑ j∈Finset.range (i+1),x j/m^(i-j)
  apply charged_count
  intro i hi hWi
  have E := finite_AR_expansion x W m (zero_lt_one.trans hm) N h0 hrec i (Nat.le_of_lt_succ hi)
  have hVi : R<V i := by
    change R<∑ j∈Finset.range (i+1),x j/m^(i-j)
    rwa [←E]
  exact spine_large_charge x V m b R hm hb hbm hR hx (fun _=>rfl) i hVi

#print axioms finite_AR_expansion
#print axioms finite_AR_high_count
end
end KiwiLean.S0012
