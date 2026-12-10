module

public import KiwiLean.Audit1_1Source
public import KiwiLean.Audit1_1Finite
public import KiwiLean.Audit1_1Moments
public import KiwiLean.Audit1_1Phase
public import KiwiLean.Audit1_1Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! All multiplicities, on coefficients of the source's literal infinite product. -/

@[expose] public section
namespace KiwiLean.Audit1_1
open PowerSeries

theorem negative_tail_index (H : PoissonMomentBounds) {m : ℕ} (hm : 10000 ≤ m) :
    ∃ r : ℕ, Odd r ∧ r ≤ m ∧ normalizedCoeff m (5*m+r) < 0 := by
  obtain ⟨r,hr,hrm,hlo,hcos⟩ := exists_odd_phase m hm
  have hmR : (10000:ℝ) ≤ m := by exact_mod_cast hm
  have hrN : 9500 ≤ r := by
    have h : (9500:ℝ) ≤ r := by linarith
    exact_mod_cast h
  have h0 := f0_upper (n:=4*m+r) (by omega)
  have h1 := f1_upper H (n:=2*m+r) (by omega)
  have h2 := f2_upper H hrN hr hcos
  simp only [momentScale, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h0 h1 h2
  have hh := tail_coefficients_negative hmR hlo (by exact_mod_cast hrm) h0
    (by convert h1 using 1 ; norm_num) (by convert h2 using 1 ; norm_num)
  refine ⟨r,hr,hrm,?_⟩
  rw [normalizedCoeff_three (by omega)]
  exact_mod_cast hh

theorem source_negative_of_moments (G : GaussTriangular) (H : PoissonMomentBounds)
    (finite : FiniteWitnessCheck) {m : ℕ} (hm : 4 < m) :
    ∃ n : ℕ, coeff n (sourceSeries m) < 0 := by
  suffices ∃ n, normalizedCoeff m n < 0 by
    obtain ⟨n,hn⟩ := this
    exact ⟨n,(sourceCoeff_eq_normalized G (by omega : 0<m) n).trans_lt hn⟩
  by_cases h : m < 10000
  · exact normalizedCoeff_negative_finite finite hm h
  · obtain ⟨r,_,_,hr⟩ := negative_tail_index H (Nat.le_of_not_gt h)
    exact ⟨_,hr⟩

#print axioms negative_tail_index
#print axioms source_negative_of_moments
end KiwiLean.Audit1_1
