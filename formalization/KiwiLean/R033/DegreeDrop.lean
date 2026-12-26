import KiwiLean.R033.IIDCovariance
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Exact actual-degree reduction, including coefficients that have an atom at
zero. A formally truncated even polynomial can drop to odd degree; in this
case it necessarily has a real root and must not enter the no-root event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Polynomial Finset Filter Set
def Avoid (p : ℝ[X]) : Prop := ∀x:ℝ,p.eval x ≠ 0

theorem kac_succ (n : ℕ) (u : ℕ → ℝ) :
    kac (n+1) u = kac n u + C (u n) * X^n := by simp [kac,Finset.sum_range_succ]

theorem kac_coeff (d : ℕ) (u : ℕ → ℝ) (i : ℕ) :
    (kac d u).coeff i = if i<d then u i else 0 := by
  simp [kac,Finset.mem_range]

theorem kac_degree (n : ℕ) (u : ℕ → ℝ) (top : u n ≠ 0) : (kac (n+1) u).natDegree=n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N h; rw [kac_coeff,ite_eq_right (by omega)]
  · simpa only [kac_coeff,lt_add_one,le_refl,ite_true] using top

theorem avoid_sign (p : ℝ[X]) :
    Avoid p ↔ (∀x,0<p.eval x) ∨ (∀x,p.eval x<0) := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne (h 0) with h0|h0
    · right;intro x
      by_contra! hx
      obtain ⟨u,hu⟩:=intermediate_value_univ 0 x p.continuous ⟨h0.le,hx⟩
      exact h u hu
    · left;intro x
      by_contra! hx
      obtain ⟨u,hu⟩:=intermediate_value_univ x 0 p.continuous ⟨hx,h0.le⟩
      exact h u hu
  · rintro (h|h)
    · exact fun x=>(h x).ne'
    · exact fun x=>(h x).ne

private theorem odd_root_nonneg (p : ℝ[X]) (odd:Odd p.natDegree) (pos:0≤p.leadingCoeff) :
    ∃x:ℝ,p.eval x=0 := by
  have hn : 0 < p.natDegree := by obtain ⟨k,hk⟩:=odd;omega
  have hd := natDegree_pos_iff_degree_pos.mp hn
  have T:=p.tendsto_atTop_of_leadingCoeff_nonneg hd pos
  have Q : 0 < (p.comp (-X)).degree := by simpa using hd
  have lc : (p.comp (-X)).leadingCoeff≤0 := by simpa [odd.neg_one_pow] using neg_nonpos.mpr pos
  have B:=(p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos Q lc
  obtain ⟨a,ha⟩:=(T.eventually (eventually_ge_atTop (0:ℝ))).exists
  obtain ⟨b,hb⟩:=(B.eventually (eventually_le_atBot (0:ℝ))).exists
  have neg : p.eval (-b)≤0 := by simpa using hb
  exact intermediate_value_univ (-b) a p.continuous ⟨neg,ha⟩

theorem odd_root (p : ℝ[X]) (odd:Odd p.natDegree) : ∃x:ℝ,p.eval x=0 := by
  rcases le_total 0 p.leadingCoeff with h|h
  · exact odd_root_nonneg p odd h
  · obtain ⟨u,hu⟩:=odd_root_nonneg (-p) (by simpa using odd) (by simpa using h)
    exact ⟨u,by simpa using hu⟩

theorem degree_pair (k : ℕ) (u : ℕ → ℝ) :
    let d:=2*k+1
    Avoid (kac (d+2) u) ↔
      (u (d+1)≠0 ∧ Avoid (kac (d+2) u)) ∨
      (u (d+1)=0 ∧ u d=0 ∧ Avoid (kac d u)) := by
  intro d
  constructor
  · intro ok
    by_cases hz:u (d+1)=0
    · right;refine ⟨hz,?_⟩
      have drop : kac (d+2) u = kac (d+1) u := by rw [kac_succ (d+1),hz];simp
      rw [drop] at ok
      by_cases last:u d=0
      · refine ⟨last,?_⟩;simpa [kac_succ d,last] using ok
      · have deg:=kac_degree d u last
        have odd:Odd (kac (d+1) u).natDegree:=by rw [deg];exact ⟨k,rfl⟩
        obtain ⟨x,hx⟩:=odd_root _ odd
        exact (ok x hx).elim
    · exact Or.inl ⟨hz,ok⟩
  · rintro (⟨_,ok⟩|⟨hz,last,ok⟩)
    · exact ok
    · simpa [kac_succ (d+1),kac_succ d,hz,last] using ok

#print axioms avoid_sign
#print axioms odd_root
#print axioms degree_pair
end KiwiLean.R033
