import KiwiLean.R411.IntervalDilation
import KiwiLean.R411.NodeGaps
import KiwiLean.R411.NodeAmplitudes

/-! # The central comparison for low orders

Dilation towards the left endpoint aligns an arbitrary point with a
Chebyshev stationary point. The lost factor is paid by the decay of
the amplitude at the first node.
-/

namespace KiwiLean.R411
open Central NearLarge Set Real
open Spline (sigma D)

variable {n k : ℕ} {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)}
  {x y t s a b c : ℝ} {F : ℝ → ℝ}

theorem IntervalAdmissible.contraction (hf : IntervalAdmissible n (-1) 1 F)
    (hn : 0 < n) (hs : s ∈ Icc (0:ℝ) 1) :
    IntervalAdmissible n (-1) 1 (rescale (s-1) s F) := by
  have hm (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : s-1+s*x ∈ Icc (-1:ℝ) 1 := by
    constructor <;> nlinarith [hx.1,hx.2,hs.1,hs.2]
  have hh := JetClass.transform (τ := sigma n) hf hn hm
  have hb : |s|^n * sigma n ≤ sigma n := by
    rw [abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (by unfold sigma; positivity) (pow_le_one₀ hs.1 hs.2)
  exact ⟨hh.1,hh.2.1,fun x hx y hy => (hh.2.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right hb (abs_nonneg _))⟩

theorem node_dilation (hk : k < n) (hf : IntervalAdmissible n (-1) 1 F)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (hδ : y-x ≤ 0.07)
    (hz : (Polynomial.derivative^[k+1] (Polynomial.Chebyshev.T ℝ n)).eval y = 0) :
    |iteratedDeriv k F x| ≤
      Real.exp (0.07*k) * |(Polynomial.derivative^[k] (Polynomial.Chebyshev.T ℝ n)).eval y| := by
  let v := (1+y)/(1+x)
  have hv : 1 ≤ v := by unfold v; rw [one_le_div (by positivity)]; linarith
  have hv' : v ≤ Real.exp 0.07 := by
    unfold v
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : 0 < v := by linarith
  have hg := hf.contraction (by omega) ⟨(inv_pos.mpr hp).le,inv_le_one_of_one_le₀ hv⟩
  have h := nodal_comparison hk _ hg y ⟨by linarith,hy⟩ (Or.inr hz)
  have hy0 := hx.trans hxy
  have he : v⁻¹-1+v⁻¹*y = x := by unfold v; field_simp; ring
  rw [rescale_jet hf.1 hk,he,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hp),inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h
  rw [mul_comm (0.07:ℝ),Real.exp_nat_mul]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hv' _) (abs_nonneg _))

theorem central_low (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37)
    (grid : RootData n k u i) (hq : Q u = normalizedQ n k)
    (hf : IntervalAdmissible n a b F) (hl : a ≤ c) (hb : c+2 ≤ b)
    (ht : t ∈ Icc (u i) (scale n k)) :
    |sectionJet n k F c t| ≤ 3 / ((2*k+1:ℕ):ℝ) := by
  have hkn : k < n := by omega
  have hp := scale_pos hkn
  have hi := grid.pos i
  have ht' := hi.trans_le ht.1
  obtain ⟨s,hs,hs',hδ,hz⟩ : ∃ s, u i ≤ s ∧ s ≤ t ∧ t-s ≤ 0.07*scale n k ∧ Q u s = 0 := by
    by_cases h : t-u i ≤ 0.07*scale n k
    · exact ⟨u i,le_rfl,ht.1,h,node_Q_zero grid.pos i⟩
    obtain ⟨s,hs,hz⟩ := nearby_zero hn hu (t := t) ⟨by linarith,ht.2⟩ grid.equation
    exact ⟨s,by linarith [hs.1],hs.2,by linarith [hs.1],hz⟩
  have hs0 := hi.trans_le hs
  rw [hq] at hz
  have hd : 0 < D n (k+1) := by unfold D; positivity
  have hh := node_dilation hkn (hf.local hl hb)
    (coord_bounds hp ⟨ht'.le,ht.2⟩).1
    (show coord (scale n k) t ≤ coord (scale n k) s from
      sub_le_sub_left (div_le_div_of_nonneg_right hs' hp.le) _)
    (coord_bounds hp ⟨hs0.le,hs'.trans ht.2⟩).2
    (by unfold coord; field_simp; linarith)
    ((div_eq_zero_iff.mp hz).resolve_right hd.ne')
  rw [localWindow_deriv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    show c+1-coord (scale n k) t = c+t/scale n k by unfold coord; ring] at hh
  refine le_trans ?_ (amplitude_bound hn hk hu grid hq ⟨hs,hs'.trans ht.2⟩)
  rw [sectionJet,normalizedV,abs_div,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hh (abs_nonneg _)

#print axioms central_low
end KiwiLean.R411
