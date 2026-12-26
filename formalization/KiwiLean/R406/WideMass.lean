import KiwiLean.R406.WideBarrier

/-! Express the logarithmic product on the lower half-rectangle through the limit in the original strip. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


def shift (z : ℂ) := z + (π:ℂ)*Complex.I

def values (g : ℂ → ℂ) (r : ℝ) (z : ℂ) := g (r * Complex.exp z)

def data (g : ℂ → ℂ) (r L : ℝ) (z : ℂ) :=
  log ‖g (-(r:ℂ)*Complex.exp z)‖/L + log ‖g (-(r:ℂ)*Complex.exp (conj z))‖/L

@[simp] theorem shift_re (z : ℂ) : (shift z).re = z.re := by simp [shift]
@[simp] theorem shift_im (z : ℂ) : (shift z).im = z.im + π := by simp [shift]

theorem mass_iff {g : ℂ → ℂ} {r L : ℝ}
    (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (rp : 0 < r) (lp : 0 < L) {z : ℂ} (s : shift z ∈ Scaling.strip π) (x : ℝ) :
    mass (values g r) z ≤ exp (L*x) ↔ data g r L (shift z) ≤ x := by
  have n (w : ℂ) (h : w ∈ Scaling.strip π) : g (-(r:ℂ)*Complex.exp w) ≠ 0 := by
    intro e
    obtain ⟨t,tp,a⟩ := axis _ e
    apply Schottky.neg_direction (v:=0) (z:=w) (div_nonneg tp rp.le)
      (by rw [sub_zero];exact h)
    rw [rot_zero,one_mul,Complex.ofReal_div,eq_div_iff (Complex.ofReal_ne_zero.mpr rp.ne'),
      neg_mul,mul_comm,←neg_mul]
    exact a
  have e : Complex.exp (shift z) = -Complex.exp z := by
    rw [shift,Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one]
  have c : Complex.exp (conj (shift z)) = -Complex.exp (conj z) := by
    rw [Complex.exp_conj,e,map_neg,Complex.exp_conj]
  have p := n _ s
  have h : conj (shift z) ∈ Scaling.strip π := by
    simpa only [Scaling.strip,mem_ofPred_eq,Complex.conj_im,abs_neg] using s
  have q := n _ h
  rw [e,neg_mul_neg] at p
  rw [c,neg_mul_neg] at q
  rw [mass,values,values,←Real.log_le_iff_le_exp
    (mul_pos (norm_pos_iff.mpr p) (norm_pos_iff.mpr q)),Real.log_mul
    (norm_ne_zero_iff.mpr p) (norm_ne_zero_iff.mpr q),data,e,c,neg_mul_neg,neg_mul_neg,
    ←add_div,div_le_iff₀ lp,mul_comm L]

end Wide
end KiwiLean.R406
