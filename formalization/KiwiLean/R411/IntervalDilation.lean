import KiwiLean.R411.StationaryReduction

/-! # Affine changes of interval and derivative cap

The derivative cap means a Lipschitz bound on the (n−1)st jet. This
changes by the nth power of the absolute slope, for both orientations.
-/
noncomputable section
namespace KiwiLean.R411
open Set Spline

def JetClass (n : ℕ) (τ a b : ℝ) (F : ℝ → ℝ) :=
  ContDiff ℝ (n-1:ℕ) F ∧ (∀ x ∈ Icc a b, |F x| ≤ 1) ∧
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    |iteratedDeriv (n-1) F x - iteratedDeriv (n-1) F y| ≤ τ * |x-y|

def rescale (c s : ℝ) (F : ℝ → ℝ) (x : ℝ) := F (c+s*x)

variable {n k : ℕ} {a b c s τ l u : ℝ} {F : ℝ → ℝ}

theorem rescale_jet (hf : ContDiff ℝ (n-1:ℕ) F) (hk : k < n) (c s x : ℝ) :
    iteratedDeriv k (rescale c s F) x = s^k * iteratedDeriv k F (c+s*x) := by
  have hh : ContDiff ℝ k (fun y => F (c+y)) :=
    (hf.of_le (by exact_mod_cast (show k ≤ n-1 by omega))).comp (contDiff_const.add contDiff_id)
  unfold rescale
  rw [iteratedDeriv_comp_const_mul hh,iteratedDeriv_comp_const_add]

theorem JetClass.transform (hf : JetClass n τ a b F) (hn : 0 < n)
    (h : ∀ x ∈ Icc l u, c+s*x ∈ Icc a b) :
    JetClass n (|s|^n*τ) l u (rescale c s F) := by
  refine ⟨hf.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)),
    fun x hx => hf.2.1 _ (h x hx),?_⟩
  intro x hx y hy
  rw [rescale_jet hf.1 (by omega),rescale_jet hf.1 (by omega),←mul_sub,abs_mul,abs_pow]
  have hh := hf.2.2 _ (h x hx) _ (h y hy)
  rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ |s|^(n-1))).trans_eq ?_
  conv => rhs; rw [show n = n-1+1 by omega,pow_succ]
  ring

theorem JetClass.normalized (hf : JetClass n τ (-1) 1 F) (hn : 0 < n)
    (hs : 0 < s) (he : s^n*sigma n = τ) : IntervalAdmissible n 0 (2*s) (rescale (-1) s⁻¹ F) := by
  have hm (x : ℝ) (hx : x ∈ Icc 0 (2*s)) : -1+s⁻¹*x ∈ Icc (-1:ℝ) 1 := by
    rw [←div_eq_inv_mul]
    exact ⟨le_add_of_nonneg_right (div_nonneg hx.1 hs.le),
      by linarith [(div_le_iff₀ hs).mpr hx.2]⟩
  have hh := hf.transform hn hm
  rw [abs_of_pos (inv_pos.mpr hs),inv_pow,←he,inv_mul_cancel_left₀ (by positivity)] at hh
  exact hh

theorem IntervalAdmissible.denormalized (hf : IntervalAdmissible n 0 (2*s) F)
    (hn : 0 < n) (hs : 0 < s) (he : s^n*sigma n = τ) {v : ℝ} (hv : |v| = s) :
    JetClass n τ (-1) 1 (rescale s v F) := by
  have hm (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : s+v*x ∈ Icc 0 (2*s) := by
    have hh : |v*x| ≤ s := by
      rw [abs_mul,hv]
      exact mul_le_of_le_one_right hs.le (abs_le.mpr hx)
    exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
  have hh := JetClass.transform (τ := sigma n) hf hn hm
  rw [hv,he] at hh
  exact hh

theorem stretch_exists (hn : 0 < n) (hτ : sigma n ≤ τ) :
    ∃ s : ℝ, 1 ≤ s ∧ s^n*sigma n = τ := by
  have hp : 0 < sigma n := by unfold sigma; positivity
  have ht := hp.trans_le hτ
  refine ⟨(τ / sigma n) ^ (1 / (n:ℝ)),Real.one_le_rpow ((one_le_div hp).mpr hτ) (by positivity),?_⟩
  rw [← Real.rpow_mul_natCast (by positivity),one_div,inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0),
    Real.rpow_one,div_mul_cancel₀ _ hp.ne']

theorem JetClass.left_bound (hf : JetClass n τ (-1) 1 F) (hk : k < n)
    (hs : 1 ≤ s) (he : s^n*sigma n = τ) : |iteratedDeriv k F (-1)| ≤ s^k*D n k := by
  have hn : 0 < n := by omega
  have hp : 0 < s := by linarith
  have hnrm := hf.normalized hn hp he
  have hh := nodal_comparison hk _ (hnrm.local (le_refl 0) (by linarith)) 1
    ⟨by norm_num,le_rfl⟩ (Or.inl rfl)
  rw [localWindow_deriv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,add_sub_cancel_right,
    D_eval hn hk.le,abs_of_pos (by unfold D; positivity : 0 < D n k),
    rescale_jet hf.1 hk,mul_zero,add_zero,abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hp),
    inv_pow,inv_mul_le_iff₀ (by positivity)] at hh
  exact hh

#print axioms JetClass.left_bound
#print axioms stretch_exists
end KiwiLean.R411
