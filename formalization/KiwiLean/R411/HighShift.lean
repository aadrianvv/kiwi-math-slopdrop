import KiwiLean.R411.ShiftedPerturbation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! R411. Compare a stationary derivative at x against the shifted
polynomial Tₙ − c Tₙ′ at y. The free translation puts all n retained
extrema in the comparison interval. -/
noncomputable section
namespace KiwiLean.R411.HighTable
open Set Polynomial Polynomial.Chebyshev Spline Alternation Real
set_option autoImplicit false

variable {n k : ℕ} {F : ℝ → ℝ} {a x y s c B r : ℝ}

theorem last_le (hn : 17 ≤ n) (hl : (1-y)*(n:ℝ)^2 ≤ 4.85) :
    node n (n-1) ≤ y := by
  have hn' : 17 ≤ (n:ℝ) := by exact_mod_cast hn
  have pn : (0:ℝ) < n := by linarith
  have ha : angle n (n-1) = π-π/n := by
    rw [angle,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    field_simp
  let u := π / (2*(n:ℝ))
  have pu : 0 ≤ u := by unfold u; positivity
  have ub : u ≤ 0.1 := by
    rw [show u = π/(2*(n:ℝ)) from rfl,div_le_iff₀ (by positivity)]
    linarith [Real.pi_lt_d4]
  have low : 0.995*u ≤ Real.sin u := by
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pu ub 2) pu
    linarith only [Real.sin_ge_sub_cube pu,this,pu]
  have hu : (n:ℝ)*u = π/2 := by unfold u; field_simp
  have h1 : 1.56 ≤ (n:ℝ)*Real.sin u := by
    linarith only [mul_le_mul_of_nonneg_left low pn.le,hu,Real.pi_gt_d4]
  rw [node,ha,cos_pi_sub,neg_neg,show π/(n:ℝ) = 2*u by unfold u; ring,
    Real.cos_two_mul_eq_one_sub]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
  linarith only [pow_le_pow_left₀ (by norm_num) h1 2,hl]

private def delta (n : ℕ) (a s c r : ℝ) (F : ℝ → ℝ) :=
  rescale a s (shifted n 1 (-c)) - fun t => r * F t

private theorem delta_smooth (hf : JetClass n (sigma n) (-1) 1 F) (a s c r : ℝ) :
    ContDiff ℝ (n-1:ℕ) (delta n a s c r F) :=
  ((smooth_shifted n 1 (-c)).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).sub
    (contDiff_const.mul hf.1)

private theorem delta_jet (hf : JetClass n (sigma n) (-1) 1 F)
    (hk : k < n) (a s c r x : ℝ) :
    iteratedDeriv k (delta n a s c r F) x =
      s^k * ((derivative^[k] (T ℝ n)).eval (a+s*x) -
        c*(derivative^[k+1] (T ℝ n)).eval (a+s*x)) - r * iteratedDeriv k F x := by
  have h₁ : ContDiff ℝ k (rescale a s (shifted n 1 (-c))) :=
    ((smooth_shifted n 1 (-c)).comp (contDiff_const.add (contDiff_const.mul contDiff_id))).of_le
      (by exact_mod_cast (show k ≤ n-1 by omega))
  have h₂ : ContDiff ℝ k (fun y => r*F y) :=
    contDiff_const.mul (hf.1.of_le (by exact_mod_cast (show k ≤ n-1 by omega)))
  rw [delta,iteratedDeriv_sub h₁.contDiffAt h₂.contDiffAt,iteratedDeriv_const_mul_field,
    rescale_jet (smooth_shifted ..) hk,shifted_jet hk,one_pow,one_mul,sub_self,one_mul,
    zero_add,neg_mul,←sub_eq_add_neg]

private theorem delta_top (hn : 0 < n) (hf : JetClass n (sigma n) (-1) 1 F)
    (hs : 1 ≤ s) (hr : |r| < 1) (a c : ℝ) :
    MonotoneOn (iteratedDeriv (n-1) (delta n a s c r F)) (Icc (-1) 1) := by
  intro u hu v hv huv
  rcases huv.eq_or_lt with he|h
  · exact he ▸ le_rfl
  have ps : 0 < s := by linarith
  have hh := hf.2.2 v hv u hu
  rw [abs_of_pos (sub_pos.mpr h)] at hh
  have he := le_trans (le_abs_self (r * (iteratedDeriv (n-1) F v - iteratedDeriv (n-1) F u)))
    ((abs_mul _ _).le.trans (mul_le_mul (hr.le.trans (one_le_pow₀ hs : 1 ≤ s^n)) hh
      (abs_nonneg _) (by positivity)))
  have ht := top_slope hn (show a+s*u < a+s*v by nlinarith)
  rw [delta_jet hf (by omega),delta_jet hf (by omega),Nat.sub_add_cancel hn,top hn,top hn]
  rw [show s^n = s^(n-1)*s by rw [←pow_succ,Nat.sub_add_cancel hn]] at he
  linarith only [he,congrArg (s^(n-1)*·) ht]

private theorem delta_samples (hn : 0 < n) (hf : JetClass n (sigma n) (-1) 1 F)
    (hs : 1 ≤ s) (hr : |r| < 1) (hc : 0 ≤ c)
    (hl : a+1 ≤ s) (hu : node n (n-1) ≤ a+s) : Samples (delta n a s c r F) n := by
  have ps : 0 < s := by linarith
  let w := fun j => (node n j - a)/s
  have hmem (j : ℕ) (hj : j < n) : w j ∈ Icc (-1:ℝ) 1 := by
    have ht : node n j ≤ node n (n-1) := by
      exact neg_le_neg (Real.strictAntiOn_cos.antitoneOn (angle_mem hn hj.le)
        (angle_mem hn (Nat.sub_le n 1)) (by unfold angle; gcongr; omega))
    unfold w
    rw [mem_Icc,le_div_iff₀ ps,div_le_iff₀ ps]
    exact ⟨by linarith [(node_mem n j).1], by linarith⟩
  refine ⟨(-1:ℝ)^n,w,hmem,?_,?_⟩
  · intro j hj
    unfold w
    gcongr
    exact node_step (by omega)
  intro j hj
  have hw : a+s*w j = node n j := by unfold w; field_simp; ring
  have hs' := correction_sign (c := -c) hn hj.le (fun _ => neg_nonpos.mpr hc) (by omega)
  rw [←node_value hn j]
  have ht : |(T ℝ n).eval (node n j)| = 1 := by simp [node_value hn,abs_mul]
  have ht' : (T ℝ n).eval (node n j)*(T ℝ n).eval (node n j) = 1 := by
    rw [←sq,←sq_abs,ht,one_pow]
  have hb : (T ℝ n).eval (node n j) * (r*F (w j)) < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul,ht,one_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf.2.1 _ (hmem j hj))).trans_lt hr
  simp only [delta,shifted,rescale,perturb,Pi.sub_apply,Pi.add_apply,hw,zero_mul,sub_zero,
    sub_self,one_mul,zero_add]
  linarith only [ht',hs',hb]

theorem shifted_stationary (hn : 17 ≤ n) (hk : k+1 < n) (hf : JetClass n (sigma n) (-1) 1 F)
    (hz : iteratedDeriv (k+1) F x = 0) (hx : x ∈ Icc (0:ℝ) 1)
    (hs : 1 ≤ s) (hm : 1+y ≤ s*(1+x)) (_hy : y ≤ 1) (hl : (1-y)*(n:ℝ)^2 ≤ 4.85)
    (hc : 0 ≤ c) (hb : 0 < B)
    (h1 : s^k * |(derivative^[k] (T ℝ n)).eval y - c*(derivative^[k+1] (T ℝ n)).eval y| ≤ B)
    (h2 : (derivative^[k+1] (T ℝ n)).eval y - c*(derivative^[k+2] (T ℝ n)).eval y = 0) :
    |iteratedDeriv k F x| ≤ B := by
  by_contra! h
  let a := y - s*x
  let r := s^k * ((derivative^[k] (T ℝ n)).eval y -
    c*(derivative^[k+1] (T ℝ n)).eval y) / iteratedDeriv k F x
  have ht := hb.trans h
  have ps : 0 < s := by linarith
  have hr : |r| < 1 := by
    unfold r
    rw [abs_div,abs_mul,abs_of_pos (pow_pos ps k),div_lt_one ht]
    exact h1.trans_lt h
  have l : a+1 ≤ s := by unfold a; linarith
  have u : node n (n-1) ≤ a+s := (last_le hn hl).trans (by unfold a; nlinarith [hx.2])
  apply excludes_double (k := k) (delta_samples (by omega) hf hs hr hc l u)
    (delta_smooth hf a s c r) hk (delta_top (by omega) hf hs hr a c) ⟨by linarith [hx.1],hx.2⟩
  · rw [delta_jet hf (by omega),show a+s*x = y by unfold a; ring]
    unfold r
    rw [div_mul_cancel₀ _ (abs_pos.mp ht),sub_self]
  rw [delta_jet hf hk,show a+s*x = y by unfold a; ring,hz,h2,mul_zero,mul_zero,sub_zero]

#print axioms shifted_stationary
end KiwiLean.R411.HighTable
