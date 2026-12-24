import KiwiLean.R007.PinWindowSqueeze
/-! An error bound simultaneous in a shrinking exterior-pin width. The
normalization is not bounded a priori: the fixed rectangles supply the
upper and lower anchors. This permits balancing a spectral error against
an actual moving width rather than substituting it into pointwise convergence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology

theorem uniform_pin_bias {a : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {B : ℝ → ℝ → ℝ → ℝ}
    (scale : ∀ t,0<a t) (mon : ∀ t,Monotone (F t))
    (pl : ∀ t x y u : ℝ, 0≤u → u≤1 → F t x^u*F t y^(1-u)≤F t (u*x+(1-u)*y))
    (sand : ∀ t≥0,∀ l r : ℝ,l<r → a t*F t (-r)≤B l r t ∧ B l r t≤a t*F t (-l))
    (boxes : ∀ l r : ℝ,l<r → ∃ z,0<z ∧ Tendsto (B l r) atTop (𝓝 z)) :
    ∃ K : ℝ,∀ᶠ t in atTop,∀ e∈Ioc (0:ℝ) 1, |a t*F t 0-B 0 e t|≤K*e := by
  obtain ⟨p,hp,pL⟩:=boxes 1 2 (by norm_num)
  obtain ⟨q,hq,qL⟩:=boxes (-2) (-1) (by norm_num)
  let m:=p/2
  let M:=q+1
  let D:=log M-log m
  have pm : 0<m := by dsimp [m];positivity
  have pM : 0<M := by dsimp [M];linarith
  refine ⟨2*M*D,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ),pL.eventually (lt_mem_nhds (show m<p by dsimp [m];linarith)),
    qL.eventually (gt_mem_nhds (show q<M by dsimp [M];linarith))] with t ht L R
  have lo : m≤a t*F t (-1) := L.le.trans (sand t ht 1 2 (by norm_num)).2
  have hi : a t*F t 1≤M := (show a t*F t 1≤B (-2) (-1) t by
    simpa only [neg_neg] using (sand t ht (-2) (-1) (by norm_num)).1).trans R.le
  have d0 : 0≤D := sub_nonneg.mpr (log_le_log pm (lo.trans
    ((mul_le_mul_of_nonneg_left (mon t (by norm_num : (-1:ℝ)≤1)) (scale t).le).trans hi)))
  intro e he
  let u:=2*e/(1+e)
  have de : 0<1+e := by linarith only [he.1]
  have u0 : 0≤u := div_nonneg (by linarith only [he.1]) de.le
  have u1 : u≤1 := (div_le_iff₀ de).mpr (by linarith only [he.2])
  have u2 : u≤2*e := by
    apply (div_le_iff₀ de).mpr
    nlinarith only [sq_nonneg e]
  have E : u*(-1)+(1-u)*e = -e := by dsimp [u];field_simp;ring
  have pl' := pl t (-1) e u u0 u1
  rw [E] at pl'
  have I := two_anchor_gap (mon t) pm (scale t) lo hi he.1.le he.2 u0 pl'
  have s := sand t ht 0 e he.1
  rw [neg_zero] at s
  rw [abs_of_nonneg (sub_nonneg.mpr s.2)]
  calc
    _ ≤ a t*F t e-a t*F t (-e) := sub_le_sub
      (mul_le_mul_of_nonneg_left (mon t he.1.le) (scale t).le) s.1
    _ ≤ M*(1-exp (-u*D)) := I
    _ ≤ M*(u*D) := mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-u*D)]) pM.le
    _ ≤ 2*M*D*e := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u2 d0) pM.le).trans_eq (by ring)
#print axioms uniform_pin_bias
end KiwiLean.R007.Gaussian
