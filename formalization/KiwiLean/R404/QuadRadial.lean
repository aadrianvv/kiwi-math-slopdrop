import KiwiLean.R404.QuadMatch

/-! Subcones and chains along a long physical cone. The base
of a subcone may be perturbed by a fixed fraction of its width. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {V : Set Site} {z : ℂ} {B L t : ℝ}

theorem Cone.ray (h : Cone V 0 z L B) {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ball ((u:ℂ)*z) (L*((1-u)/2)) ⊆ tileRegion V := by
  simpa only [along,zero_add,sub_zero] using h.inside u hu

theorem Cone.chain (h : Cone V 0 z L B) (tp : 0 < t) (ts : t < 1)
    {k : ℕ} (kp : 0 < k) (fine : 30*B ≤ k*t) :
    Chain V k (((1-t:ℝ):ℂ)*z) := by
  let a := (1-t)/(k:ℝ)
  let x := fun i : ℕ => (((i*a:ℝ)):ℂ)*z
  have lp := h.width
  have high : 0 < (k:ℝ) := by exact_mod_cast kp
  have pos : 0 < a := div_pos (sub_pos.mpr ts) high
  have eq : k*a = 1-t := mul_div_cancel₀ _ high.ne'
  have go (i) (hi : i ≤ k) : Chain V i (x i) := by
    induction i with
    | zero => simpa [x] using (Chain.start (V:=V))
    | succ i ih =>
      have lo : i*a ≤ 1-t := (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show i ≤ k by omega) : (i:ℝ) ≤ k) pos.le).trans_eq eq
      have inside := h.ray (u:=i*a) ⟨by positivity,by linarith⟩
      refine .step (ih (by omega)) (mul_pos lp (half_pos (by linarith))) inside ?_
      have dif : x (i+1)-x i = (a:ℂ)*z := by
        unfold x
        push_cast
        ring
      rw [dist_eq_norm,dif,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
      have size := h.length
      rw [sub_zero] at size
      have small : a*B ≤ t/30 := by
        have nonneg := (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans size) lp)
        have u : a ≤ 1/(k:ℝ) := div_le_div_of_nonneg_right (by linarith) high.le
        refine (mul_le_mul_of_nonneg_right u nonneg).trans ?_
        rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ high (by norm_num)]
        linarith
      refine (mul_le_mul_of_nonneg_left size pos.le).trans ?_
      linarith only [mul_le_mul_of_nonneg_right small lp.le,
        mul_le_mul_of_nonneg_left lo lp.le]
  simpa only [x,eq] using go k le_rfl

#print axioms Cone.chain

theorem Cone.subcone (h : Cone V 0 z L B) (tp : 0 < t) (ts : t < 1)
    {x : ℂ} (near : dist x (((1-t:ℝ):ℂ)*z) ≤ t*L/4) :
    Cone V x z (t*L/2) (2*B+1) := by
  have lp := h.width
  refine ⟨by positivity,?_,?_⟩
  · have eq : z-(((1-t:ℝ):ℂ)*z) = (t:ℂ)*z := by push_cast;ring
    have size := h.length
    rw [sub_zero] at size
    rw [dist_comm,dist_eq_norm] at near
    have tri := norm_sub_le_norm_sub_add_norm_sub z (((1-t:ℝ):ℂ)*z) x
    rw [eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp] at tri
    linarith only [tri,near,mul_le_mul_of_nonneg_left size tp.le,mul_pos tp lp]
  intro u hu y hy
  have up := sub_pos.mpr hu.2
  have w : 1-t*(1-u) ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((mul_le_of_le_one_left up.le ts.le).trans (sub_le_self _ hu.1)),sub_lt_self _ (mul_pos tp up)⟩
  apply h.ray w
  have eq : along x z u - (((1-t*(1-u):ℝ):ℂ)*z) =
      ((1-u:ℝ):ℂ)*(x-(((1-t:ℝ):ℂ)*z)) := by
    unfold along
    push_cast
    ring
  refine mem_ball.mpr ((dist_triangle _ (along x z u) _).trans_lt ?_)
  rw [dist_eq_norm (along x z u),eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos up,← dist_eq_norm]
  linarith only [mem_ball.mp hy,mul_le_mul_of_nonneg_left near up.le]

#print axioms Cone.subcone

end
end KiwiLean.R404.Triangular.QuadLimit
