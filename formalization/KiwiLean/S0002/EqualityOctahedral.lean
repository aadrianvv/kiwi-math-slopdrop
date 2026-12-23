import KiwiLean.S0002.EqualityCompanion
import KiwiLean.S0002.PerturbationPolynomial
import Mathlib.Data.Fin.VecNotation

/-! Tie the explicit three-sample exclusion to the actual blended 18-term
shape, not an assumed symmetry of a candidate ellipsoid. -/
namespace KiwiLean.S0002.EqualityCompanion
open Real Perturbation
noncomputable section

def fullPath (s x y z : ℝ) := (1-s)*rIn (1/2:ℝ) ![x,y,z]+s*perturbation ![x,y,z]

theorem fullPath_plane (s x y : ℝ) : fullPath s x y 0=pathF s (planeR x y) := by
  unfold fullPath perturbation fIn rIn tIn planeR pathF planeF
  norm_num [poly,terms]
  ring

lemma fullPath_negx (s x y z : ℝ) : fullPath s (-x) y z=fullPath s x y z := by
  unfold fullPath perturbation fIn rIn tIn
  have H2 (x : ℝ) : (-x)^2=x^2 := by ring
  have H4 (x : ℝ) : (-x)^4=x^4 := by ring
  simp [H2,H4]
lemma fullPath_negy (s x y z : ℝ) : fullPath s x (-y) z=fullPath s x y z := by
  unfold fullPath perturbation fIn rIn tIn
  have H2 (x : ℝ) : (-x)^2=x^2 := by ring
  have H4 (x : ℝ) : (-x)^4=x^4 := by ring
  simp [H2,H4]
lemma fullPath_swapxy (s x y z : ℝ) : fullPath s y x z=fullPath s x y z := by
  unfold fullPath perturbation fIn rIn tIn
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  rw [show y^4+x^4+z^4=x^4+y^4+z^4 by ring, show y^2*x^2*z^2=x^2*y^2*z^2 by ring]
lemma fullPath_swapxz (s x y z : ℝ) : fullPath s z y x=fullPath s x y z := by
  unfold fullPath perturbation fIn rIn tIn
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.succ_zero_eq_one]
  rw [show z^4+y^4+x^4=x^4+y^4+z^4 by ring, show z^2*y^2*x^2=x^2*y^2*z^2 by ring]

private theorem qscale (a b c d e f t x y z : ℝ) :
  quadratic a b c d e f (t*x) (t*y) (t*z)=t^2*quadratic a b c d e f x y z := by unfold quadratic; ring

private theorem radial_value_sym (Q : ℝ→ℝ→ℝ→ℝ) (s ε : ℝ)
    (rad : ∀ x y z : ℝ, x^2+y^2+z^2=1 → Q (Real.exp (ε*fullPath s x y z)*x)
      (Real.exp (ε*fullPath s x y z)*y) (Real.exp (ε*fullPath s x y z)*z)=1)
    (hom : ∀ t x y z, Q (t*x) (t*y) (t*z)=t^2*Q x y z)
    (x y z X Y Z : ℝ) (h : x^2+y^2+z^2=X^2+Y^2+Z^2)
    (sym : ∀ t, fullPath s (t*x) (t*y) (t*z)=fullPath s (t*X) (t*Y) (t*Z)) :
    Q x y z=Q X Y Z := by
  by_cases hn : x^2+y^2+z^2=0
  · have hx : x=0 := by nlinarith [sq_nonneg y,sq_nonneg z]
    have hy : y=0 := by nlinarith [sq_nonneg x,sq_nonneg z]
    have hz : z=0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    have hX : X=0 := by nlinarith [sq_nonneg Y,sq_nonneg Z]
    have hY : Y=0 := by nlinarith [sq_nonneg X,sq_nonneg Z]
    have hZ : Z=0 := by nlinarith [sq_nonneg X,sq_nonneg Y]
    rw [hx,hy,hz,hX,hY,hZ]
  · let d := Real.sqrt (x^2+y^2+z^2)
    have d2 : d^2=x^2+y^2+z^2 := Real.sq_sqrt (by positivity)
    have dp : 0<d := by dsimp [d]; apply Real.sqrt_pos.2; exact lt_of_le_of_ne (by positivity) (Ne.symm hn)
    let t := d⁻¹
    have H (u v w : ℝ) (hd : u^2+v^2+w^2=d^2) : (t*u)^2+(t*v)^2+(t*w)^2=1 := by
      dsimp [t]; field_simp [dp.ne']; nlinarith [hd]
    have L := rad _ _ _ (H x y z d2.symm)
    have R := rad _ _ _ (H X Y Z (h.symm.trans d2.symm))
    rw [←sym t] at R
    rw [hom,hom] at L R
    have ec : Real.exp (ε*fullPath s (t*x) (t*y) (t*z))^2≠0 := pow_ne_zero _ (Real.exp_pos _).ne'
    have T : t^2≠0 := pow_ne_zero _ (inv_ne_zero dp.ne')
    exact mul_left_cancel₀ T (mul_left_cancel₀ ec (L.trans R.symm))

/-- The actual radial family cannot be the level set of any quadratic form.
No symmetry hypothesis on that putative quadratic form is supplied. -/
theorem actual_no_ellipsoid (s ε a b c d e f : ℝ) (hε : ε≠0)
    (rad : ∀ x y z : ℝ, x^2+y^2+z^2=1 →
      quadratic a b c d e f (Real.exp (ε*fullPath s x y z)*x)
      (Real.exp (ε*fullPath s x y z)*y) (Real.exp (ε*fullPath s x y z)*z)=1) : False := by
  let Q := quadratic a b c d e f
  have sym := radial_value_sym Q s ε rad (qscale a b c d e f)
  have nx (x y z : ℝ) : Q (-x) y z=Q x y z := by
    apply sym _ _ _ _ _ _ (by ring)
    intro t; rw [mul_neg,fullPath_negx]
  have ny (x y z : ℝ) : Q x (-y) z=Q x y z := by
    apply sym _ _ _ _ _ _ (by ring)
    intro t; rw [mul_neg,fullPath_negy]
  have xy (x y z : ℝ) : Q y x z=Q x y z := by
    apply sym _ _ _ _ _ _ (by ring)
    intro t; rw [fullPath_swapxy]
  have xz (x y z : ℝ) : Q z y x=Q x y z := by
    apply sym _ _ _ _ _ _ (by ring)
    intro t; rw [fullPath_swapxz]
  apply no_symmetric_ellipsoid s ε a b c d e f hε nx ny xy xz
  intro x y hu
  have H := rad x y 0 (by simpa using hu)
  simpa only [fullPath_plane,mul_zero] using H

#print axioms actual_no_ellipsoid
end
end KiwiLean.S0002.EqualityCompanion
