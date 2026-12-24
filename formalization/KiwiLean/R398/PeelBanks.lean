import KiwiLean.R398.PeelCutEscape

/-!
# The two banks and the allowed belt

The banks are at angular displacements ±3h. Uniform disk balls of
radius h/4 around them remain strictly inside the belt and have
opposite signs of the transverse coordinate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Pointed

variable {V : Set Site} (D : Pointed V)

def bank (h : ℝ) (plus : Bool) := D.d * direction (if plus then 3*h else -(3*h))

def belt (h : ℝ) := V ∩ {s | 5*h/4 ≤ D.coord s ∧ D.coord s ≤ 6*h}

theorem bank_norm (h : ℝ) (c : Bool) : ‖D.bank h c‖ = 1 := by
  rw [bank,norm_mul,D.unit,Boundary.unit,one_mul]

theorem rotate_dist (z w : ℂ) : dist (D.d⁻¹*z) (D.d⁻¹*w) = dist z w := by
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,norm_inv,D.unit,inv_one,one_mul]

theorem bank_rotate (h : ℝ) (c : Bool) :
    D.d⁻¹ * D.bank h c = direction (if c then 3*h else -(3*h)) := by
  rw [bank,inv_mul_cancel_left₀ D.nz]

theorem bank_im (h : ℝ) (c : Bool) :
    (D.d⁻¹ * D.bank h c).im = if c then sin (3*h) else -sin (3*h) := by
  rw [D.bank_rotate,formula,Complex.exp_im]
  cases c <;> simp

theorem bank_sine {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) : 29*h/10 ≤ sin (3*h) := by
  have cmp := pow_le_pow_left₀ (by positivity : 0 ≤ 3*h)
    (show 3*h ≤ 3/100 by linarith only [hs]) 2
  linarith only [sin_ge_sub_cube (by positivity : 0 ≤ 3*h),
    mul_le_mul_of_nonneg_left cmp hp.le,hp]

theorem bank_dist {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (c : Bool) :
    29*h/10 ≤ dist (D.bank h c) D.d ∧ dist (D.bank h c) D.d ≤ 3*h := by
  rw [← D.rotate_dist,D.bank_rotate,inv_mul_cancel₀ D.nz]
  constructor
  · have cmp := Complex.abs_im_le_norm (direction (if c then 3*h else -(3*h))-1)
    rw [← D.bank_rotate,Complex.sub_im,Complex.one_im,sub_zero,D.bank_im] at cmp
    rw [dist_eq_norm,← D.bank_rotate]
    cases c <;> simpa only [Bool.false_eq_true,↓reduceIte,abs_neg] using
      ((bank_sine hp hs).trans ((le_abs_self _).trans (by simpa using cmp)))
  · rw [← at_zero]
    exact (Boundary.upper _ _).trans (by cases c <;> simp [abs_of_pos hp])

theorem near_bank {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) {c : Bool} {z : ℂ}
    (near : dist z (D.bank h c) < h/4) :
    5*h/4 ≤ dist z D.d ∧ dist z D.d ≤ 6*h ∧
      (if c then 0 < (D.d⁻¹*z).im else (D.d⁻¹*z).im < 0) := by
  obtain ⟨le,hi⟩ := D.bank_dist hp hs c
  have a := dist_triangle (D.bank h c) z D.d
  rw [dist_comm (D.bank h c) z] at a
  refine ⟨by linarith only [hp,le,a,near],
    by linarith only [hp,hi,dist_triangle z (D.bank h c) D.d,near],?_⟩
  rw [← D.rotate_dist,dist_eq_norm] at near
  have cmp := (Complex.abs_im_le_norm _).trans_lt near
  rw [Complex.sub_im,D.bank_im] at cmp
  cases c <;> simp only [Bool.false_eq_true,↓reduceIte] at cmp ⊢ <;>
    linarith only [hp,bank_sine hp hs,(abs_lt.mp cmp).1,(abs_lt.mp cmp).2]

theorem patch_subset {h : ℝ} (hp : 0 < h) (hs : h ≤ 1/100) (c : Bool) :
    V ∩ {s | dist (D.project (center s)) (D.bank h c) < h/6} ⊆ D.belt h := by
  intro s hit
  have close : dist (D.project (center s)) (D.bank h c) < h/6 := hit.2
  have cmp := D.near_bank hp hs (close.trans (by linarith only [hp] : h/6 < h/4))
  exact ⟨hit.1,cmp.1,cmp.2.1⟩

end Pointed
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
