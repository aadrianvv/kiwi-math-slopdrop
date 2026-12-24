import KiwiLean.R398.CardyGridIntegral

/-!
# Axial coordinates on the physical triangular lattice

An elementary triangle is based at one corner p, with the two
unit legs pointing east and north or both reversed. The coordinates
u and v are its two non-base barycentric weights.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def X : ℂ →L[ℝ] ℝ := Complex.reCLM - (1/√3:ℝ) • Complex.imCLM
def Y : ℂ →L[ℝ] ℝ := (2/√3:ℝ) • Complex.imCLM

theorem X_val (z : ℂ) : X z = z.re - z.im/√3 := by
  change z.re - 1/√3*z.im = _
  ring

theorem Y_val (z : ℂ) : Y z = 2/√3*z.im := rfl

theorem X_center (x : Site) : X (center x) = x.1 := by
  rw [X_val]
  change ((x.1:ℝ)+x.2/2)-√3*x.2/2/√3 = x.1
  field_simp
  ring

theorem Y_center (x : Site) : Y (center x) = x.2 := by
  rw [Y_val]
  change 2/√3*(√3*x.2/2) = x.2
  field_simp

theorem decode (z : ℂ) : (X z:ℂ) + (Y z:ℂ)*sixty = z := by
  apply Complex.ext
  · rw [Complex.add_re,Complex.ofReal_re,Complex.re_ofReal_mul,X_val,Y_val]
    change z.re - z.im/√3+2/√3*z.im*(1/2) = z.re
    ring
  · rw [Complex.add_im,Complex.ofReal_im,zero_add,Complex.im_ofReal_mul,Y_val]
    change 2/√3*z.im*(√3/2) = z.im
    field_simp

theorem center_add (x y : Site) : center (x+y) = center x + center y := by
  rw [center,equilateral_add]
  rfl

theorem east_center : center east = 1 := by
  apply Complex.ext <;> simp [center,asComplex,equilateral,east]

theorem north_center : center north = sixty := by
  apply Complex.ext <;> simp [center,asComplex,equilateral,north,sixty]

theorem east_adj (p : Site) : adjacent p (p+east) := by simp [adjacent,east]
theorem north_adj (p : Site) : adjacent p (p+north) := by simp [adjacent,north]

structure Face where
  p : Site
  up : Bool

namespace Face

variable (f : Face)

def eastEnd := if f.up then f.p+east else f.p-east
def northEnd := if f.up then f.p+north else f.p-north
def σ : ℝ := if f.up then 1 else -1
def u (z : ℂ) := f.σ*(X z - f.p.1)
def v (z : ℂ) := f.σ*(Y z - f.p.2)

def Closed (z : ℂ) : Prop := 0 ≤ f.u z ∧ 0 ≤ f.v z ∧ f.u z+f.v z ≤ 1
def Strict (z : ℂ) : Prop := 0 < f.u z ∧ 0 < f.v z ∧ f.u z+f.v z < 1

theorem square : f.σ*f.σ = 1 := by unfold σ;split <;> norm_num

theorem σ_norm : ‖(f.σ:ℂ)‖ = 1 := by unfold σ;split <;> simp

theorem adj₁ : adjacent f.p f.eastEnd := by
  unfold eastEnd
  split
  · exact east_adj _
  · simpa only [sub_add_cancel] using adjacent_symm (east_adj (f.p-east))

theorem adj₂ : adjacent f.p f.northEnd := by
  unfold northEnd
  split
  · exact north_adj _
  · simpa only [sub_add_cancel] using adjacent_symm (north_adj (f.p-north))

theorem leg₁ : center f.eastEnd - center f.p = f.σ := by
  unfold eastEnd σ
  split
  · rw [center_add,east_center,Complex.ofReal_one];ring
  · have eq := center_add (f.p-east) east
    rw [sub_add_cancel,east_center] at eq
    rw [eq,Complex.ofReal_neg,Complex.ofReal_one];ring

theorem leg₂ : center f.northEnd - center f.p = ↑f.σ * sixty := by
  unfold northEnd σ
  split
  · rw [center_add,north_center,Complex.ofReal_one];ring
  · have eq := center_add (f.p-north) north
    rw [sub_add_cancel,north_center] at eq
    rw [eq,Complex.ofReal_neg,Complex.ofReal_one];ring

theorem coord₁ (z : ℂ) : f.u z = f.σ * X (z-center f.p) := by rw [map_sub,X_center,u]
theorem coord₂ (z : ℂ) : f.v z = f.σ * Y (z-center f.p) := by rw [map_sub,Y_center,v]

theorem decompose (z : ℂ) :
    z - center f.p = ↑(f.u z)*(center f.eastEnd-center f.p) +
      ↑(f.v z)*(center f.northEnd-center f.p) := by
  rw [f.leg₁,f.leg₂,f.coord₁,f.coord₂,Complex.ofReal_mul,Complex.ofReal_mul]
  have sq : (f.σ:ℂ)*f.σ = 1 := by rw [← Complex.ofReal_mul,f.square,Complex.ofReal_one]
  conv_lhs => rw [← decode (z-center f.p)]
  linear_combination -(↑(X (z-center f.p)) + ↑(Y (z-center f.p))*sixty) * sq

theorem close {z : ℂ} (h : f.Closed z) : dist z (center f.p) ≤ 1 := by
  rw [dist_eq_norm,f.decompose]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.1,abs_of_nonneg h.2.1,
    ← dist_eq_norm,← dist_eq_norm,unit_distance (adjacent_symm f.adj₁),
    unit_distance (adjacent_symm f.adj₂),mul_one,mul_one]
  exact h.2.2

end Face
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
