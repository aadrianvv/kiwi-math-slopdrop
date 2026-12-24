import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Local affine interpolation on the equilateral grid.
On each elementary triangle, one controls both Wirtinger slopes
from the actual increments along two unit edges. -/
namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Complex
open scoped ComplexConjugate
noncomputable section

def holSlope (A : ℂ →L[ℝ] ℂ) : ℂ := (A 1 - Complex.I*A Complex.I)/2
def antiSlope (A : ℂ →L[ℝ] ℂ) : ℂ := (A 1 + Complex.I*A Complex.I)/2

theorem wirtinger_eval (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    A z = holSlope A * z + antiSlope A * conj z := by
  have rep : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have crep : (z.re:ℂ) - (z.im:ℂ)*Complex.I = conj z := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  calc
    A z = A (z.re • (1:ℂ) + z.im • Complex.I) := congrArg A rep.symm
    _ = (z.re:ℂ)*A 1 + (z.im:ℂ)*A Complex.I := by rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
    _ = holSlope A * ((z.re:ℂ)+(z.im:ℂ)*Complex.I) + antiSlope A*((z.re:ℂ)-(z.im:ℂ)*Complex.I) := by
      unfold holSlope antiSlope
      linear_combination ((z.im:ℂ)*A Complex.I) * Complex.I_sq
    _ = _ := by rw [Complex.re_add_im,crep]

theorem wirtinger_two_edges (A : ℂ →L[ℝ] ℂ) {u v slope : ℂ} {ε : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (sep : 0 < ‖u*conj v-v*conj u‖)
    (e₀ : ‖A u-slope*u‖ ≤ ε) (e₁ : ‖A v-slope*v‖ ≤ ε) :
    ‖antiSlope A‖ ≤ 2*ε/‖u*conj v-v*conj u‖ ∧
      ‖holSlope A-slope‖ ≤ ε+2*ε/‖u*conj v-v*conj u‖ := by
  let R : ℂ → ℂ := fun z => A z-slope*z
  have hR (z : ℂ) : R z = (holSlope A-slope)*z + antiSlope A*conj z := by
    change A z-slope*z = _
    rw [wirtinger_eval A z]
    ring
  have cross : u*R v-v*R u = antiSlope A*(u*conj v-v*conj u) := by rw [hR u,hR v]; ring
  have err := norm_sub_le (u*R v) (v*R u)
  rw [cross,norm_mul,norm_mul u,norm_mul v,hu,hv,one_mul,one_mul] at err
  have ab : ‖antiSlope A‖ ≤ 2*ε/‖u*conj v-v*conj u‖ :=
    (le_div_iff₀ sep).mpr (err.trans (by linarith only [e₀,e₁] : ‖R v‖+‖R u‖ ≤ 2*ε))
  refine ⟨ab,?_⟩
  have iso : R u-antiSlope A*conj u = (holSlope A-slope)*u := by rw [hR u,add_sub_cancel_right]
  have bb := norm_sub_le (R u) (antiSlope A*conj u)
  rw [iso,norm_mul,norm_mul,Complex.norm_conj,hu,mul_one,mul_one] at bb
  exact bb.trans (add_le_add e₀ ab)

def sixty : ℂ := ⟨1/2,Real.sqrt 3/2⟩

theorem sixty_norm : ‖sixty‖ = 1 := by
  have sq : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have he : normSq sixty = 1 := by
    rw [Complex.normSq_apply]
    change (1/2)*(1/2)+(Real.sqrt 3/2)*(Real.sqrt 3/2) = 1
    nlinarith only [sq]
  rw [Complex.normSq_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using he)

theorem sixty_cross {u : ℂ} (hu : ‖u‖ = 1) :
    ‖u*conj (u*sixty)-(u*sixty)*conj u‖ = Real.sqrt 3 := by
  have hi : conj sixty-sixty = -((Real.sqrt 3:ℝ):ℂ)*Complex.I := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · have h : (-((Real.sqrt 3:ℝ):ℂ)*Complex.I).im = -Real.sqrt 3 := by simp [Complex.mul_im]
      rw [h,Complex.sub_im,Complex.conj_im]
      change -(Real.sqrt 3/2) - Real.sqrt 3/2 = -Real.sqrt 3
      ring
  have unit : u*conj u = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu,one_pow,Complex.ofReal_one]
  have eq : u*conj (u*sixty)-(u*sixty)*conj u = (u*conj u)*(conj sixty-sixty) := by
    rw [map_mul]
    ring
  rw [eq,unit,one_mul,hi,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 3)]

/-- The sum of the antiholomorphic slope and the complex slope
error on an actual unit equilateral triangle is at most `5ε`. -/
theorem wirtinger_equilateral (A : ℂ →L[ℝ] ℂ) {u slope : ℂ} {ε : ℝ}
    (hu : ‖u‖ = 1) (e₀ : ‖A u-slope*u‖ ≤ ε) (e₁ : ‖A (u*sixty)-slope*(u*sixty)‖ ≤ ε) :
    ‖antiSlope A‖ + ‖holSlope A-slope‖ ≤ 5*ε := by
  have hv : ‖u*sixty‖ = 1 := by rw [norm_mul,hu,sixty_norm,mul_one]
  have sp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have sep : 0 < ‖u*conj (u*sixty)-(u*sixty)*conj u‖ := (sixty_cross hu).symm ▸ sp
  obtain ⟨a,b⟩ := wirtinger_two_edges A hu hv sep e₀ e₁
  rw [sixty_cross hu] at a b
  have sx : 1 ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have e : 0 ≤ ε := (norm_nonneg _).trans e₀
  have h : 2*ε/Real.sqrt 3 ≤ 2*ε := div_le_self (by positivity) sx
  linarith only [a,b,h]

#print axioms wirtinger_eval
#print axioms wirtinger_equilateral

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

