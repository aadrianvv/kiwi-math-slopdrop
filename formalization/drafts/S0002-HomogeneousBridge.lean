import KiwiLean.S0002.HomogeneousInput
import Mathlib.Tactic.FieldSimp

/-! Relates integer homogeneous coefficient evaluations to the specified q
polynomial. This still does not identify q with the geometric Fourier function. -/
namespace KiwiLean.S0002.HomogeneousBridge
open DensePolyCertificate HomogeneousInput
noncomputable section

abbrev Term := ℕ × ℕ × ℤ

def homogeneousSum (l r t : ℝ) : List Term → ℝ
  | [] => -((denominator / 6 : ℤ) : ℝ) * l^24
  | (i,j,a) :: rest => (a : ℝ) * (r^i * t^j * l^(24 - 2*i - 3*j)) + homogeneousSum l r t rest

def normalizedSum (r t : ℝ) : List Term → ℝ
  | [] => -((denominator / 6 : ℤ) : ℝ)
  | (i,j,a) :: rest => (a : ℝ) * (2 * 24^2 * r)^i * (24^3*t)^j + normalizedSum r t rest

theorem eval_accumulate (x y : ℝ) (R T : Poly) (terms : List Term) :
    evalPoly x y (accumulate R T terms) =
      homogeneousSum (evalPoly x y L) (evalPoly x y R) (evalPoly x y T) terms := by
  induction terms with
  | nil => simp [accumulate, homogeneousSum]
  | cons h ts ih =>
    obtain ⟨i,j,a⟩ := h
    simp [accumulate, homogeneousSum, ih]

def valid (terms : List Term) : Bool := terms.all (fun ⟨i,j,_⟩ => decide (2*i+3*j ≤ 24))

theorem homogeneous_eq (l r t : ℝ) (terms : List Term) (h : valid terms = true) :
    homogeneousSum l (2*24^2*r*l^2) (24^3*t*l^3) terms = normalizedSum r t terms * l^24 := by
  induction terms with
  | nil => simp [homogeneousSum, normalizedSum]
  | cons a rest ih =>
    obtain ⟨i,j,a⟩ := a
    simp only [valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [homogeneousSum, normalizedSum, ih h.2, mul_pow, ← pow_mul]
    have he : 2*i + 3*j + (24 - 2*i - 3*j) = 24 := by omega
    have hl : l^(2*i) * l^(3*j) * l^(24-2*i-3*j) = l^24 := by rw [← pow_add, ← pow_add, he]
    calc
      _ = ((a:ℝ)*(2*24^2*r)^i*(24^3*t)^j) *
            (l^(2*i)*l^(3*j)*l^(24-2*i-3*j)) + normalizedSum r t rest * l^24 := by
              simp only [mul_pow]; ring
      _ = _ := by rw [hl]; simp only [mul_pow]; ring

end
end KiwiLean.S0002.HomogeneousBridge
