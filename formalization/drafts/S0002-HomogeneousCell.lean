import KiwiLean.S0002.HomogeneousBridge

/-! From a checked positive homogeneous table to the proposed q polynomial
on the interior chart of its rectangle. Boundary closure and intrinsic
Fourier identification are separate. -/
namespace KiwiLean.S0002.HomogeneousCell
open DensePolyCertificate HomogeneousInput HomogeneousBridge
noncomputable section

def rad (u v w : ℝ) : ℝ := (3 * (u^2+v^2+w^2)-1)/2
def triple (u v w : ℝ) : ℝ := 27*u*v*w

theorem eval_L (x y : ℝ) : evalPoly x y L = (1+x)*(1+y) := by
  simp [L, evalPoly, evalRow]
  ring

theorem eval_R (x y : ℝ) (X Y Z : Poly) (hL : evalPoly x y L ≠ 0) :
    let l := evalPoly x y L
    evalPoly x y (rNumerator X Y Z) =
      1152 * rad (evalPoly x y X/(24*l)) (evalPoly x y Y/(24*l))
        (evalPoly x y Z/(24*l)) * l^2 := by
  dsimp
  simp only [rNumerator, evalPoly_add, evalPoly_scale, evalPoly_pow, Int.cast_ofNat, Int.cast_neg]
  unfold rad
  field_simp
  ring

theorem eval_T (x y : ℝ) (X Y Z : Poly) (hL : evalPoly x y L ≠ 0) :
    let l := evalPoly x y L
    evalPoly x y (tNumerator X Y Z) =
      13824 * triple (evalPoly x y X/(24*l)) (evalPoly x y Y/(24*l))
        (evalPoly x y Z/(24*l)) * l^3 := by
  dsimp
  simp only [tNumerator, evalPoly_scale, evalPoly_mul, Int.cast_ofNat]
  unfold triple
  field_simp
  ring

theorem cell_normalized_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (X Y Z : Poly) (hvalid : valid terms = true)
    (hc : polyNonneg (accumulate (rNumerator X Y Z) (tNumerator X Y Z) terms) = true) :
    let l := evalPoly x y L
    0 ≤ normalizedSum
      (rad (evalPoly x y X/(24*l)) (evalPoly x y Y/(24*l)) (evalPoly x y Z/(24*l)))
      (triple (evalPoly x y X/(24*l)) (evalPoly x y Y/(24*l)) (evalPoly x y Z/(24*l))) terms := by
  dsimp
  have hl : 0 < evalPoly x y L := by rw [eval_L]; positivity
  have h := evalPoly_nonneg hx hy hc
  rw [eval_accumulate, eval_R x y X Y Z hl.ne', eval_T x y X Y Z hl.ne', homogeneous_eq _ _ _ _ hvalid] at h
  exact nonneg_of_mul_nonneg_left h (pow_pos hl 24)
end
end KiwiLean.S0002.HomogeneousCell
