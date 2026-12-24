import KiwiLean.R404.RSWIncrement
import KiwiLean.R404.Dec24NolinPhysicalSquares
import KiwiLean.R404.Dec23StripWindowCore

/-! # Gluing strict inner boards under the Bernoulli site law

Removing the boundary subtracts two from each dimension. In the
coloured overlap square, swapping the axes turns a horizontal
crossing into the transverse crossing needed to join the two walks.
-/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect

open Set MeasureTheory KiwiLean.R398.Arm RectPivotal

private theorem padded_join (p : Set.Icc (0 : ℝ) 1) {n w v : ℕ}
    (hn : 0 < n) (hw : n ≤ w) (hv : n ≤ v) :
    (siteLaw p).real (core 0 0 (w + 2) (n + 2)) *
      ((siteLaw p).real (core 0 0 (v + 2) (n + 2)) *
       (siteLaw p).real (core 0 0 (n + 2) (n + 2))) ≤
    (siteLaw p).real (core 0 0 (w + (v - n) + 2) (n + 2)) := by
  let μ := siteLaw p
  let o : ℤ := 1 + ((w - n : ℕ) : ℤ)
  let E := horizontalRect 1 1 w n
  let F := horizontalRect o 1 v n
  let G := verticalRect o 1 n n
  have translated (x y : ℤ) (j : ℕ) :
      μ.real (core 0 0 (j + 2) (n + 2)) ≤ μ.real (horizontalRect x y j n) := by
    rw [← core_padded]
    exact core_lower_translate p _ _ _ _
  have connector : μ.real (core 0 0 (n + 2) (n + 2)) ≤ μ.real G :=
    (translated 0 0 n).trans (horizontal_to_vertical p o 1 n n)
  have fF := axisRectangle_finite o 1 v n
  have fG := axisRectangle_finite o 1 n n
  have lF := local_horizontalRect o 1 v n
  have lG := local_verticalRect o 1 n n
  have uF := upper_horizontalRect o 1 v n
  have uG := upper_verticalRect o 1 n n
  have right : μ.real (core 0 0 (v + 2) (n + 2)) *
      μ.real (core 0 0 (n + 2) (n + 2)) ≤ μ.real (F ∩ G) :=
    (mul_le_mul (translated o 1 v) connector measureReal_nonneg measureReal_nonneg).trans
      (rect_harris p fF fG uF uG lF lG)
  have sub : E ∩ (F ∩ G) ⊆ horizontalRect 1 1 (w + (v - n)) n :=
    fun _ h => horizontalRect_glue hn hw hv h.1 h.2.1 h.2.2
  have total := core_padded 1 1 (w + (v - n)) n
  rw [sub_self] at total
  rw [total]
  calc
    _ ≤ μ.real E * μ.real (F ∩ G) :=
      mul_le_mul (translated 1 1 w) right
        (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
    _ ≤ μ.real (E ∩ (F ∩ G)) :=
      rect_harris p (axisRectangle_finite 1 1 w n) (fF.union fG)
        (upper_horizontalRect 1 1 w n) (uF.inter uG)
        (local_horizontalRect 1 1 w n) (lF.inter lG)
    _ ≤ _ := measureReal_mono sub

/-- Every bias admits the same cut and join rules for boards of height at least three. -/
theorem core_inner_gluing :
    InnerGluing (fun (p : Set.Icc (0 : ℝ) 1) w n => (siteLaw p).real (core 0 0 w n)) := by
  constructor
  · intro p n w v hn hw hv
    exact measureReal_mono (core_subslab (by omega) le_rfl (by omega) le_rfl)
  · intro p n w v hn hw hv
    have join := padded_join p (n := n - 2) (w := w - 2) (v := v - 2)
      (by omega) (by omega) (by omega)
    rwa [show w - 2 + 2 = w by omega, show v - 2 + 2 = v by omega,
      show n - 2 + 2 = n by omega,
      show w - 2 + (v - 2 - (n - 2)) + 2 = w + (v - n) by omega] at join

#print axioms core_inner_gluing

end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock.Aspect
