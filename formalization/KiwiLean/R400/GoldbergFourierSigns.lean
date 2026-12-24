import KiwiLean.R400.FourierIntervalReplay

/-!
# Exact sign symmetries of the original rounded Fourier phases

These are equalities of the stored integer rectangles, including every
floor and ceiling. They do not use periodicity of the real exponential,
which in general does not preserve an outward-rounded rectangle.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.FourierSigns

open IntervalReplay

private theorem realBox_ext {a b : RealBox} (low : a.lo = b.lo) (high : a.hi = b.hi) :
    a = b := by
  cases a
  cases b
  cases low
  cases high
  rfl

private theorem rectangle_ext {a b : Rectangle} (re : a.re = b.re) (im : a.im = b.im) :
    a = b := by
  cases a
  cases b
  cases re
  cases im
  rfl

private theorem rb_neg_neg (a : RealBox) : a.neg.neg = a := by
  apply realBox_ext <;> simp only [RealBox.neg, neg_neg]

private theorem rb_neg_add (a b : RealBox) : (a.add b).neg = a.neg.add b.neg := by
  apply realBox_ext <;> simp only [RealBox.neg, RealBox.add] <;> omega

private theorem rb_neg_sub (a b : RealBox) : a.neg.sub b.neg = (a.sub b).neg := by
  simp only [RealBox.sub, rb_neg_add, rb_neg_neg]

private theorem products_neg_left (a b : RealBox) : a.neg.products b = (a.products b).neg := by
  apply realBox_ext <;>
    simp only [RealBox.products, RealBox.neg, neg_mul, min_neg_neg, max_neg_neg, min_comm, max_comm]

private theorem products_neg_right (a b : RealBox) : a.products b.neg = (a.products b).neg := by
  apply realBox_ext <;>
    simp only [RealBox.products, RealBox.neg, mul_neg, min_neg_neg, max_neg_neg, min_comm, max_comm]

private theorem rb_neg_mul (a b : RealBox) : a.neg.mul b = (a.mul b).neg := by
  unfold RealBox.mul
  rw [products_neg_left]
  apply realBox_ext <;> simp only [RealBox.neg, up, neg_neg]

private theorem rb_mul_neg (a b : RealBox) : a.mul b.neg = (a.mul b).neg := by
  unfold RealBox.mul
  rw [products_neg_right]
  apply realBox_ext <;> simp only [RealBox.neg, up, neg_neg]

private theorem rb_rational_neg (p q : ℤ) : RealBox.rational (-p) q = (RealBox.rational p q).neg := by
  apply realBox_ext <;> simp only [RealBox.rational, RealBox.neg, up, neg_mul, neg_neg]

private theorem rb_magnitude_neg (a : RealBox) : a.neg.magnitude = a.magnitude := by
  simp only [RealBox.magnitude, RealBox.neg, neg_neg, max_comm]

private theorem box_neg_mul (a b : Rectangle) : a.neg.mul b = (a.mul b).neg := by
  apply rectangle_ext <;>
    simp only [Rectangle.neg, Rectangle.mul, rb_neg_mul, rb_neg_sub, rb_neg_add]

private theorem box_mul_neg (a b : Rectangle) : a.mul b.neg = (a.mul b).neg := by
  apply rectangle_ext <;>
    simp only [Rectangle.neg, Rectangle.mul, rb_mul_neg, rb_neg_sub, rb_neg_add]

private theorem box_real_neg (p q : ℤ) : Rectangle.real (-p) q = (Rectangle.real p q).neg := by
  apply rectangle_ext
  · exact rb_rational_neg p q
  · rfl

private theorem thetaBox_neg (j : ℤ) : thetaBox (-j) = (thetaBox j).neg := by
  unfold thetaBox
  rw [mul_neg, rb_rational_neg, rb_mul_neg]

private theorem embedReal_neg (z : RealBox) : embedReal z.neg = (embedReal z).neg := by
  apply rectangle_ext <;> rfl

/-- Reflect both endpoints of the imaginary interval in the real axis. -/
def mirror (z : Rectangle) : Rectangle := ⟨z.re, z.im.neg⟩

private theorem mirror_real (p q : ℤ) : mirror (Rectangle.real p q) = Rectangle.real p q := by
  apply rectangle_ext <;> rfl

private theorem mirror_embedReal (x : RealBox) : mirror (embedReal x) = embedReal x := by
  apply rectangle_ext <;> rfl

private theorem mirror_ii_neg : mirror Rectangle.ii.neg = Rectangle.ii.neg.neg := by decide +kernel

private theorem mirror_add (a b : Rectangle) : mirror (a.add b) = (mirror a).add (mirror b) := by
  apply rectangle_ext
  · rfl
  · exact rb_neg_add a.im b.im

private theorem mirror_mul (a b : Rectangle) : mirror (a.mul b) = (mirror a).mul (mirror b) := by
  apply rectangle_ext
  · simp only [mirror, Rectangle.mul, rb_neg_mul, rb_mul_neg, rb_neg_neg]
  · simp only [mirror, Rectangle.mul, rb_neg_mul, rb_mul_neg, rb_neg_add]

private theorem normSqBox_mirror (a : Rectangle) : (mirror a).normSqBox = a.normSqBox := by
  simp only [mirror, Rectangle.normSqBox, rb_neg_mul, rb_mul_neg, rb_neg_neg]

private theorem mirror_quotientCore (a b : Rectangle) :
    mirror (a.quotientCore b) = (mirror a).quotientCore (mirror b) := by
  unfold Rectangle.quotientCore
  rw [normSqBox_mirror, mirror_mul]
  have factor :
      mirror (⟨b.re.mul b.normSqBox.invPositive, b.im.neg.mul b.normSqBox.invPositive⟩ : Rectangle) =
      ⟨(mirror b).re.mul b.normSqBox.invPositive, (mirror b).im.neg.mul b.normSqBox.invPositive⟩ := by
    apply rectangle_ext
    · rfl
    · simp only [mirror, rb_neg_mul, rb_neg_neg]
  rw [factor]

private theorem mirror_horner (a : Rectangle) (j m : ℕ) :
    mirror (Rectangle.horner a j m) = Rectangle.horner (mirror a) j m := by
  induction m generalizing j with
  | zero => exact mirror_real 1 1
  | succ m ih =>
    simp only [Rectangle.horner, mirror_add, mirror_real, mirror_quotientCore, mirror_mul, ih]

private theorem mirror_square (a : Rectangle) (n : ℕ) :
    mirror (Rectangle.repeatedSquare a n) = Rectangle.repeatedSquare (mirror a) n := by
  induction n with
  | zero => rfl
  | succ n h => simp only [Rectangle.repeatedSquare, mirror_mul, h]

private theorem mirror_unitPad : mirror Rectangle.unitPad = Rectangle.unitPad := by decide +kernel

private theorem mirror_magnitude (a : Rectangle) : (mirror a).magnitude = a.magnitude := by
  simp only [mirror, Rectangle.magnitude, rb_magnitude_neg]

theorem expBox_mirror (a : Rectangle) :
    (mirror a).expBox = a.expBox.map mirror := by
  have values :
      mirror (Rectangle.repeatedSquare
        ((Rectangle.horner (a.quotientCore (Rectangle.real 64)) 0 35).add Rectangle.unitPad) 6) =
      Rectangle.repeatedSquare
        ((Rectangle.horner ((mirror a).quotientCore (Rectangle.real 64)) 0 35).add Rectangle.unitPad) 6 := by
    rw [mirror_square, mirror_add, mirror_horner, mirror_quotientCore, mirror_real, mirror_unitPad]
  unfold Rectangle.expBox
  rw [mirror_magnitude]
  by_cases size : a.magnitude ≤ 64 * scale
  · simp only [size, ↓reduceIte]
    by_cases enough : 3 * scale < Rectangle.replayFactorial 36
    · simp only [enough, ↓reduceIte]
      exact congrArg Except.ok values.symm
    · simp only [enough, ↓reduceIte]
      rfl
  · simp only [size, ↓reduceIte]
    rfl

private def phaseArgument (n j : ℤ) : Rectangle :=
  (Rectangle.ii.neg.mul (Rectangle.real n)).mul (embedReal (thetaBox j))

private theorem mirror_phaseArgument (n j : ℤ) : mirror (phaseArgument n j) = phaseArgument (-n) j := by
  unfold phaseArgument
  rw [mirror_mul, mirror_mul, mirror_ii_neg, mirror_real, mirror_embedReal]
  simp only [box_real_neg, box_neg_mul, box_mul_neg]

private theorem phaseArgument_sign_swap (n j : ℤ) : phaseArgument n (-j) = phaseArgument (-n) j := by
  unfold phaseArgument
  simp only [thetaBox_neg, embedReal_neg, box_real_neg, box_neg_mul, box_mul_neg]

/-- The old program's negative frequency gives the reflected old box. -/
theorem phaseBox_neg_mode (n j : ℤ) :
    phaseBox (-n) j = (phaseBox n j).map mirror := by
  change (phaseArgument (-n) j).expBox = (phaseArgument n j).expBox.map mirror
  exact (congrArg Rectangle.expBox (mirror_phaseArgument n j).symm).trans (expBox_mirror _)

/-- Reversing the sample index gives the same exact reflection. -/
theorem phaseBox_neg_index (n j : ℤ) :
    phaseBox n (-j) = (phaseBox n j).map mirror := by
  change (phaseArgument n (-j)).expBox = (phaseArgument n j).expBox.map mirror
  exact (congrArg Rectangle.expBox (phaseArgument_sign_swap n j)).trans (phaseBox_neg_mode n j)


private theorem zero_mul_boxR (b : RealBox) : (RealBox.rational 0).mul b = RealBox.rational 0 := by
  apply realBox_ext <;> simp [RealBox.mul, RealBox.products, RealBox.rational, up]

private theorem mul_zero_boxR (a : RealBox) : a.mul (RealBox.rational 0) = RealBox.rational 0 := by
  apply realBox_ext <;> simp [RealBox.mul, RealBox.products, RealBox.rational, up]

private theorem zero_mul_box (b : Rectangle) : (Rectangle.real 0).mul b = Rectangle.real 0 := by
  apply rectangle_ext <;>
    simp only [Rectangle.mul, Rectangle.real, zero_mul_boxR] <;> rfl

private theorem mul_zero_box (a : Rectangle) : a.mul (Rectangle.real 0) = Rectangle.real 0 := by
  apply rectangle_ext <;>
    simp only [Rectangle.mul, Rectangle.real, mul_zero_boxR] <;> rfl

theorem phaseBox_zero (j : ℤ) : phaseBox 0 j = phaseBox 0 0 := by
  have zeroArg (x : ℤ) : phaseArgument 0 x = Rectangle.real 0 := by
    unfold phaseArgument
    rw [mul_zero_box, zero_mul_box]
  exact congrArg Rectangle.expBox ((zeroArg j).trans (zeroArg 0).symm)

end KiwiLean.R400.FourierSigns

#print axioms KiwiLean.R400.FourierSigns.phaseBox_neg_mode
#print axioms KiwiLean.R400.FourierSigns.phaseBox_neg_index
