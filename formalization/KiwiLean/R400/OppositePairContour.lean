import KiwiLean.R400.LocalPunctureCircle

/-!
# R400: the actual outer loop is the product of two based positive lobes

For opposite real marks, freely deform the outer circle by changing its
radius at fixed angle to `2a |Re q|`. The new contour is the two touching
circles, both based at zero. Their exact concatenation follows from
`2 Re(q) q = 1 + q²` on the unit circle, not just from winding numbers.
-/

namespace KiwiLean.R400.OppositePairContour

open Complex Set unitInterval
open scoped Topology
open LambdaMarkedLoops MarkedWordWinding LocalPunctureCircle

noncomputable section

/-- The disk after removing the two actual opposite marks. -/
abbrev Source (a : ℝ) := {z : ℂ // ‖z‖ < 1 ∧ z ≠ -(a : ℂ) ∧ z ≠ (a : ℂ)}

/-- Take the initial angle at the positive imaginary axis, so the first
half circles the left mark and the second half the right mark. -/
def verticalTurn (u : I) : ℂ := Complex.I * positiveTurn u

theorem verticalTurn_continuous : Continuous verticalTurn :=
  continuous_const.mul positiveTurn_continuous

@[simp] theorem verticalTurn_zero : verticalTurn 0 = Complex.I := by
  simp [verticalTurn, positiveTurn_zero]

@[simp] theorem verticalTurn_one : verticalTurn 1 = Complex.I := by
  simp [verticalTurn, positiveTurn_one]

theorem verticalTurn_norm (u : I) : ‖verticalTurn u‖ = 1 := by
  rw [verticalTurn, norm_mul, Complex.norm_I, positiveTurn_norm, one_mul]

private theorem verticalTurn_real (u : I) :
    (verticalTurn u).re = -Real.sin (2 * Real.pi * (u : ℝ)) := by
  rw [verticalTurn, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  congr 1
  rw [positiveTurn, show (2 * (Real.pi : ℂ) * Complex.I) * ((u : ℝ) : ℂ)
      = ((2 * Real.pi * (u : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring_nf,
    Complex.exp_ofReal_mul_I_im]

private theorem verticalTurn_left (u : I) (h : (u : ℝ) ≤ 1/2) : (verticalTurn u).re ≤ 0 := by
  rw [verticalTurn_real, neg_nonpos]
  refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) u.2.1) ?_
  nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)]

private theorem verticalTurn_right (u : I) (h : 1/2 ≤ (u : ℝ)) : 0 ≤ (verticalTurn u).re := by
  rw [verticalTurn_real, ← Real.sin_two_pi_sub]
  refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
  · nlinarith only [u.2.2, Real.pi_pos]
  · nlinarith only [h, Real.pi_pos]

private theorem unit_real_mul (u : I) :
    (2 : ℂ) * ((verticalTurn u).re : ℂ) * verticalTurn u = 1 + verticalTurn u ^ 2 := by
  let q := verticalTurn u
  change (2 : ℂ) * (q.re : ℂ) * q = 1 + q ^ 2
  have cast : (2 : ℂ) * (q.re : ℂ) = ((2*q.re : ℝ) : ℂ) := by push_cast; rfl
  rw [cast, ← Complex.add_conj, add_mul, mul_comm (starRingEnd ℂ q) q,
    Complex.mul_conj', show ‖q‖ = 1 from verticalTurn_norm u]
  norm_num
  ring_nf

private theorem verticalTurn_sq_doubled (u v : I) (hv : (v : ℝ) = 2 * (u : ℝ)) :
    verticalTurn u ^ 2 = -positiveTurn v := by
  rw [verticalTurn, mul_pow, Complex.I_sq, neg_one_mul, positiveTurn, positiveTurn]
  congr 1
  rw [pow_two, ← Complex.exp_add, hv]
  push_cast
  ring_nf

private theorem verticalTurn_sq_second (u v : I) (hv : (v : ℝ) = 2 * (u : ℝ) - 1) :
    verticalTurn u ^ 2 = -positiveTurn v := by
  rw [verticalTurn, mul_pow, Complex.I_sq, neg_one_mul, positiveTurn, positiveTurn]
  congr 1
  rw [pow_two, ← Complex.exp_add]
  have converted : (2 * (Real.pi : ℂ) * Complex.I) * ((u : ℝ) : ℂ) +
      (2 * (Real.pi : ℂ) * Complex.I) * ((u : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((v : ℝ) : ℂ) + 2 * (Real.pi : ℂ) * Complex.I := by
    rw [hv]
    push_cast
    ring_nf
  rw [converted, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- Radial profile of the union of the two tangent circles. -/
def lobeRadius (a : ℝ) (u : I) : ℝ := 2 * a * |(verticalTurn u).re|

/-- Concrete square, before proving it stays in the punctured disk. -/
def radialSweep (a R : ℝ) (p : I × I) : ℂ :=
  (((1 - (p.1 : ℝ)) * R + (p.1 : ℝ) * lobeRadius a p.2 : ℝ) : ℂ) * verticalTurn p.2

theorem radialSweep_continuous (a R : ℝ) : Continuous (radialSweep a R) := by
  have t : Continuous (fun p : I × I => verticalTurn p.2) :=
    verticalTurn_continuous.comp continuous_snd
  have s : Continuous (fun p : I × I => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have re : Continuous (fun p : I × I => (verticalTurn p.2).re) := Complex.continuous_re.comp t
  exact (Complex.continuous_ofReal.comp
    (((continuous_const.sub s).mul continuous_const).add
      (s.mul (continuous_const.mul re.abs)))).mul t

theorem radialSweep_edges (a R : ℝ) (s : I) : radialSweep a R (s,0) = radialSweep a R (s,1) := by
  simp [radialSweep, lobeRadius]

theorem radialSweep_start (a R : ℝ) (u : I) :
    radialSweep a R (0,u) = (R : ℂ) * verticalTurn u := by
  simp [radialSweep]

theorem radialSweep_finish_left (a : ℝ) (u v : I) (hv : (v : ℝ) = 2 * (u : ℝ))
    (h : (u : ℝ) ≤ 1/2) :
    ∀ R : ℝ, radialSweep a R (1,u) = -(a : ℂ) + (a : ℂ) * positiveTurn v := by
  intro R
  have last : radialSweep a R (1,u) = (lobeRadius a u : ℂ) * verticalTurn u := by
    simp [radialSweep]
  rw [last, lobeRadius, abs_of_nonpos (verticalTurn_left u h)]
  push_cast
  calc
    _ = -(a : ℂ) * ((2 : ℂ) * ((verticalTurn u).re : ℂ) * verticalTurn u) := by ring_nf
    _ = _ := by rw [unit_real_mul, verticalTurn_sq_doubled u v hv]; ring_nf

theorem radialSweep_finish_right (a : ℝ) (u v : I) (hv : (v : ℝ) = 2 * (u : ℝ) - 1)
    (h : 1/2 ≤ (u : ℝ)) :
    ∀ R : ℝ, radialSweep a R (1,u) = (a : ℂ) - (a : ℂ) * positiveTurn v := by
  intro R
  have last : radialSweep a R (1,u) = (lobeRadius a u : ℂ) * verticalTurn u := by
    simp [radialSweep]
  rw [last, lobeRadius, abs_of_nonneg (verticalTurn_right u h)]
  push_cast
  calc
    _ = (a : ℂ) * ((2 : ℂ) * ((verticalTurn u).re : ℂ) * verticalTurn u) := by ring_nf
    _ = _ := by rw [unit_real_mul, verticalTurn_sq_second u v hv]; ring_nf

/-- On real rays the entire interpolation has radius > a, and on
nonreal rays neither real puncture can be met. -/
theorem radialSweep_avoids {a R : ℝ} (ha : 0 < a) (outside : a < R) (inDisk : R < 1)
    (lobesFit : 2 * a < 1) (p : I × I) :
    ‖radialSweep a R p‖ < 1 ∧
      radialSweep a R p ≠ -(a : ℂ) ∧ radialSweep a R p ≠ (a : ℂ) := by
  let t : ℝ := (p.1 : ℝ)
  let q := verticalTurn p.2
  let r := (1-t)*R + t*lobeRadius a p.2
  have t₀ : 0 ≤ t := p.1.2.1
  have t₁ : t ≤ 1 := p.1.2.2
  have leftNonnegative := sub_nonneg.mpr t₁
  have r₀ : 0 ≤ r := add_nonneg (mul_nonneg leftNonnegative (ha.trans outside).le)
    (mul_nonneg t₀ (by unfold lobeRadius; positivity))
  have normSweep : ‖radialSweep a R p‖ = r := by
    change ‖(r : ℂ) * q‖ = r
    rw [norm_mul, verticalTurn_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r₀]
  have capLobe : lobeRadius a p.2 ≤ 2*a := by
    have vnorm : ‖q‖ = 1 := verticalTurn_norm p.2
    have vα : |q.re| ≤ 1 := (Complex.abs_re_le_norm q).trans_eq vnorm
    simpa only [lobeRadius, q, mul_one] using mul_le_mul_of_nonneg_left vα (by positivity : 0 ≤ 2*a)
  have capRadius : r ≤ max R (2*a) := by
    have l := mul_le_mul_of_nonneg_left (le_max_left R (2*a)) leftNonnegative
    have h := mul_le_mul_of_nonneg_left (capLobe.trans (le_max_right R (2*a))) t₀
    change (1-t)*R + t*lobeRadius a p.2 ≤ _
    linarith only [l, h]
  have onAxis (axis : |q.re| = 1) : a < r := by
    let lower := min R (2*a)
    have above : a < lower := lt_min outside (by linarith only [ha])
    have l := mul_le_mul_of_nonneg_left (min_le_left R (2*a)) leftNonnegative
    have h := mul_le_mul_of_nonneg_left (min_le_right R (2*a)) t₀
    have radius : r = (1-t)*R + t*(2*a) := by
      change (1-t)*R + t*(2*a*|q.re|) = _
      rw [axis, mul_one]
    rw [radius]
    linarith only [l, h, above]
  have rAt (eq : ‖radialSweep a R p‖ = a) : r = a := normSweep.symm.trans eq
  have cancel (s : ℂ) (eq : radialSweep a R p = (a : ℂ) * s) (ra : r = a) : q = s := by
    change (r : ℂ) * q = _ at eq
    rw [ra] at eq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne') eq
  refine ⟨normSweep ▸ capRadius.trans_lt (max_lt inDisk lobesFit), ?_, ?_⟩
  · intro hit
    have ra : r = a := rAt (by rw [hit, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha])
    have qNeg : q = -1 := cancel (-1) (by simpa using hit) ra
    have bad := onAxis (by simp [qNeg])
    exact (lt_irrefl _ (ra ▸ bad))
  · intro hit
    have ra : r = a := rAt (by rw [hit, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha])
    have qPos : q = 1 := cancel 1 (by simpa using hit) ra
    have bad := onAxis (by simp [qPos])
    exact (lt_irrefl _ (ra ▸ bad))

/-- Once any one path is mapped to the target, the two tangent lobes
have the same genuine basepoint, the origin. -/
def origin {a : ℝ} (ha : 0 < a) : Source a :=
  ⟨0, by norm_num [Complex.ofReal_ne_zero.mpr ha.ne', Ne.symm (Complex.ofReal_ne_zero.mpr ha.ne')]⟩

private theorem tangent_left_mem {a : ℝ} (ha : 0 < a) (fit : 2*a < 1) (u : I) :
    ‖-(a : ℂ) + (a : ℂ) * positiveTurn u‖ < 1 ∧
      -(a : ℂ) + (a : ℂ) * positiveTurn u ≠ -(a : ℂ) ∧
      -(a : ℂ) + (a : ℂ) * positiveTurn u ≠ (a : ℂ) := by
  let t : I := ⟨(u : ℝ)/2, ⟨div_nonneg u.2.1 (by norm_num), by linarith only [u.2.2]⟩⟩
  have scaling : (u : ℝ) = 2 * (t : ℝ) := by dsimp [t]; ring_nf
  have early : (t : ℝ) ≤ 1/2 := by dsimp [t]; linarith only [u.2.2]
  have h := radialSweep_avoids ha (R := 2*a) (by linarith only [ha]) fit fit (1,t)
  rwa [radialSweep_finish_left a t u scaling early] at h

private theorem tangent_right_mem {a : ℝ} (ha : 0 < a) (fit : 2*a < 1) (u : I) :
    ‖(a : ℂ) - (a : ℂ) * positiveTurn u‖ < 1 ∧
      (a : ℂ) - (a : ℂ) * positiveTurn u ≠ -(a : ℂ) ∧
      (a : ℂ) - (a : ℂ) * positiveTurn u ≠ (a : ℂ) := by
  let t : I := ⟨((u : ℝ)+1)/2, ⟨div_nonneg (add_nonneg u.2.1 zero_le_one) (by norm_num), by linarith only [u.2.2]⟩⟩
  have scaling : (u : ℝ) = 2 * (t : ℝ) - 1 := by dsimp [t]; ring_nf
  have late : 1/2 ≤ (t : ℝ) := by dsimp [t]; linarith only [u.2.1]
  have h := radialSweep_avoids ha (R := 2*a) (by linarith only [ha]) fit fit (1,t)
  rwa [radialSweep_finish_right a t u scaling late] at h

def leftLobe {a : ℝ} (ha : 0 < a) (fit : 2*a < 1) : Path (origin ha) (origin ha) where
  toFun u := ⟨-(a : ℂ) + (a : ℂ) * positiveTurn u, tangent_left_mem ha fit u⟩
  continuous_toFun := (continuous_const.add (continuous_const.mul positiveTurn_continuous)).subtype_mk _
  source' := by apply Subtype.ext; simp [origin, positiveTurn_zero]
  target' := by apply Subtype.ext; simp [origin, positiveTurn_one]

def rightLobe {a : ℝ} (ha : 0 < a) (fit : 2*a < 1) : Path (origin ha) (origin ha) where
  toFun u := ⟨(a : ℂ) - (a : ℂ) * positiveTurn u, tangent_right_mem ha fit u⟩
  continuous_toFun := (continuous_const.sub (continuous_const.mul positiveTurn_continuous)).subtype_mk _
  source' := by apply Subtype.ext; simp [origin, positiveTurn_zero]
  target' := by apply Subtype.ext; simp [origin, positiveTurn_one]

theorem leftLobe_read {a : ℝ} (ha : 0 < a) (fit : 2*a < 1) (u : I) :
    (leftLobe ha fit u : ℂ) = -(a : ℂ) + (a : ℂ) * positiveTurn u := rfl

theorem rightLobe_read {a : ℝ} (ha : 0 < a) (fit : 2*a < 1) (u : I) :
    (rightLobe ha fit u : ℂ) = (a : ℂ) - (a : ℂ) * positiveTurn u := rfl

/-- View the entire square in the real twice-punctured source. -/
def radialSquare {a R : ℝ} (ha : 0 < a) (outside : a<R) (hr : R<1) (fit : 2*a<1) :
    C(I × I, Source a) :=
  ⟨fun p => ⟨radialSweep a R p, radialSweep_avoids ha outside hr fit p⟩,
    (radialSweep_continuous a R).subtype_mk _⟩

def outerBase {a R : ℝ} (ha : 0 < a) (outside : a<R) (hr : R<1) (fit : 2*a<1) : Source a :=
  radialSquare ha outside hr fit (0,0)

def outerLoop {a R : ℝ} (ha : 0 < a) (outside : a<R) (hr : R<1) (fit : 2*a<1) :
    Path (outerBase ha outside hr fit) (outerBase ha outside hr fit) :=
  squareLoop (radialSquare ha outside hr fit)
    (fun s => Subtype.ext (radialSweep_edges a R s)) 0

theorem outerLoop_read {a R : ℝ} (ha : 0 < a) (outside : a<R) (hr : R<1) (fit : 2*a<1) (u : I) :
    (outerLoop ha outside hr fit u : ℂ) = (R : ℂ) * verticalTurn u :=
  radialSweep_start a R u

/-- Exact free homotopy from the outer contour to the product of the
two tangent *based* positive loops, with no relative conjugator erased. -/
def outer_free_based_lobes {a R : ℝ} (ha : 0 < a) (outside : a<R) (hr : R<1) (fit : 2*a<1) :
    ClosedLoopHomotopy (outerLoop ha outside hr fit) ((leftLobe ha fit).trans (rightLobe ha fit)) := by
  refine closedLoopHomotopyFromSquare (radialSquare ha outside hr fit) (fun _ => rfl) ?_
    (fun s => Subtype.ext (radialSweep_edges a R s))
  intro u
  rw [Path.trans_apply]
  split_ifs with early
  · apply Subtype.ext
    exact radialSweep_finish_left a u _ rfl early R
  · apply Subtype.ext
    exact radialSweep_finish_right a u _ rfl (not_le.mp early).le R

/-- Continuous rotation used to keep the exact original outer phase
when passing to the vertical starting point of the slit contour. -/
def spin (angle : ℝ) (s : I) : ℂ :=
  Complex.exp ((angle : ℂ) * ((s : ℝ) : ℂ) * Complex.I)

theorem spin_continuous (angle : ℝ) : Continuous (spin angle) := by
  unfold spin
  fun_prop

theorem spin_norm (angle : ℝ) (s : I) : ‖spin angle s‖ = 1 := by
  rw [spin, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem spin_zero (angle : ℝ) : spin angle 0 = 1 := by simp [spin]

theorem spin_one_half_pi : spin (Real.pi/2) 1 = Complex.I := by
  simp [spin]

theorem spin_one_pi : spin Real.pi 1 = -1 := by
  simp [spin]

private def phaseChange {a R : ℝ} (ha : 0<a) (outside : a<R) (hr : R<1) :
    C(I × I, Source a) := by
  let Z := fun p : I × I => (R : ℂ) * (spin (Real.pi/2) p.1 * positiveTurn p.2)
  have normZ (p : I × I) : ‖Z p‖ = R := by
    simp only [Z, norm_mul, spin_norm, positiveTurn_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (ha.trans outside)]
  refine ⟨fun p => ⟨Z p, (normZ p).trans_lt hr, ?_, ?_⟩, ?_⟩
  · intro h
    have n := congrArg (fun z : ℂ => ‖z‖) h
    rw [normZ, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at n
    exact outside.ne n.symm
  · intro h
    have n := congrArg (fun z : ℂ => ‖z‖) h
    rw [normZ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at n
    exact outside.ne n.symm
  · exact (continuous_const.mul (((spin_continuous _).comp continuous_fst).mul
      (positiveTurn_continuous.comp continuous_snd))).subtype_mk _

private theorem phaseChange_closed {a R : ℝ} (ha : 0<a) (outside : a<R) (hr : R<1) (s : I) :
    phaseChange ha outside hr (s,0) = phaseChange ha outside hr (s,1) := by
  apply Subtype.ext
  change (R : ℂ) * (spin (Real.pi/2) s * positiveTurn 0) =
    (R : ℂ) * (spin (Real.pi/2) s * positiveTurn 1)
  rw [positiveTurn_zero, positiveTurn_one]

def positiveOuterBase {a R : ℝ} (ha : 0<a) (outside : a<R) (hr : R<1) : Source a :=
  phaseChange ha outside hr (0,0)

def positiveOuterLoop {a R : ℝ} (ha : 0<a) (outside : a<R) (hr : R<1) :
    Path (positiveOuterBase ha outside hr) (positiveOuterBase ha outside hr) :=
  squareLoop (phaseChange ha outside hr) (phaseChange_closed ha outside hr) 0

/-- This is the radius-`R` circle at the original starting angle zero. -/
theorem positiveOuterLoop_read {a R : ℝ} (ha : 0<a) (outside : a<R) (hr : R<1) (u : I) :
    (positiveOuterLoop ha outside hr u : ℂ) = (R : ℂ) * positiveTurn u := by
  change (R : ℂ) * (spin (Real.pi/2) 0 * positiveTurn u) = _
  rw [spin_zero, one_mul]

/-- Same based lobe product for the uniquely prescribed positive
circle with initial point (R), not an assumed choice of outer phase. -/
def positive_outer_free_based_lobes {a R : ℝ} (ha : 0<a) (outside : a<R)
    (hr : R<1) (fit : 2*a<1) :
    ClosedLoopHomotopy (positiveOuterLoop ha outside hr) ((leftLobe ha fit).trans (rightLobe ha fit)) := by
  have last (u : I) : phaseChange ha outside hr (1,u) = outerLoop ha outside hr fit u := by
    apply Subtype.ext
    rw [outerLoop_read]
    change (R : ℂ) * (spin (Real.pi/2) 1 * positiveTurn u) = _
    rw [spin_one_half_pi, verticalTurn]
  exact (closedLoopHomotopyFromSquare (phaseChange ha outside hr)
    (fun _ => rfl) last (phaseChange_closed ha outside hr)).trans
    (outer_free_based_lobes ha outside hr fit)

/-- Every map of the punctured source takes the actual outer circle to
a loop freely homotopic to the product at its one common basepoint. -/
def map_outer_free_based_lobes {X : Type*} [TopologicalSpace X] {a R : ℝ}
    (ha : 0 < a) (outside : a<R) (hr : R<1) (fit : 2*a<1) (F : C(Source a, X)) :
    ClosedLoopHomotopy ((positiveOuterLoop ha outside hr).map F.continuous)
      (((leftLobe ha fit).map F.continuous).trans ((rightLobe ha fit).map F.continuous)) := by
  let H := positive_outer_free_based_lobes ha outside hr fit
  refine closedLoopHomotopyFromSquare (F.comp H.toContinuousMap)
    (fun u => congrArg F (H.apply_zero u)) ?_ (fun s => congrArg F (H.prop s))
  intro u
  rw [← Path.map_trans]
  exact congrArg F (H.apply_one u)

end
end KiwiLean.R400.OppositePairContour
