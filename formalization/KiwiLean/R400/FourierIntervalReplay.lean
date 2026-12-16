module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# R400 §5: certified rectangular interval exponential

The integer endpoints and operations follow R400 `checks/general.py`:37–119
at Kiwi main fbd11aa70792ef21f83c97d8dd8155b7314b6ed3. A coordinate interval
contains x when scaling x by exactly 10^36 lands between its integer endpoints.
No sampling or floating-point accuracy assumption enters the soundness proof.
-/

namespace KiwiLean.R400.IntervalReplay

def scale : ℤ := 10 ^ 36

/-- Python's `-((-p)//q)` for the positive divisors used by the replay. -/
def up (p q : ℤ) : ℤ := -((-p) / q)

structure RealBox where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace RealBox

def rational (p : ℤ) (q : ℤ := 1) : RealBox :=
  ⟨p * scale / q, up (p * scale) q⟩

def add (a b : RealBox) : RealBox :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def neg (a : RealBox) : RealBox := ⟨-a.hi, -a.lo⟩

def sub (a b : RealBox) : RealBox := a.add b.neg

def products (a b : RealBox) : RealBox :=
  ⟨min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)),
    max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))⟩

def mul (a b : RealBox) : RealBox :=
  let corners := a.products b
  ⟨corners.lo / scale, up corners.hi scale⟩

def invPositive (a : RealBox) : RealBox :=
  ⟨scale * scale / a.hi, up (scale * scale) a.lo⟩

def magnitude (a : RealBox) : ℤ := max (-a.lo) a.hi

noncomputable section

def Contains (a : RealBox) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (a.hi : ℝ)

private theorem scale_pos : (0 : ℤ) < scale := by norm_num [scale]
private theorem scale_real_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast scale_pos

private theorem floor_mul_le (p q : ℤ) (positive : 0 < q) :
    p / q * q ≤ p :=
  Int.ediv_mul_le p positive.ne'

private theorem le_up_mul (p q : ℤ) (positive : 0 < q) :
    p ≤ up p q * q := by
  have bound := Int.ediv_mul_le (-p) positive.ne'
  unfold up
  rw [Int.neg_mul]
  omega

theorem rational_sound (p q : ℤ) (positive : 0 < q) :
    (rational p q).Contains ((p : ℝ) / (q : ℝ)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast positive
  unfold Contains rational
  rw [← mul_div_assoc]
  constructor
  · apply (le_div_iff₀ hq).2
    rw [mul_comm (scale : ℝ)]
    exact_mod_cast floor_mul_le (p * scale) q positive
  · apply (div_le_iff₀ hq).2
    rw [mul_comm (scale : ℝ)]
    exact_mod_cast le_up_mul (p * scale) q positive

theorem add_sound {a b : RealBox} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.add b).Contains (x + y) := by
  simp only [Contains, add, Int.cast_add, mul_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem neg_sound {a : RealBox} {x : ℝ} (hx : a.Contains x) : a.neg.Contains (-x) := by
  simp only [Contains, neg, Int.cast_neg, mul_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem sub_sound {a b : RealBox} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.sub b).Contains (x - y) := by
  rw [sub_eq_add_neg]
  exact add_sound hx (neg_sound hy)

private theorem linear_corners {l x h v : ℝ} (low : l ≤ x) (high : x ≤ h) :
    min (l * v) (h * v) ≤ x * v ∧ x * v ≤ max (l * v) (h * v) := by
  rcases le_total 0 v with nonneg | nonpos
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right low nonneg),
      (mul_le_mul_of_nonneg_right high nonneg).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right high nonpos),
      (mul_le_mul_of_nonpos_right low nonpos).trans (le_max_left _ _)⟩

private theorem fourCorners {l₁ x h₁ l₂ y h₂ : ℝ} (xlow : l₁ ≤ x) (xhigh : x ≤ h₁)
    (ylow : l₂ ≤ y) (yhigh : y ≤ h₂) :
    min (min (l₁ * l₂) (l₁ * h₂)) (min (h₁ * l₂) (h₁ * h₂)) ≤ x * y ∧
      x * y ≤ max (max (l₁ * l₂) (l₁ * h₂)) (max (h₁ * l₂) (h₁ * h₂)) := by
  have mid := linear_corners (v := y) xlow xhigh
  have left := linear_corners (v := l₁) ylow yhigh
  have right := linear_corners (v := h₁) ylow yhigh
  simp only [mul_comm _ l₁] at left
  simp only [mul_comm _ h₁] at right
  exact ⟨(le_min ((min_le_left _ _).trans left.1) ((min_le_right _ _).trans right.1)).trans mid.1,
    mid.2.trans (max_le (left.2.trans (le_max_left _ _)) (right.2.trans (le_max_right _ _)))⟩

/-- Each rounded product encloses the exact product even when either
interval crosses zero. The two directed roundings have opposite signs. -/
theorem mul_sound {a b : RealBox} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.mul b).Contains (x * y) := by
  let c := a.products b
  have enclosure : (c.lo : ℝ) ≤ ((scale : ℝ) * x) * ((scale : ℝ) * y) ∧
      ((scale : ℝ) * x) * ((scale : ℝ) * y) ≤ (c.hi : ℝ) := by
    simpa only [c, products, Int.cast_min, Int.cast_max, Int.cast_mul] using
      fourCorners hx.1 hx.2 hy.1 hy.2
  have lower : ((a.mul b).lo : ℝ) * (scale : ℝ) ≤ (c.lo : ℝ) := by
    change ((c.lo / scale : ℤ) : ℝ) * (scale : ℝ) ≤ (c.lo : ℝ)
    exact_mod_cast floor_mul_le c.lo scale scale_pos
  have upper : (c.hi : ℝ) ≤ ((a.mul b).hi : ℝ) * (scale : ℝ) := by
    change (c.hi : ℝ) ≤ (up c.hi scale : ℝ) * (scale : ℝ)
    exact_mod_cast le_up_mul c.hi scale scale_pos
  have reindex : ((scale : ℝ) * x) * ((scale : ℝ) * y) = (scale : ℝ) * (x * y) * (scale : ℝ) := by ring
  exact ⟨(mul_le_mul_iff_left₀ scale_real_pos).mp (lower.trans (enclosure.1.trans_eq reindex)),
    (mul_le_mul_iff_left₀ scale_real_pos).mp ((reindex.symm.le.trans enclosure.2).trans upper)⟩

theorem invPositive_sound {a : RealBox} {x : ℝ} (hx : a.Contains x) (positive : 0 < a.lo) :
    a.invPositive.Contains x⁻¹ := by
  have lo : (0 : ℝ) < a.lo := by exact_mod_cast positive
  have mid := lo.trans_le hx.1
  have hi : (0 : ℝ) < a.hi := mid.trans_le hx.2
  have xpos : 0 < x := by
    by_contra no
    exact mid.not_ge (mul_nonpos_of_nonneg_of_nonpos scale_real_pos.le (le_of_not_gt no))
  have floor : (a.invPositive.lo : ℝ) ≤
      ((scale : ℝ) * (scale : ℝ)) / (a.hi : ℝ) := by
    apply (le_div_iff₀ hi).2
    change (((scale * scale) / a.hi : ℤ) : ℝ) * (a.hi : ℝ) ≤ _
    exact_mod_cast floor_mul_le (scale * scale) a.hi (by exact_mod_cast hi)
  have ceil : ((scale : ℝ) * (scale : ℝ)) / (a.lo : ℝ) ≤ (a.invPositive.hi : ℝ) := by
    apply (div_le_iff₀ lo).2
    change _ ≤ (up (scale * scale) a.lo : ℝ) * (a.lo : ℝ)
    exact_mod_cast le_up_mul (scale * scale) a.lo positive
  have nn : (0 : ℝ) ≤ (scale : ℝ) * (scale : ℝ) := mul_nonneg scale_real_pos.le scale_real_pos.le
  have identity : ((scale : ℝ) * (scale : ℝ)) / ((scale : ℝ) * x) =
      (scale : ℝ) * x⁻¹ := by field_simp [scale_real_pos.ne']
  exact ⟨floor.trans ((div_le_div_of_nonneg_left nn mid hx.2).trans_eq identity),
    (identity.symm.le.trans (div_le_div_of_nonneg_left nn lo hx.1)).trans ceil⟩

theorem magnitude_sound {a : RealBox} {x : ℝ} (hx : a.Contains x) :
    (scale : ℝ) * |x| ≤ (a.magnitude : ℝ) := by
  have high : (scale : ℝ) * x ≤ (a.magnitude : ℝ) := by
    unfold magnitude
    exact hx.2.trans (by exact_mod_cast le_max_right (-a.lo) a.hi)
  have low : -(a.magnitude : ℝ) ≤ (scale : ℝ) * x := by
    have hc : (-(a.lo : ℝ)) ≤ (a.magnitude : ℝ) := by
      unfold magnitude
      exact_mod_cast le_max_left (-a.lo) a.hi
    have hc' := neg_le_neg hc
    exact (by simpa only [neg_neg] using hc' : -(a.magnitude : ℝ) ≤ (a.lo : ℝ)).trans hx.1
  simpa only [abs_mul, abs_of_nonneg scale_real_pos.le] using abs_le.mpr ⟨low, high⟩

end
end RealBox

structure Rectangle where
  re : RealBox
  im : RealBox
  deriving DecidableEq, Repr

namespace Rectangle

def real (p : ℤ) (q : ℤ := 1) : Rectangle :=
  ⟨RealBox.rational p q, RealBox.rational 0⟩

def ii : Rectangle := ⟨RealBox.rational 0, RealBox.rational 1⟩

def add (a b : Rectangle) : Rectangle := ⟨a.re.add b.re, a.im.add b.im⟩

def neg (a : Rectangle) : Rectangle := ⟨a.re.neg, a.im.neg⟩

def sub (a b : Rectangle) : Rectangle := a.add b.neg

def mul (a b : Rectangle) : Rectangle :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.re.mul b.im).add (a.im.mul b.re)⟩

def normSqBox (z : Rectangle) : RealBox :=
  (z.re.mul z.re).add (z.im.mul z.im)

def quotientCore (a b : Rectangle) : Rectangle :=
  let inverse := b.normSqBox.invPositive
  a.mul ⟨b.re.mul inverse, b.im.neg.mul inverse⟩

def divide (a b : Rectangle) : Except String Rectangle :=
  if 0 < b.normSqBox.lo then .ok (a.quotientCore b)
  else .error "nonpositive real interval divisor"

def magnitude (z : Rectangle) : ℤ := z.re.magnitude + z.im.magnitude

noncomputable section

def Contains (a : Rectangle) (z : ℂ) : Prop := a.re.Contains z.re ∧ a.im.Contains z.im

theorem real_sound (p q : ℤ) (positive : 0 < q) : (real p q).Contains ((p : ℂ) / (q : ℂ)) := by
  have x := RealBox.rational_sound p q positive
  have y := RealBox.rational_sound 0 1 (by decide)
  have castEq : ((p : ℂ) / (q : ℂ)) = (((p : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [castEq]
  simp only [Contains, real, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨x, by simpa only [Int.cast_zero, zero_div] using y⟩

theorem ii_sound : ii.Contains Complex.I := by
  exact ⟨by simpa [ii, Complex.I_re] using RealBox.rational_sound 0 1 (by decide),
    by simpa [ii, Complex.I_im] using RealBox.rational_sound 1 1 (by decide)⟩

theorem add_sound {a b : Rectangle} {x y : ℂ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.add b).Contains (x + y) := by
  simp only [Contains, add, Complex.add_re, Complex.add_im]
  exact ⟨RealBox.add_sound hx.1 hy.1, RealBox.add_sound hx.2 hy.2⟩

theorem neg_sound {a : Rectangle} {x : ℂ} (hx : a.Contains x) : a.neg.Contains (-x) := by
  simp only [Contains, neg, Complex.neg_re, Complex.neg_im]
  exact ⟨RealBox.neg_sound hx.1, RealBox.neg_sound hx.2⟩

theorem sub_sound {a b : Rectangle} {x y : ℂ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.sub b).Contains (x - y) := by
  rw [sub_eq_add_neg]
  exact add_sound hx (neg_sound hy)

theorem mul_sound {a b : Rectangle} {x y : ℂ} (hx : a.Contains x) (hy : b.Contains y) :
    (a.mul b).Contains (x * y) := by
  simp only [Contains, mul, Complex.mul_re, Complex.mul_im]
  exact ⟨RealBox.sub_sound (RealBox.mul_sound hx.1 hy.1) (RealBox.mul_sound hx.2 hy.2),
    RealBox.add_sound (RealBox.mul_sound hx.1 hy.2) (RealBox.mul_sound hx.2 hy.1)⟩

private theorem quotientCore_sound {a b : Rectangle} {x y : ℂ}
    (hx : a.Contains x) (hy : b.Contains y) (positive : 0 < b.normSqBox.lo) :
    (a.quotientCore b).Contains (x / y) := by
  let d := b.normSqBox
  have sumSq : d.Contains (Complex.normSq y) := by
    rw [Complex.normSq_apply]
    exact RealBox.add_sound (RealBox.mul_sound hy.1 hy.1) (RealBox.mul_sound hy.2 hy.2)
  have inv := RealBox.invPositive_sound sumSq positive
  have invY : (⟨b.re.mul d.invPositive, b.im.neg.mul d.invPositive⟩ : Rectangle).Contains y⁻¹ := by
    simp only [Contains, Complex.inv_re, Complex.inv_im, div_eq_mul_inv]
    exact ⟨RealBox.mul_sound hy.1 inv, RealBox.mul_sound (RealBox.neg_sound hy.2) inv⟩
  rw [div_eq_mul_inv]
  exact mul_sound hx invY

theorem divide_sound {a b result : Rectangle} {x y : ℂ}
    (hx : a.Contains x) (hy : b.Contains y) (accepted : a.divide b = .ok result) :
    result.Contains (x / y) := by
  unfold divide at accepted
  split at accepted
  next positive =>
    rw [← Except.ok.inj accepted]
    exact quotientCore_sound hx hy positive
  next bad => contradiction

theorem magnitude_sound {b : Rectangle} {z : ℂ} (h : b.Contains z) :
    (scale : ℝ) * ‖z‖ ≤ (b.magnitude : ℝ) := by
  have nonneg : 0 ≤ (scale : ℝ) := by norm_num [scale]
  calc
    _ ≤ (scale : ℝ) * (|z.re| + |z.im|) :=
      mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im z) nonneg
    _ ≤ _ := by
      rw [mul_add]
      simpa only [magnitude, Int.cast_add] using
        add_le_add (RealBox.magnitude_sound h.1) (RealBox.magnitude_sound h.2)

end
/-! ## The exact interval exponential of the replay -/

/-- The arithmetic recurses inward first, hence the actual rounded loop
uses divisors 35, 34, …, 1. These particular positive integer divisors
satisfy the generic complex division check by construction. -/
def horner (w : Rectangle) : ℕ → ℕ → Rectangle
  | _, 0 => real 1
  | j, m + 1 => (real 1).add
      (((horner w (j + 1) m).mul w).quotientCore (real (j + 1 : ℤ)))

def unitPad : Rectangle := ⟨⟨-1, 1⟩, ⟨-1, 1⟩⟩

def repeatedSquare (z : Rectangle) : ℕ → Rectangle
  | 0 => z
  | n + 1 =>
    let previous := repeatedSquare z n
    previous.mul previous

/-- A computable factorial for the fixed Taylor guard, with no external
native dependency in the replay. -/
def replayFactorial : ℕ → ℤ
  | 0 => 1
  | n + 1 => (n + 1 : ℤ) * replayFactorial n

/-- Outward rectangle for the complex exponential. The guard checks the
input rectangle's scaled L1 magnitude, not merely one corner. -/
def expBox (z : Rectangle) : Except String Rectangle :=
  if z.magnitude ≤ 64 * scale then
    let w := z.quotientCore (real 64)
    let polynomial := horner w 0 35
    if 3 * scale < replayFactorial 36 then
      .ok (repeatedSquare (polynomial.add unitPad) 6)
    else .error "Taylor allowance exceeds one interval unit"
  else .error "exponential argument outside certified rectangle range"

noncomputable section

private theorem scale_real_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

private theorem real_natCast_sound (n : ℕ) : (real (n : ℤ)).Contains (n : ℂ) := by
  simpa only [Int.cast_natCast, Int.cast_one, div_one] using real_sound (n : ℤ) 1 (by decide)

private def hornerValue (w : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | j, m + 1 => 1 + hornerValue w (j + 1) m * w / ((j + 1 : ℕ) : ℂ)

private theorem real_one_sound : (real 1).Contains 1 := by
  simpa only [Int.cast_one, div_one] using real_sound 1 1 (by decide)

private theorem integerBox (p : ℤ) : RealBox.rational p 1 = ⟨p * scale, p * scale⟩ := by
  simp only [RealBox.rational, Int.ediv_one, up, neg_neg]

private theorem integerBox_mul (p q : ℤ) :
    (RealBox.rational p 1).mul (RealBox.rational q 1) = RealBox.rational (p * q) 1 := by
  have sc : scale ≠ 0 := by norm_num [scale]
  simp only [integerBox, RealBox.mul, RealBox.products, min_self, max_self]
  rw [show (p * scale) * (q * scale) = (p * q * scale) * scale by ring, Int.mul_ediv_cancel _ sc]
  unfold up
  rw [← Int.neg_mul, Int.mul_ediv_cancel _ sc, neg_neg]

private theorem normSqBox_real (p : ℤ) :
    (real p 1).normSqBox = RealBox.rational (p * p) := by
  simp only [normSqBox, real]
  rw [integerBox_mul p p, integerBox_mul 0 0]
  simp only [zero_mul, integerBox, RealBox.add, add_zero]

private theorem positive_real_divisor (p : ℤ) (positive : 0 < p) :
    0 < (real p 1).normSqBox.lo := by
  rw [normSqBox_real, integerBox]
  exact Int.mul_pos (Int.mul_pos positive positive) (by norm_num [scale])

private theorem quotient_nat_sound {a : Rectangle} {x : ℂ} (contains : a.Contains x)
    (n : ℕ) (positive : 0 < n) :
    (a.quotientCore (real (n : ℤ))).Contains (x / (n : ℂ)) :=
  quotientCore_sound contains (real_natCast_sound n)
    (positive_real_divisor (n : ℤ) (by exact_mod_cast positive))

private theorem horner_sound {w : Rectangle} {z : ℂ} (contains : w.Contains z) (j m : ℕ) :
    (horner w j m).Contains (hornerValue z j m) := by
  induction m generalizing j with
  | zero =>
    rw [horner, hornerValue]
    exact real_one_sound
  | succ m ih =>
    rw [horner, hornerValue]
    have h := quotient_nat_sound (mul_sound (ih (j + 1)) contains) (j + 1) (by omega)
    exact add_sound real_one_sound (by simpa only [Nat.cast_add, Nat.cast_one] using h)

private def hornerTerm (z : ℂ) (j i : ℕ) : ℂ :=
  (j.factorial : ℂ) * z ^ i / ((j + i).factorial : ℂ)

private theorem hornerTerm_zero (z : ℂ) (j : ℕ) : hornerTerm z j 0 = 1 := by
  have nonzero : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  simp [hornerTerm, nonzero]

private theorem hornerTerm_shift (z : ℂ) (j i : ℕ) :
    hornerTerm z (j + 1) i * z / ((j + 1 : ℕ) : ℂ) = hornerTerm z j (i + 1) := by
  have index : j + 1 + i = j + (i + 1) := by omega
  have nonzero : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have f : ((j + (i + 1)).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  unfold hornerTerm
  rw [index, Nat.factorial_succ j, Nat.cast_mul, pow_succ]
  field_simp [nonzero, f]

private theorem hornerValue_eq (z : ℂ) (j m : ℕ) :
    hornerValue z j m = ∑ i ∈ Finset.range (m + 1), hornerTerm z j i := by
  induction m generalizing j with
  | zero => simp [hornerValue, hornerTerm_zero]
  | succ m ih =>
    rw [hornerValue, ih, Finset.sum_range_succ' (n := m + 1), hornerTerm_zero, Finset.sum_mul,
      Finset.sum_div, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => hornerTerm_shift z j i

private theorem hornerValue_35 (z : ℂ) :
    hornerValue z 0 35 = ∑ i ∈ Finset.range 36, z ^ i / (i.factorial : ℂ) := by
  rw [hornerValue_eq]
  simp only [hornerTerm, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.zero_add]

private theorem repeatedSquare_sound {box : Rectangle} {z : ℂ}
    (contains : box.Contains z) (n : ℕ) : (repeatedSquare box n).Contains (z ^ (2 ^ n)) := by
  induction n with
  | zero => simpa [repeatedSquare] using contains
  | succ n ih =>
    rw [repeatedSquare, pow_succ (2 : ℕ) n, pow_mul, pow_two]
    exact mul_sound ih ih

private theorem unitPad_real_sound {x : ℝ} (small : |x| ≤ 1 / (scale : ℝ)) :
    (⟨-1, 1⟩ : RealBox).Contains x := by
  have bound : |(scale : ℝ) * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg scale_real_pos.le]
    exact (mul_le_mul_of_nonneg_left small scale_real_pos.le).trans_eq (by field_simp [scale_real_pos.ne'])
  simpa only [RealBox.Contains, Int.cast_neg, Int.cast_one] using (abs_le.mp bound)

private theorem unitPad_sound {z : ℂ} (small : ‖z‖ ≤ 1 / (scale : ℝ)) : unitPad.Contains z :=
  ⟨unitPad_real_sound ((Complex.abs_re_le_norm z).trans small),
    unitPad_real_sound ((Complex.abs_im_le_norm z).trans small)⟩

private theorem factorial_room : 3 * scale < ((36 : ℕ).factorial : ℤ) := by decide

private theorem replayFactorial_eq (n : ℕ) : replayFactorial n = (n.factorial : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replayFactorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ih]

private theorem replayFactorial_room : 3 * scale < replayFactorial 36 :=
  (replayFactorial_eq 36).symm ▸ factorial_room

private theorem truncationError {w : ℂ} (within : ‖w‖ ≤ 1) :
    ‖Complex.exp w - hornerValue w 0 35‖ ≤ 1 / (scale : ℝ) := by
  have argument : ‖w‖ / ((36 : ℕ).succ : ℝ) ≤ 1 / 2 := by norm_num; linarith
  have taylor := Complex.exp_bound' (x := w) (n := 36) argument
  rw [hornerValue_35]
  refine taylor.trans ?_
  have fact : 0 < ((36 : ℕ).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos 36
  have room : (3 : ℝ) * (scale : ℝ) < ((36 : ℕ).factorial : ℝ) := by
    exact_mod_cast factorial_room
  calc
    _ ≤ 1 / ((36 : ℕ).factorial : ℝ) * 2 :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg w) within) fact.le) (by norm_num)
    _ = 2 / ((36 : ℕ).factorial : ℝ) := by ring
    _ ≤ _ := (div_le_div_iff₀ fact scale_real_pos).mpr (by linarith [scale_real_pos.le])

/-- The actual outward-rounded executable operation encloses `exp z`,
including both coordinates of the Taylor error and all six squarings. -/
theorem expBox_sound {input result : Rectangle} {z : ℂ} (contains : input.Contains z)
    (accepted : expBox input = .ok result) : result.Contains (Complex.exp z) := by
  by_cases fit : input.magnitude ≤ 64 * scale
  · let w := input.quotientCore (real 64)
    let polynomial := horner w 0 35
    have hw : w.Contains (z / 64) := quotient_nat_sound contains 64 (by decide)
    have poly : polynomial.Contains (hornerValue (z / 64) 0 35) := horner_sound hw 0 35
    have eq : repeatedSquare (polynomial.add unitPad) 6 = result := by
      unfold expBox at accepted
      rw [ite_eq_left fit, ite_eq_left replayFactorial_room] at accepted
      exact Except.ok.inj accepted
    have magR : (input.magnitude : ℝ) ≤ 64 * (scale : ℝ) := by exact_mod_cast fit
    have zNorm : ‖z‖ ≤ 64 :=
      (mul_le_mul_iff_right₀ scale_real_pos).mp
        ((magnitude_sound contains).trans (magR.trans_eq (mul_comm _ _)))
    have radius : ‖z / 64‖ ≤ 1 := by
      rw [norm_div, show ‖(64 : ℂ)‖ = 64 by norm_num, div_le_iff₀ (by norm_num)]
      simpa only [one_mul] using zNorm
    have tail := unitPad_sound (truncationError radius)
    have beforeSquaring := add_sound poly tail
    rw [add_sub_cancel] at beforeSquaring
    have afterSquaring := repeatedSquare_sound beforeSquaring 6
    rw [← eq]
    have value : Complex.exp (z / 64) ^ (2 ^ 6) = Complex.exp z := by
      rw [← Complex.exp_nat_mul]
      congr 1
      norm_num
      ring
    exact value ▸ afterSquaring
  · simp [expBox, fit] at accepted

end

end Rectangle

/-! ## The Machin enclosure and the actual Fourier phase weights -/

def atanTermBox (k : ℤ) (n : ℕ) : RealBox :=
  RealBox.rational ((-1 : ℤ) ^ n) ((2 * (n : ℤ) + 1) * k ^ (2 * n + 1))

def atanPartial (k : ℤ) : ℕ → RealBox
  | 0 => RealBox.rational 0
  | n + 1 => (atanPartial k n).add (atanTermBox k n)

/-- Adjacent, even/odd alternating partial sums, exactly as in the actual
`atan_recip` call. Both sums round each rational term outwards. -/
def atanReciprocal (k : ℤ) : RealBox :=
  ⟨(atanPartial k 32).lo, ((atanPartial k 32).add (RealBox.rational 1 (65 * k ^ 65))).hi⟩

def piBox : RealBox :=
  ((RealBox.rational 16).mul (atanReciprocal 5)).sub
    ((RealBox.rational 4).mul (atanReciprocal 239))

def thetaBox (j : ℤ) : RealBox :=
  piBox.mul (RealBox.rational (2 * j) 24)

def embedReal (a : RealBox) : Rectangle :=
  ⟨a, RealBox.rational 0⟩

/-- This is exactly the box exponential at `fourier`, line 183 of the
Python checker, with the angle from line 178. -/
def phaseBox (n j : ℤ) : Except String Rectangle :=
  Rectangle.expBox ((Rectangle.ii.neg.mul (Rectangle.real n)).mul (embedReal (thetaBox j)))

noncomputable section

open Filter
open scoped Topology

private def atanSize (x : ℝ) (i : ℕ) : ℝ :=
  x ^ (2 * i + 1) / ((2 * i + 1 : ℕ) : ℝ)

private theorem atanTermBox_sound (k : ℤ) (greater : 1 < k) (n : ℕ) :
    (atanTermBox k n).Contains ((-1 : ℝ) ^ n * atanSize ((k : ℝ)⁻¹) n) := by
  have positive : 0 < k := by omega
  have denPos : 0 < (2 * (n : ℤ) + 1) * k ^ (2 * n + 1) := by positivity
  have exactTerm := RealBox.rational_sound ((-1 : ℤ) ^ n)
    ((2 * (n : ℤ) + 1) * k ^ (2 * n + 1)) denPos
  have value : ((((-1 : ℤ) ^ n : ℤ) : ℝ) /
      (((2 * (n : ℤ) + 1) * k ^ (2 * n + 1) : ℤ) : ℝ)) =
        (-1 : ℝ) ^ n * atanSize ((k : ℝ)⁻¹) n := by
    unfold atanSize
    push_cast
    simp only [inv_pow, div_eq_mul_inv, mul_inv_rev]
  exact value ▸ exactTerm

private theorem atanPartial_sound (k : ℤ) (greater : 1 < k) (n : ℕ) :
    (atanPartial k n).Contains (∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * atanSize ((k : ℝ)⁻¹) i) := by
  induction n with
  | zero => simpa [atanPartial] using RealBox.rational_sound 0 1 (by decide)
  | succ n ih =>
    rw [atanPartial, Finset.sum_range_succ]
    exact RealBox.add_sound ih (atanTermBox_sound k greater n)

private theorem atanSize_anti {x : ℝ} (nonneg : 0 ≤ x) (small : x ≤ 1) : Antitone (atanSize x) := by
  refine antitone_nat_of_succ_le fun i => ?_
  have denom (j : ℕ) : 0 < ((2 * j + 1 : ℕ) : ℝ) := by positivity
  have d : ((2 * i + 1 : ℕ) : ℝ) ≤ ((2 * (i + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have p := pow_le_pow_of_le_one nonneg small (show 2 * i + 1 ≤ 2 * (i + 1) + 1 by omega)
  exact (div_le_div_of_nonneg_right p (denom (i + 1)).le).trans
    (div_le_div_of_nonneg_left (pow_nonneg nonneg _) (denom i) d)

private theorem atanPartial_33 (k : ℤ) :
    atanPartial k 33 = (atanPartial k 32).add (RealBox.rational 1 (65 * k ^ 65)) := by
  have tail : atanTermBox k 32 = RealBox.rational 1 (65 * k ^ 65) := by
    unfold atanTermBox
    have numerator : ((-1 : ℤ) ^ 32) = 1 := by norm_num
    have denominator : (2 * ((32 : ℕ) : ℤ) + 1) * k ^ (2 * (32 : ℕ) + 1) = 65 * k ^ 65 := by norm_num
    rw [numerator, denominator]
  change atanPartial k (32 + 1) = _
  rw [atanPartial, tail]

private theorem atan_adjacent_bounds {x : ℝ} (nonneg : 0 ≤ x) (small : x < 1) :
    (∑ i ∈ Finset.range 32, (-1 : ℝ) ^ i * atanSize x i) ≤ Real.arctan x ∧
      Real.arctan x ≤ ∑ i ∈ Finset.range 33, (-1 : ℝ) ^ i * atanSize x i := by
  have normLt : ‖x‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg nonneg] using small
  have series : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * atanSize x i)
      atTop (𝓝 (Real.arctan x)) := by
    simpa only [atanSize, mul_div_assoc] using (Real.hasSum_arctan (x := x) normLt).tendsto_sum_nat
  exact ⟨Antitone.alternating_series_le_tendsto series (atanSize_anti nonneg small.le) 16,
    Antitone.tendsto_le_alternating_series series (atanSize_anti nonneg small.le) 16⟩

attribute [local irreducible] atanPartial

theorem atanReciprocal_sound (k : ℤ) (greater : 1 < k) :
    (atanReciprocal k).Contains (Real.arctan ((k : ℝ)⁻¹)) := by
  let x := (k : ℝ)⁻¹
  have greaterR : 1 < (k : ℝ) := by exact_mod_cast greater
  have x0 : 0 ≤ x := inv_nonneg.mpr (by linarith)
  have x1 : x < 1 := inv_lt_one_of_one_lt₀ greaterR
  obtain ⟨lower, upper⟩ := atan_adjacent_bounds x0 x1
  have scaleNonneg : 0 ≤ (scale : ℝ) := by norm_num [scale]
  have even := atanPartial_sound k greater 32
  have odd := atanPartial_sound k greater 33
  unfold atanReciprocal RealBox.Contains
  rw [← atanPartial_33]
  change ((atanPartial k 32).lo : ℝ) ≤ (scale : ℝ) * Real.arctan x ∧
    (scale : ℝ) * Real.arctan x ≤ ((atanPartial k 33).hi : ℝ)
  exact ⟨even.1.trans (mul_le_mul_of_nonneg_left lower scaleNonneg),
    (mul_le_mul_of_nonneg_left upper scaleNonneg).trans odd.2⟩

theorem piBox_sound : piBox.Contains Real.pi := by
  have a := atanReciprocal_sound 5 (by decide)
  have b := atanReciprocal_sound 239 (by decide)
  have s16 : (RealBox.rational 16).Contains 16 := by
    simpa using RealBox.rational_sound 16 1 (by decide)
  have s4 : (RealBox.rational 4).Contains 4 := by
    simpa using RealBox.rational_sound 4 1 (by decide)
  have four := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  have piEq : 16 * Real.arctan (5 : ℝ)⁻¹ - 4 * Real.arctan (239 : ℝ)⁻¹ = Real.pi := by linarith
  rw [← piEq]
  exact RealBox.sub_sound (RealBox.mul_sound s16 a) (RealBox.mul_sound s4 b)

def angle (j : ℤ) : ℝ := Real.pi * ((2 * (j : ℝ)) / 24)

theorem thetaBox_sound (j : ℤ) : (thetaBox j).Contains (angle j) := by
  simpa only [thetaBox, angle, Int.cast_mul, Int.cast_ofNat] using
    RealBox.mul_sound piBox_sound (RealBox.rational_sound (2 * j) 24 (by decide))

private theorem embedReal_sound {a : RealBox} {x : ℝ} (h : a.Contains x) :
    (embedReal a).Contains (x : ℂ) := by
  have zero := RealBox.rational_sound 0 1 (by decide)
  simpa only [embedReal, Rectangle.Contains, Complex.ofReal_re, Complex.ofReal_im, Int.cast_zero,
    zero_div] using And.intro h (show (RealBox.rational 0).Contains 0 by simpa using zero)

/-- The computed phase box contains the actual complex multiplier at angle
(2\pi j/24), with the negative sign used by the discrete Fourier sum.
Neither the Machin enclosure nor any rounding is a premise. -/
theorem phaseBox_sound (n j : ℤ) {box : Rectangle} (accepted : phaseBox n j = .ok box) :
    box.Contains (Complex.exp (-Complex.I * (n : ℂ) * (angle j : ℂ))) := by
  have nBox : (Rectangle.real n).Contains (n : ℂ) := by
    simpa only [Int.cast_one, div_one] using Rectangle.real_sound n 1 (by decide)
  let argument := (Rectangle.ii.neg.mul (Rectangle.real n)).mul (embedReal (thetaBox j))
  have acceptedExp : argument.expBox = .ok box := accepted
  have membership : argument.Contains (-Complex.I * (n : ℂ) * (angle j : ℂ)) :=
    Rectangle.mul_sound (Rectangle.mul_sound (Rectangle.neg_sound Rectangle.ii_sound) nBox)
      (embedReal_sound (thetaBox_sound j))
  exact Rectangle.expBox_sound membership acceptedExp

end

/-! ## The two actual sample exponents: the modular parameter and nome -/

def lengthBox : RealBox :=
  ⟨(RealBox.rational 22924316695611776 (10 ^ 16)).lo,
    (RealBox.rational 22924316695611778 (10 ^ 16)).hi⟩

def rootSixBox : RealBox :=
  ⟨(RealBox.rational 24494897427831780 (10 ^ 16)).lo,
    (RealBox.rational 24494897427831782 (10 ^ 16)).hi⟩

def realDivide (a b : RealBox) : Except String RealBox :=
  if 0 < b.lo then .ok (a.mul b.invPositive)
  else .error "nonpositive real interval divisor"

def caseSign (t : ℕ) : ℤ := if t = 1 then 1 else -1

/-- The box for the first exponential in `sample`, lines 141–143. -/
def sampleU (t : ℕ) (j : ℤ) : Except String Rectangle :=
  match realDivide ((RealBox.rational (caseSign t)).mul lengthBox) piBox with
  | .error msg => .error msg
  | .ok s =>
    let alpha := Rectangle.ii.neg.mul (embedReal s)
    ((alpha.mul Rectangle.ii).mul (embedReal (thetaBox j))).expBox

def sampleTau (u : Rectangle) : Except String Rectangle :=
  match ((embedReal rootSixBox).mul (u.add Rectangle.ii)).divide (u.sub Rectangle.ii) with
  | .error msg => .error msg
  | .ok fraction => .ok ((Rectangle.real 3).add fraction)

/-- The box for the second exponential in `sample`, line 147. -/
def sampleNome (tau : Rectangle) : Except String Rectangle :=
  ((Rectangle.ii.mul (embedReal piBox)).mul tau).expBox

def sampleExponentPair (t : ℕ) (j : ℤ) : Except String (Rectangle × Rectangle) :=
  match sampleU t j with
  | .error msg => .error msg
  | .ok u =>
    match sampleTau u with
    | .error msg => .error msg
    | .ok tau =>
      match sampleNome tau with
      | .error msg => .error msg
      | .ok q => .ok (u, q)

/-- Same rectangular check on the moduli of the coordinates as line 148. -/
def nomeShort (z : Rectangle) : Bool :=
  decide (10000 * (z.re.magnitude ^ 2 + z.im.magnitude ^ 2) < 23 ^ 2 * scale ^ 2)

def twiceCoshAtEndpoint (x : ℤ) : Except String RealBox :=
  let v := embedReal ⟨x, x⟩
  match v.expBox with
  | .error msg => .error msg
  | .ok first =>
    match v.neg.expBox with
    | .error msg => .error msg
    | .ok second => .ok ((first.add second).re)

def checkLengthBracket : Except String Bool :=
  match twiceCoshAtEndpoint lengthBox.lo with
  | .error msg => .error msg
  | .ok lower =>
    match twiceCoshAtEndpoint lengthBox.hi with
    | .error msg => .error msg
    | .ok upper => .ok (decide (lower.hi < 10 * scale ∧ 10 * scale < upper.lo))

noncomputable section

private theorem scale_real_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

private theorem realDivide_sound {a b result : RealBox} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (accepted : realDivide a b = .ok result) :
    result.Contains (x / y) := by
  unfold realDivide at accepted
  split at accepted
  next positive =>
    rw [← Except.ok.inj accepted, div_eq_mul_inv]
    exact RealBox.mul_sound hx (RealBox.invPositive_sound hy positive)
  next bad => contradiction

theorem rootSixBox_sound : rootSixBox.Contains (Real.sqrt 6) := by
  have lo : (0 : ℝ) ≤ rootSixBox.lo := by exact_mod_cast (show 0 ≤ rootSixBox.lo by decide)
  have hi : (0 : ℝ) ≤ rootSixBox.hi := by exact_mod_cast (show 0 ≤ rootSixBox.hi by decide)
  have central : 0 ≤ (scale : ℝ) * Real.sqrt 6 := mul_nonneg scale_real_pos.le (Real.sqrt_nonneg _)
  have sq : ((scale : ℝ) * Real.sqrt 6) ^ 2 = 6 * (scale : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6), mul_comm]
  have low : (rootSixBox.lo : ℝ) ^ 2 ≤ 6 * (scale : ℝ) ^ 2 := by
    exact_mod_cast (show rootSixBox.lo ^ 2 ≤ (6 : ℤ) * scale ^ 2 by decide)
  have high : 6 * (scale : ℝ) ^ 2 ≤ (rootSixBox.hi : ℝ) ^ 2 := by
    exact_mod_cast (show (6 : ℤ) * scale ^ 2 ≤ rootSixBox.hi ^ 2 by decide)
  exact ⟨(pow_le_pow_iff_left₀ lo central (by decide : (2 : ℕ) ≠ 0)).mp (low.trans_eq sq.symm),
    (pow_le_pow_iff_left₀ central hi (by decide : (2 : ℕ) ≠ 0)).mp (sq.le.trans high)⟩

private theorem endpoint_sound (p : ℤ) :
    (⟨p, p⟩ : RealBox).Contains ((p : ℝ) / (scale : ℝ)) := by
  have h : (scale : ℝ) * ((p : ℝ) / (scale : ℝ)) = p := by field_simp [scale_real_pos.ne']
  simp [RealBox.Contains, h]

theorem twiceCoshAtEndpoint_sound (p : ℤ) {box : RealBox}
    (accepted : twiceCoshAtEndpoint p = .ok box) :
    box.Contains (2 * Real.cosh ((p : ℝ) / (scale : ℝ))) := by
  let v := embedReal ⟨p, p⟩
  let x : ℝ := (p : ℝ) / (scale : ℝ)
  have input : v.Contains (x : ℂ) := embedReal_sound (endpoint_sound p)
  change (match v.expBox with
    | Except.error msg => Except.error msg
    | Except.ok first =>
      match v.neg.expBox with
      | Except.error msg => Except.error msg
      | Except.ok second => Except.ok ((first.add second).re)) = Except.ok box at accepted
  split at accepted
  next msg bad => contradiction
  next first firstOK =>
    split at accepted
    next msg bad => contradiction
    next second secondOK =>
      have firstMem := Rectangle.expBox_sound input firstOK
      have secondMem := Rectangle.expBox_sound (Rectangle.neg_sound input) secondOK
      have result := (Rectangle.add_sound firstMem secondMem).1
      rw [← Except.ok.inj accepted]
      have h : ((Complex.exp (x : ℂ) + Complex.exp (-(x : ℂ))).re) = 2 * Real.cosh x := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
          ← Complex.ofReal_add, Complex.ofReal_re, Real.cosh_eq]
        ring
      exact h ▸ result

/-- The actual two exponential checks at lines 134–137 bracket any
nonnegative solution of `cosh ell = 5`. The two sides use opposite bounds. -/
theorem lengthBox_sound {ell : ℝ} (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    (accepted : checkLengthBracket = .ok true) : lengthBox.Contains ell := by
  unfold checkLengthBracket at accepted
  split at accepted
  next msg bad => contradiction
  next lower firstOK =>
    split at accepted
    next msg bad => contradiction
    next upper secondOK =>
      have bounds := of_decide_eq_true (Except.ok.inj accepted)
      let l : ℝ := (lengthBox.lo : ℝ) / (scale : ℝ)
      let u : ℝ := (lengthBox.hi : ℝ) / (scale : ℝ)
      have lo : 0 ≤ l := div_nonneg
        (by exact_mod_cast (show 0 ≤ lengthBox.lo by decide)) scale_real_pos.le
      have hi : 0 ≤ u := div_nonneg
        (by exact_mod_cast (show 0 ≤ lengthBox.hi by decide)) scale_real_pos.le
      have encodedLow : (lower.hi : ℝ) < 10 * (scale : ℝ) := by exact_mod_cast bounds.1
      have encodedHigh : 10 * (scale : ℝ) < (upper.lo : ℝ) := by exact_mod_cast bounds.2
      have lBound := (twiceCoshAtEndpoint_sound lengthBox.lo firstOK).2.trans_lt encodedLow
      have uBound := encodedHigh.trans_le (twiceCoshAtEndpoint_sound lengthBox.hi secondOK).1
      have Llt : Real.cosh l < Real.cosh ell := by
        have small := (mul_lt_mul_iff_right₀ scale_real_pos).mp
          (lBound.trans_eq (mul_comm (10 : ℝ) (scale : ℝ)))
        rw [value]
        linarith
      have Ult : Real.cosh ell < Real.cosh u := by
        have large := (mul_lt_mul_iff_right₀ scale_real_pos).mp
          ((mul_comm (scale : ℝ) (10 : ℝ)).le.trans_lt uBound)
        rw [value]
        linarith
      have llt : l < ell := by
        simpa only [abs_of_nonneg lo, abs_of_nonneg nonneg] using (Real.cosh_lt_cosh.mp Llt)
      have ult : ell < u := by
        simpa only [abs_of_nonneg hi, abs_of_nonneg nonneg] using (Real.cosh_lt_cosh.mp Ult)
      have left : (lengthBox.lo : ℝ) ≤ ell * (scale : ℝ) :=
        (div_le_iff₀ scale_real_pos).mp llt.le
      have right : ell * (scale : ℝ) ≤ (lengthBox.hi : ℝ) :=
        (le_div_iff₀ scale_real_pos).mp ult.le
      exact ⟨left.trans_eq (mul_comm _ _), (mul_comm _ _).le.trans right⟩

def exactAlpha (t : ℕ) (ell : ℝ) : ℂ :=
  -Complex.I * ((((caseSign t : ℤ) : ℝ) * ell / Real.pi : ℝ) : ℂ)

def exactU (t : ℕ) (ell : ℝ) (j : ℤ) : ℂ :=
  Complex.exp (exactAlpha t ell * Complex.I * (angle j : ℂ))

def exactTau (u : ℂ) : ℂ := 3 + (Real.sqrt 6 : ℂ) * (u + Complex.I) / (u - Complex.I)

def exactNome (tau : ℂ) : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) * tau)

theorem sampleU_sound (t : ℕ) (j : ℤ) {ell : ℝ} (lengthMem : lengthBox.Contains ell)
    {out : Rectangle} (accepted : sampleU t j = .ok out) :
    out.Contains (exactU t ell j) := by
  unfold sampleU at accepted
  split at accepted
  next msg bad => contradiction
  next s acceptedS =>
    have signMem : (RealBox.rational (caseSign t)).Contains (caseSign t : ℝ) := by
      simpa only [Int.cast_one, div_one] using RealBox.rational_sound (caseSign t) 1 (by decide)
    have scalarMem := realDivide_sound (RealBox.mul_sound signMem lengthMem) piBox_sound acceptedS
    have alphaMem := Rectangle.mul_sound (Rectangle.neg_sound Rectangle.ii_sound) (embedReal_sound scalarMem)
    exact Rectangle.expBox_sound
      (Rectangle.mul_sound (Rectangle.mul_sound alphaMem Rectangle.ii_sound)
        (embedReal_sound (thetaBox_sound j))) accepted

theorem sampleTau_sound {u out : Rectangle} {x : ℂ} (contains : u.Contains x)
    (accepted : sampleTau u = .ok out) : out.Contains (exactTau x) := by
  unfold sampleTau at accepted
  split at accepted
  next msg bad => contradiction
  next fraction hf =>
    have product := Rectangle.mul_sound (embedReal_sound rootSixBox_sound)
      (Rectangle.add_sound contains Rectangle.ii_sound)
    have denom := Rectangle.sub_sound contains Rectangle.ii_sound
    have quotient := Rectangle.divide_sound product denom hf
    have one : (Rectangle.real 3).Contains 3 := by
      simpa only [Int.cast_ofNat, Int.cast_one, div_one] using Rectangle.real_sound 3 1 (by decide)
    rw [← Except.ok.inj accepted]
    exact Rectangle.add_sound one quotient

theorem sampleNome_sound {tau q : Rectangle} {x : ℂ} (contains : tau.Contains x)
    (accepted : sampleNome tau = .ok q) : q.Contains (exactNome x) :=
  Rectangle.expBox_sound (Rectangle.mul_sound
    (Rectangle.mul_sound Rectangle.ii_sound (embedReal_sound piBox_sound)) contains) accepted

/-- The result has the actual first and second exponentials called at
each of the two cases and 24 input angles, before the theta quotient. -/
theorem sampleExponentPair_sound (t : ℕ) (j : ℤ) {ell : ℝ} (lengthMem : lengthBox.Contains ell)
    {out : Rectangle × Rectangle} (accepted : sampleExponentPair t j = .ok out) :
    out.1.Contains (exactU t ell j) ∧ out.2.Contains (exactNome (exactTau (exactU t ell j))) := by
  unfold sampleExponentPair at accepted
  split at accepted
  next msg bad => contradiction
  next u uAccepted =>
    split at accepted
    next msg bad => contradiction
    next tau tauAccepted =>
      split at accepted
      next msg bad => contradiction
      next q qAccepted =>
        have uSound := sampleU_sound t j lengthMem uAccepted
        rw [← Except.ok.inj accepted]
        exact ⟨uSound, sampleNome_sound (sampleTau_sound uSound tauAccepted) qAccepted⟩

/-- Use the executable two-sided length check, rather than a separate
trusted enclosure for the hyperbolic parameter. -/
theorem sampleExponentPair_sound_of_cosh (t : ℕ) (j : ℤ) {ell : ℝ} (nonneg : 0 ≤ ell)
    (value : Real.cosh ell = 5) (lengthAccepted : checkLengthBracket = .ok true)
    {out : Rectangle × Rectangle} (accepted : sampleExponentPair t j = .ok out) :
    out.1.Contains (exactU t ell j) ∧ out.2.Contains (exactNome (exactTau (exactU t ell j))) :=
  sampleExponentPair_sound t j (lengthBox_sound nonneg value lengthAccepted) accepted

theorem nomeShort_sound {box : Rectangle} {z : ℂ} (mem : box.Contains z)
    (accepted : nomeShort box = true) : ‖z‖ < 23 / 100 := by
  have h : (10000 : ℝ) * ((box.re.magnitude : ℝ) ^ 2 + (box.im.magnitude : ℝ) ^ 2) <
      23 ^ 2 * (scale : ℝ) ^ 2 := by
    exact_mod_cast of_decide_eq_true accepted
  have hRe := RealBox.magnitude_sound mem.1
  have hIm := RealBox.magnitude_sound mem.2
  have reNN := mul_nonneg scale_real_pos.le (abs_nonneg z.re)
  have imNN := mul_nonneg scale_real_pos.le (abs_nonneg z.im)
  have reSq := pow_le_pow_left₀ reNN hRe 2
  have imSq := pow_le_pow_left₀ imNN hIm 2
  have squared : (scale : ℝ) ^ 2 * ‖z‖ ^ 2 ≤
      (box.re.magnitude : ℝ) ^ 2 + (box.im.magnitude : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    rw [mul_pow, sq_abs] at reSq imSq
    nlinarith
  have cancel : ‖z‖ ^ 2 < (23 / 100 : ℝ) ^ 2 := by
    apply (mul_lt_mul_iff_right₀ (pow_pos scale_real_pos 2)).mp
    nlinarith
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by decide : (2 : ℕ) ≠ 0)).mp cancel

end

end KiwiLean.R400.IntervalReplay
