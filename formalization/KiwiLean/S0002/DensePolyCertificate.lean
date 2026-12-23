import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! List-based exact arithmetic, avoiding opaque Array iteration in kernel
reduction. Only the finite integer certificate requires computation. -/
namespace KiwiLean.S0002.DensePolyCertificate

abbrev Row := List ℤ
abbrev Poly := List Row

def addRow : Row → Row → Row
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addRow xs ys

def scaleRow (k : ℤ) : Row → Row := List.map (k * ·)

def mulRow : Row → Row → Row
  | [], _ => []
  | a :: as, b => addRow (scaleRow a b) (0 :: mulRow as b)

def addPoly : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => addRow x y :: addPoly xs ys

def scalePoly (k : ℤ) : Poly → Poly := List.map (scaleRow k)

def rowTimesPoly (r : Row) : Poly → Poly := List.map (mulRow r)

def mulPoly : Poly → Poly → Poly
  | [], _ => []
  | r :: rs, p => addPoly (rowTimesPoly r p) ([] :: mulPoly rs p)

def powPoly (p : Poly) : ℕ → Poly
  | 0 => [[1]]
  | n+1 => mulPoly p (powPoly p n)

noncomputable section

def evalRow (y : ℝ) : Row → ℝ
  | [] => 0
  | a :: as => (a : ℝ) + y * evalRow y as

def evalPoly (x y : ℝ) : Poly → ℝ
  | [] => 0
  | r :: rs => evalRow y r + x * evalPoly x y rs

@[simp] theorem evalRow_add (y : ℝ) (a b : Row) :
    evalRow y (addRow a b) = evalRow y a + evalRow y b := by
  induction a generalizing b with
  | nil => simp [addRow, evalRow]
  | cons a as ih =>
    cases b with
    | nil => simp [addRow, evalRow]
    | cons b bs => simp only [addRow, evalRow, Int.cast_add, ih]; ring

@[simp] theorem evalRow_scale (y : ℝ) (k : ℤ) (a : Row) :
    evalRow y (scaleRow k a) = (k : ℝ) * evalRow y a := by
  induction a with
  | nil => simp [scaleRow, evalRow]
  | cons a as ih => simp only [scaleRow, List.map_cons, evalRow, Int.cast_mul] at ih ⊢; rw [ih]; ring

@[simp] theorem evalRow_mul (y : ℝ) (a b : Row) :
    evalRow y (mulRow a b) = evalRow y a * evalRow y b := by
  induction a with
  | nil => simp [mulRow, evalRow]
  | cons a as ih => simp only [mulRow, evalRow_add, evalRow_scale, evalRow, Int.cast_zero, zero_add, ih]; ring

@[simp] theorem evalPoly_add (x y : ℝ) (a b : Poly) :
    evalPoly x y (addPoly a b) = evalPoly x y a + evalPoly x y b := by
  induction a generalizing b with
  | nil => simp [addPoly, evalPoly]
  | cons a as ih =>
    cases b with
    | nil => simp [addPoly, evalPoly]
    | cons b bs => simp only [addPoly, evalPoly, evalRow_add, ih]; ring

@[simp] theorem evalPoly_scale (x y : ℝ) (k : ℤ) (a : Poly) :
    evalPoly x y (scalePoly k a) = (k : ℝ) * evalPoly x y a := by
  induction a with
  | nil => simp [scalePoly, evalPoly]
  | cons a as ih => simp only [scalePoly, List.map_cons, evalPoly, evalRow_scale] at ih ⊢; rw [ih]; ring

@[simp] theorem evalPoly_rowTimes (x y : ℝ) (r : Row) (a : Poly) :
    evalPoly x y (rowTimesPoly r a) = evalRow y r * evalPoly x y a := by
  induction a with
  | nil => simp [rowTimesPoly, evalPoly]
  | cons a as ih => simp only [rowTimesPoly, List.map_cons, evalPoly, evalRow_mul] at ih ⊢; rw [ih]; ring

@[simp] theorem evalPoly_mul (x y : ℝ) (a b : Poly) :
    evalPoly x y (mulPoly a b) = evalPoly x y a * evalPoly x y b := by
  induction a with
  | nil => simp [mulPoly, evalPoly]
  | cons a as ih => simp only [mulPoly, evalPoly_add, evalPoly_rowTimes, evalPoly, evalRow, zero_add, ih]; ring

@[simp] theorem evalPoly_pow (x y : ℝ) (a : Poly) (n : ℕ) :
    evalPoly x y (powPoly a n) = evalPoly x y a ^ n := by
  induction n with
  | zero => simp [powPoly, evalPoly, evalRow]
  | succ n ih => simp [powPoly, ih, pow_succ, mul_comm]

/-- Boolean check is on finite integers, not real polynomials. -/
def rowNonneg (a : Row) : Bool := a.all (fun z => decide (0 ≤ z))
def polyNonneg (a : Poly) : Bool := a.all rowNonneg

theorem evalRow_nonneg {y : ℝ} (hy : 0 ≤ y) {a : Row} (ha : rowNonneg a = true) :
    0 ≤ evalRow y a := by
  induction a with
  | nil => simp [evalRow]
  | cons a as ih =>
    simp only [rowNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ha
    have hcast : 0 ≤ (a : ℝ) := by exact_mod_cast ha.1
    exact add_nonneg hcast (mul_nonneg hy (ih ha.2))

theorem evalPoly_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {a : Poly}
    (ha : polyNonneg a = true) : 0 ≤ evalPoly x y a := by
  induction a with
  | nil => simp [evalPoly]
  | cons a as ih =>
    simp only [polyNonneg, List.all_cons, Bool.and_eq_true] at ha
    exact add_nonneg (evalRow_nonneg hy ha.1) (mul_nonneg hx (ih ha.2))
end
end KiwiLean.S0002.DensePolyCertificate
