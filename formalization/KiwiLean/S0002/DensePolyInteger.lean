import KiwiLean.S0002.DensePolyCertificate
import KiwiLean.S0002.PackedIdentity
import Mathlib.Tactic.Linarith

/-! Integer evaluation of the same checked dense list algebra. This enables
packed exact arithmetic without expanding symbolic polynomial coefficients
in the kernel. -/
namespace KiwiLean.S0002.DensePolyInteger
open DensePolyCertificate

def eval (x y : ℤ) (p : Poly) : ℤ := PackedIdentity.eval x (p.map (PackedIdentity.eval y))

@[simp] theorem eval_cons (x y : ℤ) (r : Row) (rs : Poly) :
    eval x y (r::rs)=PackedIdentity.eval y r+x*eval x y rs := rfl
@[simp] theorem eval_nil (x y : ℤ) : eval x y []=0 := rfl

@[simp] theorem row_add (y : ℤ) (a b : Row) :
    PackedIdentity.eval y (addRow a b)=PackedIdentity.eval y a+PackedIdentity.eval y b := by
  induction a generalizing b with
  | nil => simp [addRow,PackedIdentity.eval]
  | cons a as ih =>
    cases b with
    | nil => simp [addRow,PackedIdentity.eval]
    | cons b bs => simp only [addRow,PackedIdentity.eval,ih]; ring

@[simp] theorem row_scale (y k : ℤ) (a : Row) :
    PackedIdentity.eval y (scaleRow k a)=k*PackedIdentity.eval y a := by
  induction a with
  | nil => simp [scaleRow,PackedIdentity.eval]
  | cons a as ih => simp only [scaleRow,List.map_cons,PackedIdentity.eval] at ih ⊢;rw [ih];ring

@[simp] theorem row_mul (y : ℤ) (a b : Row) :
    PackedIdentity.eval y (mulRow a b)=PackedIdentity.eval y a*PackedIdentity.eval y b := by
  induction a with
  | nil => simp [mulRow,PackedIdentity.eval]
  | cons a as ih => simp only [mulRow,row_add,row_scale,PackedIdentity.eval,zero_add,ih];ring

@[simp] theorem poly_add (x y : ℤ) (a b : Poly) : eval x y (addPoly a b)=eval x y a+eval x y b := by
  induction a generalizing b with
  | nil => simp [addPoly]
  | cons a as ih =>
    cases b with
    | nil => simp [addPoly]
    | cons b bs => simp only [addPoly,eval_cons,row_add,ih];ring

@[simp] theorem poly_scale (x y k : ℤ) (a : Poly) : eval x y (scalePoly k a)=k*eval x y a := by
  induction a with
  | nil => simp [scalePoly]
  | cons a as ih => simp only [scalePoly,List.map_cons,eval_cons,row_scale] at ih ⊢;rw [ih];ring

@[simp] theorem poly_rowTimes (x y : ℤ) (r : Row) (a : Poly) :
    eval x y (rowTimesPoly r a)=PackedIdentity.eval y r*eval x y a := by
  induction a with
  | nil => simp [rowTimesPoly]
  | cons a as ih => simp only [rowTimesPoly,List.map_cons,eval_cons,row_mul] at ih ⊢;rw [ih];ring

@[simp] theorem poly_mul (x y : ℤ) (a b : Poly) : eval x y (mulPoly a b)=eval x y a*eval x y b := by
  induction a with
  | nil => simp [mulPoly]
  | cons a as ih => simp only [mulPoly,poly_add,poly_rowTimes,eval_cons,PackedIdentity.eval,zero_add,ih];ring

@[simp] theorem poly_pow (x y : ℤ) (a : Poly) (n : ℕ) : eval x y (powPoly a n)=eval x y a^n := by
  induction n with
  | zero => simp [powPoly,PackedIdentity.eval]
  | succ n ih => simp [powPoly,ih,pow_succ,mul_comm]

lemma zero_row_real (y : ℝ) (a : Row) (h : ∀ z ∈ a, z=0) : evalRow y a=0 := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    rw [evalRow,h a (by simp),Int.cast_zero,ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),mul_zero,add_zero]
lemma zero_poly_real (x y : ℝ) (a : Poly) (h : ∀ row ∈ a, ∀ z ∈ row,z=0) : evalPoly x y a=0 := by
  induction a with
  | nil => rfl
  | cons a as ih => rw [evalPoly,zero_row_real y a (h a (by simp)),ih (fun row hr => h row (List.mem_cons_of_mem _ hr)),mul_zero,add_zero]

/-- A checked packed equality implies an exact real polynomial identity;
width and digit bounds are explicit, not trusted as compiler output. -/
theorem packed_eq_real {B K : ℕ} (hB : 1<B) (p q : Poly)
    (hwidth : ∀ row ∈ addPoly p (scalePoly (-1) q), row.length≤K)
    (hdigits : ∀ row ∈ addPoly p (scalePoly (-1) q), ∀ z ∈ row,z.natAbs<B)
    (heq : eval (B^K:ℕ) B p=eval (B^K:ℕ) B q) :
    ∀ x y : ℝ, evalPoly x y p=evalPoly x y q := by
  have hz : eval (B^K:ℕ) B (addPoly p (scalePoly (-1) q))=0 := by rw [poly_add,poly_scale,heq]; ring
  intro x y
  have H := zero_poly_real x y _ (PackedIdentity.eval_matrix_zero hB _ hwidth hdigits hz)
  simp only [evalPoly_add,evalPoly_scale,Int.cast_neg,Int.cast_one,neg_one_mul] at H
  linarith

end KiwiLean.S0002.DensePolyInteger
