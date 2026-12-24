import KiwiLean.S0002.DensePolyCertificate
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Basic.Complex.Basic

/-! Concrete integer bivariate coefficient lists for the Laurent arithmetic.
Every operation is elementary and computable; its complex-valued Laurent
semantics is proved separately. The sign of the imaginary coordinate here
is conventional (i²=-1), matching the stereographic packed verifier. -/
namespace KiwiLean.S0002.DenseLaurent
open DensePolyCertificate LaurentPolynomial
abbrev Pair := Poly × Poly
abbrev Coeffs := List Pair
abbrev Λ := LaurentPolynomial ℂ

def zeroPair : Pair := ([],[])
def intPair (k : ℤ) : Pair := ([[k]],[])
def addPair (a b : Pair) : Pair := (addPoly a.1 b.1,addPoly a.2 b.2)
def negPair (a : Pair) : Pair := (scalePoly (-1) a.1,scalePoly (-1) a.2)
def mulPair (a b : Pair) : Pair :=
    (addPoly (mulPoly a.1 b.1) (scalePoly (-1) (mulPoly a.2 b.2)),
     addPoly (mulPoly a.1 b.2) (mulPoly a.2 b.1))
def scalePair (k : ℤ) (a : Pair) : Pair := (scalePoly k a.1,scalePoly k a.2)

def addList : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | a::as,b::bs => addPair a b::addList as bs

def scaleList (a : Pair) : Coeffs → Coeffs := List.map (mulPair a)
def mulList : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a::as,b => addList (scaleList a b) (zeroPair::mulList as b)

def pad (n : ℕ) (as : Coeffs) : Coeffs := List.replicate n zeroPair ++ as

structure Laurent where
  rad : ℕ
  cs : Coeffs

def constL (a : Pair) : Laurent := ⟨0,[a]⟩
def addL (a b : Laurent) : Laurent :=
  let r := max a.rad b.rad
  ⟨r,addList (pad (r-a.rad) a.cs) (pad (r-b.rad) b.cs)⟩
def mulL (a b : Laurent) : Laurent := ⟨a.rad+b.rad,mulList a.cs b.cs⟩
def scaleL (a : Pair) (b : Laurent) : Laurent := ⟨b.rad,scaleList a b.cs⟩
def powL (a : Laurent) : ℕ → Laurent
  | 0 => constL (intPair 1)
  | n+1 => mulL a (powL a n)

def atExponent : Coeffs → ℤ → Pair
  | [], _ => zeroPair
  | a::as, n => if n=0 then a else atExponent as (n-1)
def coeffL (a : Laurent) (m : ℤ) : Pair := atExponent a.cs (m+a.rad)

noncomputable section

def evalPair (x y : ℝ) (a : Pair) : ℂ := ⟨evalPoly x y a.1,evalPoly x y a.2⟩
@[simp] lemma eval_zeroPair (x y : ℝ) : evalPair x y zeroPair=0 := by apply Complex.ext <;> rfl
@[simp] lemma eval_intPair (x y : ℝ) (k : ℤ) : evalPair x y (intPair k)=(k:ℂ) := by
  apply Complex.ext <;> simp [evalPair,intPair,evalPoly,evalRow]
@[simp] lemma eval_addPair (x y : ℝ) (a b : Pair) : evalPair x y (addPair a b)=evalPair x y a+evalPair x y b := by
  apply Complex.ext <;> simp [evalPair,addPair]
@[simp] lemma eval_mulPair (x y : ℝ) (a b : Pair) : evalPair x y (mulPair a b)=evalPair x y a*evalPair x y b := by
  apply Complex.ext <;> simp [evalPair,mulPair,Complex.mul_re,Complex.mul_im]; ring

/-- Coefficients listed in ascending powers starting from power zero. -/
def evalList (x y : ℝ) : Coeffs → Λ
  | [] => 0
  | a::as => C (evalPair x y a)+T 1*evalList x y as

@[simp] lemma eval_addList (x y : ℝ) (a b : Coeffs) :
    evalList x y (addList a b)=evalList x y a+evalList x y b := by
  induction a generalizing b with
  | nil => simp [addList,evalList]
  | cons a as ih =>
    cases b with
    | nil => simp [addList,evalList]
    | cons b bs => simp only [addList,evalList,eval_addPair,map_add,ih];ring

@[simp] lemma eval_scaleList (x y : ℝ) (a : Pair) (b : Coeffs) :
    evalList x y (scaleList a b)=C (evalPair x y a)*evalList x y b := by
  induction b with
  | nil => simp [scaleList,evalList]
  | cons b bs ih => simp only [scaleList,List.map_cons,evalList,eval_mulPair,map_mul] at ih ⊢;rw [ih];ring

@[simp] lemma eval_mulList (x y : ℝ) (a b : Coeffs) :
    evalList x y (mulList a b)=evalList x y a*evalList x y b := by
  induction a with
  | nil => simp [mulList,evalList]
  | cons a as ih =>
    simp only [mulList,eval_addList,eval_scaleList,evalList,eval_zeroPair,map_zero,zero_add,ih]
    ring

@[simp] lemma eval_pad (x y : ℝ) (n : ℕ) (a : Coeffs) :
    evalList x y (pad n a)=T (n:ℤ)*evalList x y a := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    simp only [pad,List.replicate_succ,List.cons_append,evalList,eval_zeroPair,map_zero,zero_add]
    change T 1*evalList x y (pad n a)=_
    rw [ih,Nat.cast_succ,T_add];ring

def evalL (x y : ℝ) (a : Laurent) : Λ := T (-(a.rad:ℤ))*evalList x y a.cs

@[simp] lemma eval_constL (x y : ℝ) (a : Pair) : evalL x y (constL a)=C (evalPair x y a) := by
  simp [evalL,constL,evalList]

@[simp] lemma eval_mulL (x y : ℝ) (a b : Laurent) : evalL x y (mulL a b)=evalL x y a*evalL x y b := by
  simp only [evalL,mulL,eval_mulList,Nat.cast_add,neg_add_rev,T_add]
  ring

@[simp] lemma eval_scaleL (x y : ℝ) (a : Pair) (b : Laurent) : evalL x y (scaleL a b)=C (evalPair x y a)*evalL x y b := by
  simp only [evalL,scaleL,eval_scaleList];ring

@[simp] lemma eval_addL (x y : ℝ) (a b : Laurent) : evalL x y (addL a b)=evalL x y a+evalL x y b := by
  have hA : -(↑(max a.rad b.rad) : ℤ) + (↑(max a.rad b.rad-a.rad) : ℤ)= -(a.rad:ℤ) := by omega
  have hB : -(↑(max a.rad b.rad) : ℤ) + (↑(max a.rad b.rad-b.rad) : ℤ)= -(b.rad:ℤ) := by omega
  simp only [evalL,addL,eval_addList,eval_pad,mul_add,←mul_assoc,←T_add,hA,hB]

@[simp] lemma eval_powL (x y : ℝ) (a : Laurent) (n : ℕ) : evalL x y (powL a n)=evalL x y a^n := by
  induction n with
  | zero => simp [powL]
  | succ n ih => simp [powL,ih,pow_succ,mul_comm]

lemma neg_atExponent (a : Coeffs) {n : ℤ} (hn : n<0) : atExponent a n=zeroPair := by
  induction a generalizing n with
  | nil => rfl
  | cons a as ih => simp [atExponent,show n≠0 by omega,ih (show n-1<0 by omega)]

lemma coeff_evalList (x y : ℝ) (a : Coeffs) (m : ℤ) :
    (evalList x y a).coeff m=evalPair x y (atExponent a m) := by
  induction a generalizing m with
  | nil => simp [evalList,atExponent]
  | cons a as ih =>
    rw [evalList]
    change (C (evalPair x y a)).coeff m + (T 1*evalList x y as).coeff m = _
    rw [C_apply]
    have hT : (T 1 * evalList x y as).coeff m = (evalList x y as).coeff (m-1) := by
      simp only [T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
      congr 1 ; omega
    rw [hT,ih]
    by_cases h : m=0
    · subst m
      simp [atExponent]
      rw [neg_atExponent as (by norm_num : (-1:ℤ)<0),eval_zeroPair]
    · simp [atExponent,h]

theorem coeff_evalL (x y : ℝ) (a : Laurent) (m : ℤ) :
    (evalL x y a).coeff m=evalPair x y (coeffL a m) := by
  unfold evalL coeffL
  simp only [T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,neg_neg]
  rw [add_comm,coeff_evalList]

end
end KiwiLean.S0002.DenseLaurent
