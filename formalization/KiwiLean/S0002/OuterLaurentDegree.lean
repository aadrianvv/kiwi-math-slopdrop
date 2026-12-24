import KiwiLean.S0002.OuterPolynomial
import KiwiLean.S0002.DenseLaurentBounds

/-! True degree in the outer variable after evaluating the inner one.
This avoids the inflated physical list width caused by padding zeroes. -/
namespace KiwiLean.S0002.OuterLaurentDegree
noncomputable section
open DenseLaurent DensePolyCertificate OuterPolynomial

def degP (y : ℤ) (a : Pair) : ℕ := max (deg y a.1) (deg y a.2)
def degC (y : ℤ) : Coeffs→ℕ
  | []=>0
  | a::as=>max (degP y a) (degC y as)
def degL (y : ℤ) (a : Laurent) : ℕ := degC y a.cs

def heightP (a : Pair) : ℕ := max (a.1.length-1) (a.2.length-1)
def heightC : Coeffs→ℕ
  | []=>0
  | a::as=>max (heightP a) (heightC as)
def heightL (a : Laurent) : ℕ := heightC a.cs

lemma degP_height (y : ℤ) (a : Pair) : degP y a≤heightP a := max_le_max (deg_base _ _) (deg_base _ _)
lemma degC_height (y : ℤ) (a : Coeffs) : degC y a≤heightC a := by
  induction a with
  | nil=>simp [degC,heightC]
  | cons a as ih=>exact max_le_max (degP_height _ _) ih
lemma degL_height (y : ℤ) (a : Laurent) : degL y a≤heightL a := degC_height _ _

lemma deg_addP (y : ℤ) (a b : Pair) : degP y (addPair a b)≤max (degP y a) (degP y b) := by
  have h1:=deg_add y a.1 b.1
  have h2:=deg_add y a.2 b.2
  simp only [degP,addPair];omega
lemma deg_mulP (y : ℤ) (a b : Pair) : degP y (mulPair a b)≤degP y a+degP y b := by
  have h1:=deg_add y (mulPoly a.1 b.1) (scalePoly (-1) (mulPoly a.2 b.2))
  have h2:=deg_add y (mulPoly a.1 b.2) (mulPoly a.2 b.1)
  have h11:=deg_mul y a.1 b.1
  have h22:=deg_mul y a.2 b.2
  have h12:=deg_mul y a.1 b.2
  have h21:=deg_mul y a.2 b.1
  have hs:=deg_scale y (-1) (mulPoly a.2 b.2)
  simp only [degP,mulPair];omega
lemma deg_addC (y : ℤ) (a b : Coeffs) : degC y (addList a b)≤max (degC y a) (degC y b) := by
  induction a generalizing b with
  | nil=>simp [degC,addList]
  | cons a as ih=>cases b with
    | nil=>simp [degC,addList]
    | cons b bs=>simp only [degC,addList];have H:=deg_addP y a b;have H':=ih bs;omega
lemma deg_scaleC (y : ℤ) (a : Pair) (b : Coeffs) : degC y (scaleList a b)≤degP y a+degC y b := by
  induction b with
  | nil=>simp [degC,scaleList]
  | cons b bs ih=>simp only [degC,scaleList,List.map_cons] at ih ⊢;have H:=deg_mulP y a b;omega
lemma deg_mulC (y : ℤ) (a b : Coeffs) : degC y (mulList a b)≤degC y a+degC y b := by
  induction a with
  | nil=>simp [degC,mulList]
  | cons a as ih=>
    have H:=deg_addC y (scaleList a b) (zeroPair::mulList as b)
    have H':=deg_scaleC y a b
    have hz : degP y zeroPair=0 := by simp [degP,zeroPair,deg,outer]
    simp only [degC,mulList,hz,zero_max] at H ⊢
    omega
lemma deg_pad (y : ℤ) (n : ℕ) (a : Coeffs) : degC y (pad n a)=degC y a := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have hz : degP y zeroPair=0 := by simp [degP,zeroPair,deg,outer]
    simp only [pad,List.replicate_succ,List.cons_append,degC,hz,zero_max] at ih ⊢
    rw [ih]
lemma deg_addL (y : ℤ) (a b : Laurent) : degL y (addL a b)≤max (degL y a) (degL y b) := by
  unfold degL addL
  exact (deg_addC y _ _).trans_eq (by rw [deg_pad,deg_pad])
lemma deg_mulL (y : ℤ) (a b : Laurent) : degL y (mulL a b)≤degL y a+degL y b := deg_mulC _ _ _
lemma deg_scaleL (y : ℤ) (a : Pair) (b : Laurent) : degL y (scaleL a b)≤degP y a+degL y b := deg_scaleC _ _ _
lemma deg_powL (y : ℤ) (a : Laurent) (n : ℕ) : degL y (powL a n)≤n*degL y a := by
  induction n with
  | zero=>simp [powL,constL,intPair,degL,degC,degP,deg,outer,PackedIdentity.eval]
  | succ n ih=>
    simp only [powL]
    have H:=deg_mulL y a (powL a n)
    rw [Nat.succ_mul]
    omega
lemma deg_coeff (y : ℤ) (a : Laurent) (m : ℤ) : degP y (coeffL a m)≤degL y a := by
  have H (as : Coeffs) (m : ℤ) : degP y (atExponent as m)≤degC y as := by
    induction as generalizing m with
    | nil=>simp [atExponent,degP,zeroPair,degC,deg,outer]
    | cons a as ih=>
      by_cases h : m=0
      · simp [atExponent,h,degC]
      · simpa only [atExponent,h,ite_false,degC] using (ih (m-1)).trans (le_max_right _ _)
  exact H _ _


lemma deg_mulP_zero_int (y : ℤ) (a : Pair) : degP y (mulPair (intPair 0) a)=0 := by
  simp [degP,deg,mulPair,intPair,outer,PackedIdentity.eval]
lemma deg_scale_zero_int (y : ℤ) (a : Laurent) : degL y (scaleL (intPair 0) a)=0 := by
  unfold degL scaleL
  suffices H : ∀ l : Coeffs, degC y (scaleList (intPair 0) l)=0 by exact H a.cs
  intro l
  induction l with
  | nil=>rfl
  | cons a as ih=>simp only [scaleList,List.map_cons,degC,deg_mulP_zero_int] at ih ⊢;rw [ih];rfl

end
end KiwiLean.S0002.OuterLaurentDegree
