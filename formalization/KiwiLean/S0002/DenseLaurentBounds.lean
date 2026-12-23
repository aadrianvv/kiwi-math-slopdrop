import KiwiLean.S0002.DenseLaurent
import KiwiLean.S0002.DensePolyBounds

/-! ℓ¹ and width bounds for the integer bivariate Laurent coefficient data.
They transfer packed coefficient equality to all real frame parameters. -/
namespace KiwiLean.S0002.DenseLaurentBounds
open DenseLaurent DensePolyBounds

def massP (a : Pair) : ℕ := mass a.1+mass a.2
def widthP (a : Pair) : ℕ := max (width a.1) (width a.2)
def massC : Coeffs → ℕ
  | [] => 0
  | a::as => massP a+massC as
def widthC : Coeffs → ℕ
  | [] => 0
  | a::as => max (widthP a) (widthC as)
def massL (a : Laurent) : ℕ := massC a.cs
def widthL (a : Laurent) : ℕ := widthC a.cs

lemma mass_addP (a b : Pair) : massP (addPair a b)≤massP a+massP b := by
  have h1 := mass_add a.1 b.1
  have h2 := mass_add a.2 b.2
  simp only [massP,addPair]; omega
lemma mass_mulP (a b : Pair) : massP (mulPair a b)≤massP a*massP b := by
  have h1 := mass_add (DensePolyCertificate.mulPoly a.1 b.1) (DensePolyCertificate.scalePoly (-1) (DensePolyCertificate.mulPoly a.2 b.2))
  have h2 := mass_add (DensePolyCertificate.mulPoly a.1 b.2) (DensePolyCertificate.mulPoly a.2 b.1)
  rw [mass_scale] at h1
  norm_num at h1
  have h11 := mass_mul a.1 b.1
  have h22 := mass_mul a.2 b.2
  have h12 := mass_mul a.1 b.2
  have h21 := mass_mul a.2 b.1
  simp only [massP,mulPair]
  calc
    _ ≤ (mass a.1*mass b.1+mass a.2*mass b.2)+(mass a.1*mass b.2+mass a.2*mass b.1) := by omega
    _ = _ := by ring
lemma width_addP (a b : Pair) : widthP (addPair a b)≤max (widthP a) (widthP b) := by
  have h1 := width_add a.1 b.1
  have h2 := width_add a.2 b.2
  simp only [widthP,addPair];omega
lemma width_mulP (a b : Pair) : widthP (mulPair a b)≤widthP a+widthP b := by
  have h1 := width_add (DensePolyCertificate.mulPoly a.1 b.1) (DensePolyCertificate.scalePoly (-1) (DensePolyCertificate.mulPoly a.2 b.2))
  have h2 := width_add (DensePolyCertificate.mulPoly a.1 b.2) (DensePolyCertificate.mulPoly a.2 b.1)
  rw [width_scale] at h1
  have h11 := width_mul a.1 b.1
  have h22 := width_mul a.2 b.2
  have h12 := width_mul a.1 b.2
  have h21 := width_mul a.2 b.1
  simp only [widthP,mulPair]; omega

lemma mass_addC (a b : Coeffs) : massC (addList a b)≤massC a+massC b := by
  induction a generalizing b with
  | nil => simp [addList,massC]
  | cons a as ih =>
    cases b with
    | nil => simp [addList,massC]
    | cons b bs => simp only [addList,massC];have H:=mass_addP a b;have H':=ih bs;omega
lemma width_addC (a b : Coeffs) : widthC (addList a b)≤max (widthC a) (widthC b) := by
  induction a generalizing b with
  | nil => simp [addList,widthC]
  | cons a as ih =>
    cases b with
    | nil => simp [addList,widthC]
    | cons b bs => simp only [addList,widthC];have H:=width_addP a b;have H':=ih bs;omega
lemma mass_scaleC (r : Pair) (a : Coeffs) : massC (scaleList r a)≤massP r*massC a := by
  induction a with
  | nil => simp [scaleList,massC]
  | cons a as ih => simp only [scaleList,List.map_cons,massC] at ih ⊢;rw [Nat.mul_add];exact Nat.add_le_add (mass_mulP r a) ih
lemma width_scaleC (r : Pair) (a : Coeffs) : widthC (scaleList r a)≤widthP r+widthC a := by
  induction a with
  | nil => simp [scaleList,widthC]
  | cons a as ih => simp only [scaleList,List.map_cons,widthC] at ih ⊢;have H:=width_mulP r a;omega
lemma mass_mulC (a b : Coeffs) : massC (mulList a b)≤massC a*massC b := by
  induction a with
  | nil => simp [mulList,massC]
  | cons a as ih =>
    calc
      _≤massC (scaleList a b)+massC (zeroPair::mulList as b) := mass_addC _ _
      _≤massP a*massC b+massC as*massC b := by simp only [massC,zeroPair,massP,mass,zero_add];exact Nat.add_le_add (mass_scaleC a b) ih
      _=_ := by rw [massC,Nat.add_mul]
lemma width_mulC (a b : Coeffs) : widthC (mulList a b)≤widthC a+widthC b := by
  induction a with
  | nil => simp [mulList,widthC]
  | cons a as ih =>
    have H := width_addC (scaleList a b) (zeroPair::mulList as b)
    have H' := width_scaleC a b
    have hz : widthP zeroPair=0 := by decide
    simp only [mulList,widthC,hz,zero_max] at H ⊢
    omega

lemma mass_pad (n : ℕ) (a : Coeffs) : massC (pad n a)=massC a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pad,List.replicate_succ,List.cons_append,massC,zeroPair,massP,mass,zero_add] at ih ⊢;rw [ih]
lemma width_pad (n : ℕ) (a : Coeffs) : widthC (pad n a)=widthC a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pad,List.replicate_succ,List.cons_append,widthC,zeroPair,widthP,width,max_self,zero_max] at ih ⊢;rw [ih]
lemma mass_addL (a b : Laurent) : massL (addL a b)≤massL a+massL b := by
  unfold massL addL
  exact (mass_addC _ _).trans_eq (by rw [mass_pad,mass_pad])
lemma width_addL (a b : Laurent) : widthL (addL a b)≤max (widthL a) (widthL b) := by
  unfold widthL addL
  exact (width_addC _ _).trans_eq (by rw [width_pad,width_pad])
lemma mass_mulL (a b : Laurent) : massL (mulL a b)≤massL a*massL b := mass_mulC _ _
lemma width_mulL (a b : Laurent) : widthL (mulL a b)≤widthL a+widthL b := width_mulC _ _
lemma mass_scaleL (a : Pair) (b : Laurent) : massL (scaleL a b)≤massP a*massL b := mass_scaleC _ _
lemma width_scaleL (a : Pair) (b : Laurent) : widthL (scaleL a b)≤widthP a+widthL b := width_scaleC _ _
lemma mass_powL (a : Laurent) (n : ℕ) : massL (powL a n)≤(massL a)^n := by
  induction n with
  | zero => simp [powL,constL,intPair,massL,massC,massP,mass,rowMass]
  | succ n ih => simpa only [powL,pow_succ'] using (mass_mulL a (powL a n)).trans (Nat.mul_le_mul_left _ ih)
lemma width_powL (a : Laurent) (n : ℕ) : widthL (powL a n)≤1+n*widthL a := by
  induction n with
  | zero => simp [powL,constL,intPair,widthL,widthC,widthP,width]
  | succ n ih =>
    simp only [powL]
    have H:=width_mulL a (powL a n)
    rw [Nat.succ_mul]
    omega
lemma mass_coeff (a : Laurent) (m : ℤ) : massP (coeffL a m)≤massL a := by
  have H (as : Coeffs) (m : ℤ) : massP (atExponent as m)≤massC as := by
    induction as generalizing m with
    | nil => simp [atExponent,zeroPair,massP,massC,mass]
    | cons a as ih =>
      by_cases h : m=0
      · simp [atExponent,h,massC]
      · simpa only [atExponent,h,ite_false,massC] using (ih (m-1)).trans (Nat.le_add_left _ _)
  exact H _ _
lemma width_coeff (a : Laurent) (m : ℤ) : widthP (coeffL a m)≤widthL a := by
  have H (as : Coeffs) (m : ℤ) : widthP (atExponent as m)≤widthC as := by
    induction as generalizing m with
    | nil => simp [atExponent,zeroPair,widthP,widthC,width]
    | cons a as ih =>
      by_cases h : m=0
      · simp [atExponent,h,widthC]
      · simpa only [atExponent,h,ite_false,widthC] using (ih (m-1)).trans (le_max_right _ _)
  exact H _ _

end KiwiLean.S0002.DenseLaurentBounds
