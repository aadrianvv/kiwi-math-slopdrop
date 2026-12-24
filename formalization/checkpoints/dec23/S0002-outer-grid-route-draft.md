# S0002 outer-grid alternative, source checkpoint
Only PackedGridSmoke.lean (one x=2 exact integer equality, only propext) is strict at this snapshot; other files are uncompiled draft. The giant two-variable kernel check was killed exit137, so this route uses 49 inner-packed evaluations plus actual spatial symmetry and exact polynomial root counting.

## OuterPolynomial.lean (SHA-256 7e07f4bac92dc0a899d027e84f20a9f800ade29afa5f93e3aa67bded444191c0)
```lean
import KiwiLean.S0002.DensePolyInteger
import KiwiLean.S0002.DensePolyBounds
import Mathlib.Algebra.Polynomial.Roots

/-! Pack only the inner variable, leaving an actual univariate integer
polynomial in the outer variable. Root counting avoids one enormous
2-variable packed integer. -/
namespace KiwiLean.S0002.OuterPolynomial
open DensePolyCertificate DensePolyInteger PackedIdentity Polynomial
open scoped Polynomial

def outer (y : ℤ) : Poly→ℤ[X]
  | []=>0
  | r::rs=>C (PackedIdentity.eval y r)+X*outer y rs

@[simp] lemma outer_eval (x y : ℤ) (p : Poly) : (outer y p).eval x=DensePolyInteger.eval x y p := by
  induction p with
  | nil=>rfl
  | cons r rs ih=>simp [outer,ih]
@[simp] lemma outer_add (y : ℤ) (p q : Poly) : outer y (addPoly p q)=outer y p+outer y q := by
  induction p generalizing q with
  | nil=>simp [outer,addPoly]
  | cons a as ih=>cases q with
    | nil=>simp [outer,addPoly]
    | cons b bs=>simp only [outer,addPoly,DensePolyInteger.row_add,map_add,ih];ring
@[simp] lemma outer_scale (y k : ℤ) (p : Poly) : outer y (scalePoly k p)=C k*outer y p := by
  induction p with
  | nil=>simp [outer,scalePoly]
  | cons a as ih=>simp only [outer,scalePoly,List.map_cons,DensePolyInteger.row_scale,map_mul] at ih ⊢;rw [ih];ring
@[simp] lemma outer_rowTimes (y : ℤ) (r : Row) (p : Poly) : outer y (rowTimesPoly r p)=C (PackedIdentity.eval y r)*outer y p := by
  induction p with
  | nil=>simp [outer,rowTimesPoly]
  | cons a as ih=>simp only [outer,rowTimesPoly,List.map_cons,DensePolyInteger.row_mul,map_mul] at ih ⊢;rw [ih];ring
@[simp] lemma outer_mul (y : ℤ) (p q : Poly) : outer y (mulPoly p q)=outer y p*outer y q := by
  induction p with
  | nil=>simp [outer,mulPoly]
  | cons a as ih=>simp only [outer,mulPoly,outer_add,outer_rowTimes,PackedIdentity.eval,map_zero,zero_add,ih];ring
@[simp] lemma outer_pow (y : ℤ) (p : Poly) (n : ℕ) : outer y (powPoly p n)=outer y p^n := by
  induction n with
  | zero=>simp [powPoly,outer,PackedIdentity.eval]
  | succ n ih=>simp [powPoly,ih,pow_succ,mul_comm]

def deg (y : ℤ) (p : Poly) : ℕ := (outer y p).natDegree

lemma deg_base (y : ℤ) (p : Poly) : deg y p≤p.length-1 := by
  induction p with
  | nil=>simp [deg,outer]
  | cons r rs ih=>
    cases rs with
    | nil=>simp [deg,outer]
    | cons a as=>
      have H := natDegree_add_le (C (PackedIdentity.eval y r)) (X * outer y (a::as))
      have H' : (X * outer y (a::as)).natDegree ≤ X.natDegree+(outer y (a::as)).natDegree := natDegree_mul_le
      simp only [natDegree_C,natDegree_X] at H H'
      simp only [deg,outer,List.length_cons]
      change _ ≤ (a::as).length
      change (outer y (a::as)).natDegree ≤ (a::as).length-1 at ih
      simp only [List.length_cons] at ih ⊢
      omega
lemma deg_add (y : ℤ) (p q : Poly) : deg y (addPoly p q)≤max (deg y p) (deg y q) := by
  unfold deg;rw [outer_add];exact natDegree_add_le _ _
lemma deg_mul (y : ℤ) (p q : Poly) : deg y (mulPoly p q)≤deg y p+deg y q := by
  unfold deg;rw [outer_mul];exact natDegree_mul_le
lemma deg_scale (y k : ℤ) (p : Poly) : deg y (scalePoly k p)≤deg y p := by
  unfold deg;rw [outer_scale];simpa only [natDegree_C,zero_add] using (show (C k * outer y p).natDegree ≤ (C k).natDegree+(outer y p).natDegree from natDegree_mul_le)
lemma deg_pow (y : ℤ) (p : Poly) (n : ℕ) : deg y (powPoly p n)≤n*deg y p := by
  unfold deg;rw [outer_pow];exact natDegree_pow_le

/-- If the packed-inner polynomial vanishes identically, each actual row
has zero packed integer value. No symbolic coefficient expansion. -/
lemma rows_zero (y : ℤ) (p : Poly) (h : outer y p=0) : ∀ row∈p,PackedIdentity.eval y row=0 := by
  induction p with
  | nil=>simp
  | cons r rs ih=>
    have hr := congrArg (fun p:ℤ[X]=>p.coeff 0) h
    simp [outer,coeff_X_mul_zero] at hr
    have hs : outer y rs=0 := by
      simp only [outer,hr,map_zero,zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left X_ne_zero
    intro row hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact hr
    · exact ih hs row hm

/-- A degree bound plus d+1 exact small outer evaluations proves the
whole symbolic integer polynomial zero after packing the inner variable. -/
theorem outer_zero_of_grid (y : ℤ) (p : Poly) (d : ℕ) (hd : deg y p≤d)
    (hgrid : ∀ i:Fin (d+1),DensePolyInteger.eval (i.val:ℤ) y p=0) : outer y p=0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (outer y p) (f:=fun i:Fin(d+1)=>(i.val:ℤ))
  · intro a b h
    apply Fin.ext
    exact_mod_cast h
  · intro i
    rw [outer_eval];exact hgrid i
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hd

/-- Exact row digit injection finally establishes the real-valued identity. -/
theorem outer_grid_real_zero {B : ℕ} (hB : 0<B) (p : Poly) (d : ℕ)
    (hd : deg (B:ℤ) p≤d) (hmass : DensePolyBounds.mass p<B)
    (hgrid : ∀ i:Fin(d+1),DensePolyInteger.eval (i.val:ℤ) (B:ℤ) p=0) :
    ∀ x y:ℝ,evalPoly x y p=0 := by
  have hz:=outer_zero_of_grid (B:ℤ) p d hd hgrid
  intro x y
  apply zero_poly_real
  intro row hr
  apply eval_zero_digits (show (B:ℤ)≠0 by exact_mod_cast hB.ne') row
  · intro z hz
    rw [Int.natAbs_natCast]
    exact (DensePolyBounds.digit_bound p row hr z hz).trans_lt hmass
  · exact rows_zero (B:ℤ) p hz row hr


/-- The same root-count certificate, allowing a symmetric grid. -/
theorem outer_zero_of_shifted_grid (y : ℤ) (p : Poly) (d : ℕ) (shift : ℤ) (hd : deg y p≤d)
    (hgrid : ∀ i:Fin (d+1),DensePolyInteger.eval ((i.val:ℤ)+shift) y p=0) : outer y p=0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (outer y p) (f:=fun i:Fin (d+1)=>(i.val:ℤ)+shift)
  · intro a b h
    apply Fin.ext
    have H : (a.val:ℤ)=(b.val:ℤ) := by omega
    exact_mod_cast H
  · intro i
    rw [outer_eval];exact hgrid i
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hd

theorem outer_shifted_grid_real_zero {B : ℕ} (hB : 0<B) (p : Poly) (d : ℕ) (shift : ℤ)
    (hd : deg (B:ℤ) p≤d) (hmass : DensePolyBounds.mass p<B)
    (hgrid : ∀ i:Fin (d+1),DensePolyInteger.eval ((i.val:ℤ)+shift) (B:ℤ) p=0) :
    ∀ x y:ℝ,evalPoly x y p=0 := by
  have hz:=outer_zero_of_shifted_grid (B:ℤ) p d shift hd hgrid
  intro x y
  apply zero_poly_real
  intro row hr
  apply eval_zero_digits (show (B:ℤ)≠0 by exact_mod_cast hB.ne') row
  · intro z hz
    rw [Int.natAbs_natCast]
    exact (DensePolyBounds.digit_bound p row hr z hz).trans_lt hmass
  · exact rows_zero (B:ℤ) p hz row hr

lemma int_row_real (y : ℤ) (r : Row) : ((PackedIdentity.eval y r:ℤ):ℝ)=evalRow (y:ℝ) r := by
  induction r with
  | nil=>simp [PackedIdentity.eval,evalRow]
  | cons a as ih=>simp [PackedIdentity.eval,evalRow,ih]
lemma int_poly_real (x y : ℤ) (p : Poly) : ((DensePolyInteger.eval x y p:ℤ):ℝ)=evalPoly (x:ℝ) (y:ℝ) p := by
  induction p with
  | nil=>simp [DensePolyInteger.eval,evalPoly,PackedIdentity.eval]
  | cons r rs ih=>simp [DensePolyInteger.eval_cons,evalPoly,int_row_real,ih]

end KiwiLean.S0002.OuterPolynomial
```

## OuterLaurentDegree.lean (SHA-256 14ade5247a4c7a86b83de635c3ee0ccce7c8df57fb63e7bd795e7fb7a7b78f37)
```lean
import KiwiLean.S0002.OuterPolynomial
import KiwiLean.S0002.DenseLaurentBounds

/-! True degree in the outer variable after evaluating the inner one.
This avoids the inflated physical list width caused by padding zeroes. -/
namespace KiwiLean.S0002.OuterLaurentDegree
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

end KiwiLean.S0002.OuterLaurentDegree
```

## PackedOuterDegree.lean (SHA-256 016d9835dd015e65afadf34cd2f7c21467a1ee1ae57cbd1ad00168cedac266b9)
```lean
import KiwiLean.S0002.PackedQBounds
import KiwiLean.S0002.OuterLaurentDegree

/-! True degree bound of the literal difference after inner packing. -/
namespace KiwiLean.S0002.PackedQBounds
open DenseLaurent DensePolyCertificate OuterPolynomial OuterLaurentDegree PackedQPolynomial

def LE.degreeBound : LE→ℕ
  | .base a => heightL a
  | .add a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound+b.degreeBound
  | .scale k a => heightP k+a.degreeBound
  | .pow a n => n*a.degreeBound

theorem LE.degree_le (a : LE) (y : ℤ) : degL y a.run≤a.degreeBound := by
  induction a with
  | base a=>exact degL_height _ _
  | add a b ha hb=>exact (deg_addL _ _ _).trans (max_le_max ha hb)
  | mul a b ha hb=>exact (deg_mulL _ _ _).trans (Nat.add_le_add ha hb)
  | scale k a ha=>exact (deg_scaleL _ _ _).trans (Nat.add_le_add (degP_height _ _) ha)
  | pow a n ha=>exact (deg_powL _ _ _).trans (Nat.mul_le_mul_left n ha)

def PE.degreeBound : PE→ℕ
  | .base a => a.length-1
  | .coeff a _ _ => a.degreeBound
  | .add a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound+b.degreeBound
  | .scale _ a => a.degreeBound
  | .pow a n => n*a.degreeBound

theorem PE.degree_le (a : PE) (y : ℤ) : deg y a.run≤a.degreeBound := by
  induction a with
  | base a=>exact deg_base _ _
  | coeff a m im=>
    have H := (deg_coeff y a.run m).trans (a.degree_le y)
    have H' : max (deg y (coeffL a.run m).1) (deg y (coeffL a.run m).2)≤a.degreeBound := H
    cases im <;> simp only [PE.run,PE.degreeBound,Bool.false_eq_true,ite_false,ite_true] <;> omega
  | add a b ha hb=>exact (deg_add _ _ _).trans (max_le_max ha hb)
  | mul a b ha hb=>exact (deg_mul _ _ _).trans (Nat.add_le_add ha hb)
  | scale k a ha=>exact (deg_scale _ _ _).trans ha
  | pow a n ha=>exact (deg_pow _ _ _).trans (Nat.mul_le_mul_left n ha)

set_option maxHeartbeats 0 in
lemma difference_degree (y : ℤ) : OuterPolynomial.deg y difference≤96 := by
  rw [←difference_run]
  exact (differenceE.degree_le y).trans (by decide +kernel)

#print axioms difference_degree
end KiwiLean.S0002.PackedQBounds
```

## PackedGridSmoke.lean (SHA-256 f5e357169cb4de2dabb5cf930996d894029d53887e491a26d5931703b7eb17f1)
```lean
import KiwiLean.S0002.PackedQPolynomial
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_two : Numerical.differenceN 2 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
#print axioms packed_grid_two
end KiwiLean.S0002.PackedQPolynomial
```

## PackedQSemantic.lean (SHA-256 58b7ea5a3a4613ab67346a08d427a218473edd235b711ddc92afe9479d5c07dd)
```lean
import KiwiLean.S0002.PackedPhysicalFourier
import KiwiLean.S0002.PhysicalVariation
import KiwiLean.S0002.HomogeneousSquare
import KiwiLean.S0002.PackedFourierBoundsCheck
import Mathlib.Tactic.LinearCombination

/-! Read back the weighted exact q polynomial as the true physical second
variation at the stereographic frame. The final all-frames invariance and
unrestricted curve localization remain separate. -/
namespace KiwiLean.S0002.PackedQSemantic
open DensePolyCertificate DenseLaurent PackedFrameData PackedQPolynomial PackedPhysicalFourier
open PhysicalFourier Jacobi CircleLaurent LaurentPolynomial Complex StereographicFrame
open scoped BigOperators
noncomputable section

lemma coeff_F (p q : ℝ) (m : ℕ) :
  evalPair p q (coeffL Fnum m) = (M p q:ℂ)*(Fpoly (chartE p q) (chartG p q)).coeff m := by
  rw [←coeff_evalL,eval_Fnum]
  simp [← single_eq_C]
lemma coeff_A (p q : ℝ) (m : ℕ) :
  evalPair p q (coeffL Anum m) = (M p q:ℂ)*(Apoly (chartE p q) (chartG p q) (chartN p q)).coeff m := by
  rw [←coeff_evalL,eval_Anum]
  simp [← single_eq_C]

lemma amp_square (p q : ℝ) (z : ℂ) (a : Pair) (h : evalPair p q a=(M p q:ℂ)*z) :
    4*((evalPoly p q a.1)^2+(evalPoly p q a.2)^2)= (M p q)^2*normSq (2*z.re,-2*z.im) := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [evalPair,Complex.mul_re,Complex.mul_im] at hre him
  rw [hre,him];unfold normSq;ring

lemma eval_qTerm_real (p q : ℝ) (m : ℕ) (hm : m∈Finset.Icc 3 24) :
    evalPoly p q (qTerm m) = (Laurent.W:ℝ)*(M p q)^2*
      (if m%2=0 then evenWeight m*normSq (amp (Fpoly (chartE p q) (chartG p q)) m)
       else oddWeight m*normSq (amp (Apoly (chartE p q) (chartG p q) (chartN p q)) m)) := by
  have hw:=Laurent.weight_exact m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
  unfold qTerm selected
  simp only [evalPoly_scale,evalPoly_add,evalPoly_pow,Int.cast_mul,Int.cast_ofNat]
  by_cases he : m%2=0
  · simp only [he,ite_true] at hw ⊢
    have H := amp_square p q _ _ (coeff_F p q m)
    unfold amp
    rw [hw]
    linear_combination ((Laurent.W:ℝ)*evenWeight m)*H
  · simp only [he,ite_false] at hw ⊢
    have H := amp_square p q _ _ (coeff_A p q m)
    unfold amp
    rw [hw]
    linear_combination ((Laurent.W:ℝ)*oddWeight m)*H

lemma eval_Qacc_real (p q : ℝ) (ms : List ℕ) : evalPoly p q (Qacc ms)=(ms.map (fun m=> evalPoly p q (qTerm m))).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [Qacc,ih]

lemma eval_Qnum (p q : ℝ) : evalPoly p q Qnum=(Laurent.W:ℝ)*(M p q)^2*qStar (chartE p q) (chartG p q) (chartN p q) := by
  unfold Qnum qStar reduced used
  rw [eval_Qacc_real,←List.sum_toFinset _ (show modes.Nodup by decide),show modes.toFinset=Finset.Icc 3 24 by decide]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact eval_qTerm_real p q m hm


open HomogeneousBridge HomogeneousSquare HomogeneousCell

def realCsum (d r t : ℝ) : List Term→ℝ
  | [] => 0
  | (i,j,a)::ts => (a:ℝ)*24^(2*i+3*j)*(r^i*t^j*d^(48-4*i-6*j))+realCsum d r t ts

lemma eval_candidateAcc (p q : ℝ) (ts : List Term) :
  evalPoly p q (candidateAcc ts)=realCsum (evalPoly p q Dp) (evalPoly p q Rnormal) (evalPoly p q Tnormal) ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih => obtain ⟨i,j,a⟩:=a; simp [candidateAcc,realCsum,ih];ring

lemma realCsum_clear (d r t : ℝ) (ts : List Term) (h : valid ts = true) :
    realCsum d (2*d^4*r) (d^6*t) ts = d^48*(normalizedSum r t ts+((HomogeneousInput.denominator/6:ℤ):ℝ)) := by
  induction ts with
  | nil => simp [realCsum,normalizedSum]
  | cons a ts ih =>
    obtain ⟨i,j,a⟩:=a
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have Hexp : 4*i+6*j+(48-4*i-6*j)=48 := by omega
    have Hd : d^(4*i)*d^(6*j)*d^(48-4*i-6*j)=d^48 := by rw [←pow_add,←pow_add,Hexp]
    have H24 : (24:ℝ)^(2*i+3*j)=(576:ℝ)^i*(13824:ℝ)^j := by rw [pow_add,pow_mul,pow_mul];norm_num
    have H1152 : (2:ℝ)^i*(576:ℝ)^i=(1152:ℝ)^i := by rw [←mul_pow];norm_num
    simp only [realCsum,normalizedSum,ih h.2,H24,mul_pow,←pow_mul]
    calc
      _ = ((a:ℝ)*(2^i*576^i)*(13824^j)*r^i*t^j)*(d^(4*i)*d^(6*j)*d^(48-4*i-6*j))+
          d^48*(normalizedSum r t ts+((HomogeneousInput.denominator/6:ℤ):ℝ)) := by ring
      _ = _ := by rw [Hd,H1152];ring

lemma eval_Rnormal (p q : ℝ) : evalPoly p q Rnormal = 2*(D p q)^4*
    rad ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2) := by
  have hd : D p q≠0 := (D_pos p q).ne'
  simp [Rnormal,eval_Np,chartN,divide,rad]
  field_simp [hd]
  ring
lemma eval_Tnormal (p q : ℝ) : evalPoly p q Tnormal = (D p q)^6*
    triple ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2) := by
  have hd : D p q≠0 := (D_pos p q).ne'
  simp [Tnormal,eval_Np,chartN,divide,triple]
  field_simp [hd]
  ring

def chartR (p q : ℝ) := rad ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2)
def chartT (p q : ℝ) := triple ((chartN p q 0)^2) ((chartN p q 1)^2) ((chartN p q 2)^2)

lemma eval_Cnum (p q : ℝ) : evalPoly p q Cnum = (D p q)^48*(HomogeneousInput.denominator:ℝ)*candidate (chartR p q) (chartT p q) := by
  unfold Cnum
  rw [eval_candidateAcc,eval_Dp,eval_Rnormal,eval_Tnormal,realCsum_clear _ _ _ _ terms_valid]
  unfold candidate chartR chartT
  have hd : (HomogeneousInput.denominator:ℝ)≠0 := by norm_num [HomogeneousInput.denominator]
  have he : (((HomogeneousInput.denominator/6:ℤ):ℝ))=(HomogeneousInput.denominator:ℝ)/6 := by norm_num [HomogeneousInput.denominator]
  rw [he]
  field_simp [hd]
  ring

lemma qStar_chart_eq_of_zero (p q : ℝ) (hzero : evalPoly p q difference=0) : qStar (chartE p q) (chartG p q) (chartN p q)=candidate (chartR p q) (chartT p q) := by
  have H := hzero
  simp only [difference,evalPoly_add,evalPoly_scale,Int.cast_neg,Int.cast_mul,Int.cast_pow,eval_Qnum,eval_Cnum] at H
  have hD : D p q≠0 := (D_pos p q).ne'
  have hN : (HomogeneousInput.denominator:ℝ)≠0 := by norm_num [HomogeneousInput.denominator]
  have hW : (Laurent.W:ℝ)≠0 := by norm_num [Laurent.W]
  have hM : (MC:ℝ)≠0 := by norm_num [MC]
  unfold M at H
  have H' : (HomogeneousInput.denominator:ℝ)*(Laurent.W:ℝ)*(MC:ℝ)^2*(D p q)^48*
      (qStar (chartE p q) (chartG p q) (chartN p q)-candidate (chartR p q) (chartT p q))=0 := by linear_combination H
  have hNZ : (HomogeneousInput.denominator:ℝ)*(Laurent.W:ℝ)*(MC:ℝ)^2*(D p q)^48 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hN hW) (pow_ne_zero _ hM)) (pow_ne_zero _ hD)
  exact sub_eq_zero.mp ((mul_eq_zero.mp H').resolve_left hNZ)

/-- The arithmetic lower bound attached to the actual physical second
variation at the rational orthonormal chart (all non-south-pole normals). -/
theorem chart_qStar_ge_one_sixth_of_zero (p q : ℝ) (hzero : evalPoly p q difference=0) : 1/6≤qStar (chartE p q) (chartG p q) (chartN p q) := by
  rw [qStar_chart_eq_of_zero p q hzero]
  have h := (normalized_frame p q).1
  have H : (chartN p q 0)^2+(chartN p q 1)^2+(chartN p q 2)^2=1 := by
    change StereographicFrame.dot (chartN p q) (chartN p q)=1 at h
    unfold StereographicFrame.dot at h
    nlinarith [h]
  exact candidate_ge_one_sixth _ _ _ H

end
end KiwiLean.S0002.PackedQSemantic
```

## PackedDifferenceEven.lean (SHA-256 9e329ff4274f44d54dd35a01940271ad2e36b4d0cec51c0eae65197252a6540a)
```lean
import KiwiLean.S0002.PackedQSemantic
import KiwiLean.S0002.SpatialReflection
import KiwiLean.S0002.OuterPolynomial

/-! Spatial sign symmetry of the genuine qStar implies the exact integer
polynomial difference is even in its outer variable. Thus each positive
small grid point certifies its negative partner. -/
namespace KiwiLean.S0002.PackedQSemantic
open PackedPhysicalFourier PackedFrameData PackedQPolynomial DensePolyCertificate HomogeneousSquare HomogeneousCell StereographicFrame PhysicalFourier

lemma D_even_outer (p q : ℝ) : D (-p) q=D p q := by unfold D;ring
lemma M_even_outer (p q : ℝ) : M (-p) q=M p q := by unfold M;rw [D_even_outer]
lemma chartR_even_outer (p q : ℝ) : chartR (-p) q=chartR p q := by
  unfold chartR chartN divide rad
  rw [D_even_outer]
  simp [N,neg_sq,neg_div]
  ring
lemma chartT_even_outer (p q : ℝ) : chartT (-p) q=chartT p q := by
  unfold chartT chartN divide triple
  rw [D_even_outer]
  simp [N,neg_sq,neg_div]
  ring

theorem difference_even_outer (p q : ℝ) : evalPoly (-p) q difference=evalPoly p q difference := by
  simp only [difference,evalPoly_add,evalPoly_scale,eval_Qnum,eval_Cnum,D_even_outer,M_even_outer,
    chartR_even_outer,chartT_even_outer,PhysicalFourier.chart_qStar_even_outer]

lemma integer_difference_even (x y : ℤ) : DensePolyInteger.eval (-x) y difference=DensePolyInteger.eval x y difference := by
  have H := difference_even_outer (x:ℝ) (y:ℝ)
  exact_mod_cast (by simpa only [OuterPolynomial.int_poly_real,Int.cast_neg] using H)

end KiwiLean.S0002.PackedQSemantic
```

## PackedFourierIdentityGrid.lean (SHA-256 589442633d4e74e9c5a3c52a91e38237960372201e1aa6da178eac8eebb1ceae)
```lean
import KiwiLean.S0002.PackedDifferenceEven
import KiwiLean.S0002.PackedOuterDegree
import KiwiLean.S0002.PackedGridAll

/-! The exact full real polynomial identity from 49 checked nonnegative
points, their sign-reflected partners, and actual univariate root counting.
No two-variable giant packed literal is needed. -/
namespace KiwiLean.S0002.PackedFourierIdentityGrid
open PackedQPolynomial PackedQBounds PackedFourierBoundsCheck DensePolyCertificate DensePolyInteger OuterPolynomial
set_option exponentiation.threshold 10000000

lemma grid_nonneg (n : ℕ) (hn : n≤48) : DensePolyInteger.eval (n:ℤ) (B:ℤ) difference=0 := by
  rw [Numerical.eval_difference]
  simpa only [B,Nat.cast_pow,Nat.cast_ofNat] using packed_grid_nonnegative n hn

lemma grid_shifted (i : Fin 97) : DensePolyInteger.eval ((i.val:ℤ)-48) (B:ℤ) difference=0 := by
  by_cases h : 48≤i.val
  · let n:=i.val-48
    have hn : n≤48 := by dsimp [n];omega
    have hs : (i.val:ℤ)-48=(n:ℤ) := by dsimp [n];omega
    rw [hs];exact grid_nonneg n hn
  · let n:=48-i.val
    have hn : n≤48 := by dsimp [n];omega
    have hs : (i.val:ℤ)-48=-(n:ℤ) := by dsimp [n];omega
    rw [hs,PackedQSemantic.integer_difference_even];exact grid_nonneg n hn

theorem difference_zero (p q : ℝ) : evalPoly p q difference=0 := by
  apply outer_shifted_grid_real_zero (B:=B) (by decide) difference 96 (-48) (difference_degree (B:ℤ)) packed_mass
  intro i
  simpa only [sub_eq_add_neg] using grid_shifted i

#print axioms difference_zero
end KiwiLean.S0002.PackedFourierIdentityGrid
```

## ActualChartCertificate.lean (SHA-256 8da9a40332eaf2f849cb295e1cc58b15f110cb22d434981c8662708b5cc2508e)
```lean
import KiwiLean.S0002.PackedQSemantic
import KiwiLean.S0002.PackedFourierIdentityGrid

namespace KiwiLean.S0002.PackedQSemantic
open PhysicalFourier PackedPhysicalFourier

theorem chart_qStar_ge_one_sixth (p q : ℝ) : 1/6≤qStar (chartE p q) (chartG p q) (chartN p q) :=
  chart_qStar_ge_one_sixth_of_zero p q (PackedFourierIdentityGrid.difference_zero p q)

#print axioms chart_qStar_ge_one_sixth
end KiwiLean.S0002.PackedQSemantic
```

## PackedGrid00.lean (SHA-256 a1f91dcb55eee99d123ba3537086e785690db3167194c5255df605193f946d6e)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_0 : Numerical.differenceN 0 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_1 : Numerical.differenceN 1 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
theorem packed_grid_2 : Numerical.differenceN 2 ((2:ℤ)^512)=0 := packed_grid_two
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid01.lean (SHA-256 d5973355ed25145239d0a0d2d74d938609e652252945dbde9dfae3b9bcdc2153)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_3 : Numerical.differenceN 3 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_4 : Numerical.differenceN 4 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_5 : Numerical.differenceN 5 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid02.lean (SHA-256 9baee90ae2e6cb83655f4fb5d539d04c5c33a2248cd0acfc133fb1977eab9ede)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_6 : Numerical.differenceN 6 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_7 : Numerical.differenceN 7 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_8 : Numerical.differenceN 8 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid03.lean (SHA-256 eafa48e0e4aadd865a9d83ee35eb7a61ebd351c4b6282dc070cfa870d860929b)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_9 : Numerical.differenceN 9 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_10 : Numerical.differenceN 10 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_11 : Numerical.differenceN 11 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid04.lean (SHA-256 c74a2deb628595b633dc08a33ab383412143c3135f9d44495ec7aaa4895dae7e)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_12 : Numerical.differenceN 12 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_13 : Numerical.differenceN 13 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_14 : Numerical.differenceN 14 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid05.lean (SHA-256 e76ee367d41fe00445bdd62ea9a59662fe73a5537b66e6278ee973b6ff32a44b)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_15 : Numerical.differenceN 15 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_16 : Numerical.differenceN 16 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_17 : Numerical.differenceN 17 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid06.lean (SHA-256 25cb2422887a51ef4fb4c62ee15add56909930cfb7386543f1b579a190b762ec)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_18 : Numerical.differenceN 18 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_19 : Numerical.differenceN 19 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_20 : Numerical.differenceN 20 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid07.lean (SHA-256 1e7aabdd6103b8e6b0a4b2a1717c734b959feb439ac31915944d613ef12b35be)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_21 : Numerical.differenceN 21 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_22 : Numerical.differenceN 22 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_23 : Numerical.differenceN 23 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid08.lean (SHA-256 f708493c4330a3893e49b0d8047f4ddc0e6c0ca760e18a2de1613545d38ae144)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_24 : Numerical.differenceN 24 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_25 : Numerical.differenceN 25 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_26 : Numerical.differenceN 26 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid09.lean (SHA-256 169ea44b52ed7e84bae4df52a24d0a88afafc5bcd5e17f097bb297bfa3c69f78)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_27 : Numerical.differenceN 27 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_28 : Numerical.differenceN 28 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_29 : Numerical.differenceN 29 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid10.lean (SHA-256 af331bd81a1f980c9b6163ca39e8b86a6dceabdb12a503d1f533e906fd00b262)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_30 : Numerical.differenceN 30 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_31 : Numerical.differenceN 31 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_32 : Numerical.differenceN 32 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid11.lean (SHA-256 d35fe3f44e693db158ce8db1bf58b339a8fe7275e3396aa2da6be95af2185f57)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_33 : Numerical.differenceN 33 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_34 : Numerical.differenceN 34 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_35 : Numerical.differenceN 35 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid12.lean (SHA-256 63d3428de2e8ce7eccc71e18b7ec6fb138200f44a20ae2862c25d2a12f22075c)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_36 : Numerical.differenceN 36 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_37 : Numerical.differenceN 37 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_38 : Numerical.differenceN 38 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid13.lean (SHA-256 743636fd6e9ac19091d1e3caf4b33220c5d895c73f0774dd258fd8976b918cdd)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_39 : Numerical.differenceN 39 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_40 : Numerical.differenceN 40 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_41 : Numerical.differenceN 41 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid14.lean (SHA-256 61684f269114af758aa7a9ee0b10a4854d5ff4199a8d4434d3957d496860bf01)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_42 : Numerical.differenceN 42 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_43 : Numerical.differenceN 43 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_44 : Numerical.differenceN 44 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid15.lean (SHA-256 7504cb3b91281da29f525d04c9283531e052985dd1ddb2bd11810caf6aec59b0)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_45 : Numerical.differenceN 45 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_46 : Numerical.differenceN 46 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_47 : Numerical.differenceN 47 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGrid16.lean (SHA-256 7371efeeaae14e61942fb2192a217edb69f19d535b05678b99ff31534163a25f)
```lean
import KiwiLean.S0002.PackedQPolynomial
import KiwiLean.S0002.PackedGridSmoke
namespace KiwiLean.S0002.PackedQPolynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 10000000 in
theorem packed_grid_48 : Numerical.differenceN 48 ((2:ℤ)^512)=0 := by
  unfold Numerical.differenceN
  simp only [PackedFrameData.Rraw,PackedFrameData.Traw,PackedFrameData.Draw,PackedFrameData.DTraw,PackedFrameData.scaleI,
    DenseLaurentInteger.map_addL,DenseLaurentInteger.map_mulL,DenseLaurentInteger.map_powL,DenseLaurentInteger.map_scaleL,
    DenseLaurentInteger.map_intP,Rnormal,Tnormal,DensePolyInteger.poly_add,DensePolyInteger.poly_mul,DensePolyInteger.poly_pow,DensePolyInteger.poly_scale]
  decide +kernel
end KiwiLean.S0002.PackedQPolynomial
```

## PackedGridAll.lean (SHA-256 e011789a6a4270e695620a94994508f63ea59f2818c842f4de4dcd24b6de21e3)
```lean
import KiwiLean.S0002.PackedGrid00
import KiwiLean.S0002.PackedGrid01
import KiwiLean.S0002.PackedGrid02
import KiwiLean.S0002.PackedGrid03
import KiwiLean.S0002.PackedGrid04
import KiwiLean.S0002.PackedGrid05
import KiwiLean.S0002.PackedGrid06
import KiwiLean.S0002.PackedGrid07
import KiwiLean.S0002.PackedGrid08
import KiwiLean.S0002.PackedGrid09
import KiwiLean.S0002.PackedGrid10
import KiwiLean.S0002.PackedGrid11
import KiwiLean.S0002.PackedGrid12
import KiwiLean.S0002.PackedGrid13
import KiwiLean.S0002.PackedGrid14
import KiwiLean.S0002.PackedGrid15
import KiwiLean.S0002.PackedGrid16
import Mathlib.Tactic.IntervalCases

namespace KiwiLean.S0002.PackedQPolynomial
theorem packed_grid_nonnegative (n : ℕ) (hn : n≤48) : Numerical.differenceN (n:ℤ) ((2:ℤ)^512)=0 := by
  interval_cases n <;> first exact packed_grid_0 | exact packed_grid_1 | exact packed_grid_2 | exact packed_grid_3 | exact packed_grid_4 | exact packed_grid_5 | exact packed_grid_6 | exact packed_grid_7 | exact packed_grid_8 | exact packed_grid_9 | exact packed_grid_10 | exact packed_grid_11 | exact packed_grid_12 | exact packed_grid_13 | exact packed_grid_14 | exact packed_grid_15 | exact packed_grid_16 | exact packed_grid_17 | exact packed_grid_18 | exact packed_grid_19 | exact packed_grid_20 | exact packed_grid_21 | exact packed_grid_22 | exact packed_grid_23 | exact packed_grid_24 | exact packed_grid_25 | exact packed_grid_26 | exact packed_grid_27 | exact packed_grid_28 | exact packed_grid_29 | exact packed_grid_30 | exact packed_grid_31 | exact packed_grid_32 | exact packed_grid_33 | exact packed_grid_34 | exact packed_grid_35 | exact packed_grid_36 | exact packed_grid_37 | exact packed_grid_38 | exact packed_grid_39 | exact packed_grid_40 | exact packed_grid_41 | exact packed_grid_42 | exact packed_grid_43 | exact packed_grid_44 | exact packed_grid_45 | exact packed_grid_46 | exact packed_grid_47 | exact packed_grid_48
end KiwiLean.S0002.PackedQPolynomial
```

