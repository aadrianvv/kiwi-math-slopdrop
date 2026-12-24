import KiwiLean.S0002.DensePolyInteger
import KiwiLean.S0002.DensePolyBounds
import Mathlib.Algebra.Polynomial.Roots

/-! Pack only the inner variable, leaving an actual univariate integer
polynomial in the outer variable. Root counting avoids one enormous
2-variable packed integer. -/
namespace KiwiLean.S0002.OuterPolynomial
noncomputable section
open DensePolyCertificate DensePolyInteger PackedIdentity Polynomial
open scoped Polynomial

def outer (y : ℤ) : Poly→ℤ[X]
  | []=>0
  | r::rs=>C (PackedIdentity.eval y r)+X*outer y rs

@[simp] lemma outer_eval (x y : ℤ) (p : Poly) : (outer y p).eval x=DensePolyInteger.eval x y p := by
  induction p with
  | nil=>simp [outer]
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
      change (C (PackedIdentity.eval y r)+X*outer y (a::as)).natDegree ≤ as.length+1
      change (outer y (a::as)).natDegree ≤ (a::as).length-1 at ih
      simp only [List.length_cons] at ih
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
    simp [outer] at hr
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
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (outer y p) (f:=fun i:Fin (d+1)=>(i.val:ℤ))
  · intro a b h
    apply Fin.ext
    change (a.val:ℤ)=(b.val:ℤ) at h
    exact_mod_cast h
  · intro i
    rw [outer_eval];exact hgrid i
  · rw [Fintype.card_fin]
    change deg y p<d+1
    omega

/-- Exact row digit injection finally establishes the real-valued identity. -/
theorem outer_grid_real_zero {B : ℕ} (hB : 0<B) (p : Poly) (d : ℕ)
    (hd : deg (B:ℤ) p≤d) (hmass : DensePolyBounds.mass p<B)
    (hgrid : ∀ i:Fin (d+1),DensePolyInteger.eval (i.val:ℤ) (B:ℤ) p=0) :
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
    change (a.val:ℤ)+shift=(b.val:ℤ)+shift at h
    have H : (a.val:ℤ)=(b.val:ℤ) := add_right_cancel h
    exact_mod_cast H
  · intro i
    rw [outer_eval];exact hgrid i
  · rw [Fintype.card_fin]
    change deg y p<d+1
    omega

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

end
end KiwiLean.S0002.OuterPolynomial
