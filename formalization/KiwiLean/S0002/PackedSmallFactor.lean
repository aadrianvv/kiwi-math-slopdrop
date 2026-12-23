import KiwiLean.S0002.PackedQBounds
import KiwiLean.S0002.PackedOuterDegree

/-! Divide out the exact common factor introduced by the homogeneous
Bernstein denominator. The smaller packed base keeps all numeric grid
proofs substantially cheaper, while checking the same literal difference. -/
namespace KiwiLean.S0002.PackedSmallFactor
open DensePolyCertificate DensePolyBounds PackedQPolynomial PackedQBounds OuterPolynomial

def factor : ℤ := 444578592283428041483027157614592
def smallDen : ℤ := 5201657569612922880000000
def Bsmall : ℕ := 2^365

lemma row_scale_add (k : ℤ) (a b : Row) : scaleRow k (addRow a b)=addRow (scaleRow k a) (scaleRow k b) := by
  induction a generalizing b with
  | nil=>rfl
  | cons a as ih=>cases b with
    | nil=>rfl
    | cons b bs=>simp only [scaleRow,addRow,List.map_cons] at ih ⊢;rw [ih,mul_add]
lemma poly_scale_add (k : ℤ) (a b : Poly) : scalePoly k (addPoly a b)=addPoly (scalePoly k a) (scalePoly k b) := by
  induction a generalizing b with
  | nil=>rfl
  | cons a as ih=>cases b with
    | nil=>rfl
    | cons b bs=>simp only [scalePoly,addPoly,List.map_cons,row_scale_add] at ih ⊢;rw [ih]
lemma row_scale_scale (k l : ℤ) (a : Row) : scaleRow k (scaleRow l a)=scaleRow (k*l) a := by
  simp [scaleRow,List.map_map,Function.comp_def,mul_assoc]
lemma poly_scale_scale (k l : ℤ) (a : Poly) : scalePoly k (scalePoly l a)=scalePoly (k*l) a := by
  simp [scalePoly,List.map_map,Function.comp_def,row_scale_scale]

def candidateSmallAcc : List HomogeneousBridge.Term→Poly
  | []=>[]
  | (i,j,a)::ts=>addPoly
    (scalePoly ((a*(24:ℤ)^(2*i+3*j))/factor) (mulPoly (mulPoly (powPoly Rnormal i) (powPoly Tnormal j)) (powPoly PackedFrameData.Dp (48-4*i-6*j))))
    (candidateSmallAcc ts)
def diffSmall := addPoly (scalePoly smallDen Qnum) (scalePoly (-(Laurent.W*MC^2)) (candidateSmallAcc HomogeneousInput.terms))

def divValid (ts : List HomogeneousBridge.Term) : Bool := ts.all (fun ⟨i,j,a⟩=>decide (factor∣a*(24:ℤ)^(2*i+3*j)))
set_option maxHeartbeats 0 in
lemma exact_divisibility : divValid HomogeneousInput.terms=true := by decide +kernel
lemma scale_candidate (ts : List HomogeneousBridge.Term) (h : divValid ts=true) :
    scalePoly factor (candidateSmallAcc ts)=candidateAcc ts := by
  induction ts with
  | nil=>rfl
  | cons p ts ih=>
    obtain ⟨i,j,a⟩:=p
    simp only [divValid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [candidateSmallAcc,candidateAcc,poly_scale_add,poly_scale_scale,ih h.2]
    rw [Int.mul_ediv_cancel' h.1]
lemma scale_small : scalePoly factor diffSmall=difference := by
  unfold diffSmall difference Cnum
  rw [poly_scale_add,poly_scale_scale,poly_scale_scale,show factor*smallDen=HomogeneousInput.denominator by decide]
  rw [mul_comm factor (-(Laurent.W*MC^2)),←poly_scale_scale,scale_candidate _ exact_divisibility]
set_option exponentiation.threshold 10000000 in
set_option maxHeartbeats 0 in
lemma small_mass : mass diffSmall<Bsmall := by
  have H : mass difference<factor.natAbs*Bsmall := by
    rw [←difference_run]
    exact differenceE.mass_le.trans_lt (by decide +kernel)
  rw [←scale_small,mass_scale] at H
  by_contra hn
  have hh:=Nat.mul_le_mul_left factor.natAbs (Nat.le_of_not_gt hn)
  exact (not_le_of_gt H) hh
lemma small_degree (y : ℤ) : deg y diffSmall≤96 := by
  have H:=difference_degree y
  rw [←scale_small] at H
  unfold deg at H ⊢
  rw [outer_scale,Polynomial.natDegree_C_mul (show factor≠0 by decide)] at H
  exact H

end KiwiLean.S0002.PackedSmallFactor
