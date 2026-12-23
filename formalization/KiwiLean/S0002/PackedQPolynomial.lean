import KiwiLean.S0002.PackedFrameData
import KiwiLean.S0002.HomogeneousBridge
import KiwiLean.S0002.LaurentWeight

/-! Symbolic integer polynomial for the actual weighted Laurent amplitudes,
and the candidate after clearing a common positive denominator. -/
namespace KiwiLean.S0002.PackedQPolynomial
open DensePolyCertificate DenseLaurent PackedFrameData

def selected (m : ℕ) : Pair := coeffL (if m%2=0 then Fnum else Anum) m

def qTerm (m : ℕ) : Poly :=
  let xy := selected m
  scalePoly (4*Laurent.weight m) (addPoly (powPoly xy.1 2) (powPoly xy.2 2))
def Qacc : List ℕ→Poly
  | [] => []
  | m::ms => addPoly (qTerm m) (Qacc ms)
def modes : List ℕ := (List.range 22).map (fun i=>i+3)
def Qnum := Qacc modes

def Rnormal : Poly := addPoly (scalePoly 3 (addPoly (addPoly (powPoly (Np 0) 4) (powPoly (Np 1) 4)) (powPoly (Np 2) 4))) (scalePoly (-1) (powPoly Dp 4))
def Tnormal : Poly := scalePoly 27 (mulPoly (mulPoly (powPoly (Np 0) 2) (powPoly (Np 1) 2)) (powPoly (Np 2) 2))

def candidateAcc : List HomogeneousBridge.Term→Poly
  | [] => []
  | (i,j,a)::ts => addPoly
    (scalePoly (a*(24:ℤ)^(2*i+3*j)) (mulPoly (mulPoly (powPoly Rnormal i) (powPoly Tnormal j)) (powPoly Dp (48-4*i-6*j))))
    (candidateAcc ts)
def Cnum := candidateAcc HomogeneousInput.terms

def MC : ℤ := 1000*2^30

def difference : Poly := addPoly (scalePoly HomogeneousInput.denominator Qnum)
    (scalePoly (-(Laurent.W*MC^2)) Cnum)

/- Integer scalar evaluator of the actual Laurent data; no symbolic
bivariate coefficient expansion is performed in this execution route. -/
namespace Numerical
open DenseLaurentInteger

def fN (l r t : NL) : List Perturbation.Term→NL
  | [] => constNL (intN 0)
  | (i,j,a)::ts => addNLaurent (mulNLaurent (scaleNLaurent (intN (a*(2:ℤ)^(6-i))) (powNL l (24-4*i-6*j)))
      (mulNLaurent (powNL r i) (powNL t j))) (fN l r t ts)
def aN (l r t dr dt : NL) : List Perturbation.Term→NL
  | [] => constNL (intN 0)
  | (i,j,a)::ts => addNLaurent (mulNLaurent (scaleNLaurent (intN (a*(2:ℤ)^(6-i))) (powNL l (24-4*i-6*j)))
      (addNLaurent (scaleNLaurent (intN i) (mulNLaurent (mulNLaurent (powNL r (i-1)) dr) (powNL t j)))
      (scaleNLaurent (intN j) (mulNLaurent (mulNLaurent (powNL r i) (powNL t (j-1))) dt)))) (aN l r t dr dt ts)

lemma map_f (x y : ℤ) (ts : List Perturbation.Term) : mapL x y (fAccum ts)=fN (mapL x y denomL) (mapL x y Rraw) (mapL x y Traw) ts := by
  induction ts with
  | nil => simp [fAccum,fN,intL]
  | cons p ts ih => obtain ⟨i,j,a⟩:=p;simp [fAccum,fN,termFactor,scaleI,ih]
lemma map_a (x y : ℤ) (ts : List Perturbation.Term) : mapL x y (aAccum ts)=aN (mapL x y denomL) (mapL x y Rraw) (mapL x y Traw) (mapL x y Draw) (mapL x y DTraw) ts := by
  induction ts with
  | nil => simp [aAccum,aN,intL]
  | cons p ts ih => obtain ⟨i,j,a⟩:=p;simp [aAccum,aN,termFactor,scaleI,ih]

def Qscalar (f a : NL) : List ℕ→ℤ
  | []=>0
  | m::ms => let xy:=coeffN (if m%2=0 then f else a) m
            4*Laurent.weight m*(xy.1^2+xy.2^2)+Qscalar f a ms

lemma eval_qTerm (x y : ℤ) (m : ℕ) : DensePolyInteger.eval x y (qTerm m)=
    let xy:=coeffN (if m%2=0 then mapL x y Fnum else mapL x y Anum) m
    4*Laurent.weight m*(xy.1^2+xy.2^2) := by
  unfold qTerm selected
  simp only [DensePolyInteger.poly_add,DensePolyInteger.poly_scale,DensePolyInteger.poly_pow]
  by_cases h : m%2=0
  · simp only [h,ite_true,←map_coeffL,mapP]
  · simp only [h,ite_false,←map_coeffL,mapP]
lemma eval_Qacc (x y : ℤ) (ms : List ℕ) : DensePolyInteger.eval x y (Qacc ms)=Qscalar (mapL x y Fnum) (mapL x y Anum) ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [Qacc,DensePolyInteger.poly_add,eval_qTerm,ih,Qscalar]

def Cscalar (d r t : ℤ) : List HomogeneousBridge.Term→ℤ
  | []=>0
  | (i,j,a)::ts => a*24^(2*i+3*j)*(r^i*t^j*d^(48-4*i-6*j))+Cscalar d r t ts
lemma eval_Cacc (x y : ℤ) (ts : List HomogeneousBridge.Term) : DensePolyInteger.eval x y (candidateAcc ts)=
    Cscalar (DensePolyInteger.eval x y Dp) (DensePolyInteger.eval x y Rnormal) (DensePolyInteger.eval x y Tnormal) ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih => obtain ⟨i,j,a⟩:=p;simp [candidateAcc,Cscalar,ih]

/-- Direct numerical scalar difference, equal to evaluation of the
symbolic coefficient expression by purely algebraic list lemmas. -/
def differenceN (x y : ℤ) : ℤ :=
  HomogeneousInput.denominator*Qscalar
    (fN (mapL x y denomL) (mapL x y Rraw) (mapL x y Traw) Perturbation.terms)
    (aN (mapL x y denomL) (mapL x y Rraw) (mapL x y Traw) (mapL x y Draw) (mapL x y DTraw) Perturbation.terms) modes
  -(Laurent.W*MC^2)*Cscalar (DensePolyInteger.eval x y Dp) (DensePolyInteger.eval x y Rnormal) (DensePolyInteger.eval x y Tnormal) HomogeneousInput.terms

theorem eval_difference (x y : ℤ) : DensePolyInteger.eval x y difference=differenceN x y := by
  unfold difference differenceN Qnum Cnum
  simp only [DensePolyInteger.poly_add,DensePolyInteger.poly_scale,eval_Qacc,eval_Cacc,Fnum,Anum,map_f,map_a]
  ring

end Numerical
end KiwiLean.S0002.PackedQPolynomial
